#pragma once

#include <array>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <gmp.h>
#if defined(__AVX512VBMI__) && defined(__AVX512BW__)
#include <immintrin.h>
#endif

// One byte per coefficient in F_3[s]/(s^62-s^10+1), low degree first.
// Base-256 integer multiplication gives the unreduced polynomial product:
// every coefficient is at most 62*2*2 = 248, so there is no carry.
struct alignas(64) Field62 {
    static_assert(GMP_NUMB_BITS == 64 && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
                  "requires little-endian 64-bit GMP limbs");
    std::array<mp_limb_t, 8> limbs{};

    static Field62 one() {
        Field62 result;
        result.limbs[0] = 1;
        return result;
    }

    bool operator==(const Field62& other) const { return limbs == other.limbs; }

    Field62 inverse() const {
        if (zero()) throw std::domain_error("inverse of zero");
        // The ternary digits of 3^62-2 are 2,...,2,1.
        const Field62 square = *this * *this;
        Field62 result = square;
        for (int i = 60; i >= 0; --i)
            result = result * result * result * (i == 0 ? *this : square);
        return result;
    }

#if defined(__AVX512VBMI__) && defined(__AVX512BW__)
    __m512i load() const { return _mm512_load_si512(limbs.data()); }
    static Field62 from_vector(__m512i bytes) {
        Field62 result;
        _mm512_store_si512(result.limbs.data(), bytes);
        return result;
    }

    bool zero() const { return !_mm512_test_epi64_mask(load(), load()); }

    static __m512i small_mod_three(__m512i bytes) {
        const auto table = _mm512_broadcast_i32x4(_mm_setr_epi8(0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0));
        return _mm512_shuffle_epi8(table, bytes);
    }

    static __m512i mod_three(__m512i bytes) {
        const auto mask = _mm512_set1_epi8(15);
        const auto low = small_mod_three(_mm512_and_si512(bytes, mask));
        const auto high = small_mod_three(_mm512_and_si512(_mm512_srli_epi16(bytes, 4), mask));
        return small_mod_three(_mm512_add_epi8(low, high));  // 16 = 1 in F_3
    }

    Field62 operator+(const Field62& other) const {
        return from_vector(small_mod_three(_mm512_add_epi8(load(), other.load())));
    }

    Field62 operator-(const Field62& other) const {
        return from_vector(small_mod_three(_mm512_add_epi8(_mm512_sub_epi8(load(), other.load()),
                                                            _mm512_set1_epi8(3))));
    }

    static __m512i shift_indices(int offset) {
        alignas(64) std::array<unsigned char, 64> indices;
        for (int i = 0; i < 64; ++i) indices[i] = (i+offset) % 64;
        return _mm512_load_si512(indices.data());
    }

    Field62 operator*(const Field62& other) const {
        alignas(64) mp_limb_t product[16];
        mpn_mul_n(product, limbs.data(), other.limbs.data(), 8);
        const auto* bytes = reinterpret_cast<const unsigned char*>(product);
        const auto low = mod_three(_mm512_load_si512(bytes));
        const auto high = mod_three(_mm512_loadu_si512(bytes+62));
        constexpr auto used = (std::uint64_t(1) << 62)-1;
        constexpr auto ten = (std::uint64_t(1) << 10)-1;
        static const auto left_ten = shift_indices(54);
        static const auto right_fifty_two = shift_indices(52);
        // Fold H*s^62 to H*s^10-H. The overflow of H*s^10 folds once more.
        const auto shifted = _mm512_maskz_permutexvar_epi8(used & ~ten, left_ten, high);
        const auto overflow = _mm512_maskz_permutexvar_epi8(ten, right_fifty_two, high);
        const auto folded = _mm512_maskz_permutexvar_epi8(ten << 10, left_ten, overflow);
        auto sum = _mm512_add_epi8(_mm512_add_epi8(low, shifted), folded);
        sum = _mm512_add_epi8(sum, _mm512_set1_epi8(6));
        sum = _mm512_sub_epi8(sum, _mm512_add_epi8(high, overflow));
        return from_vector(_mm512_maskz_mov_epi8(used, small_mod_three(sum)));
    }
#else
    // Scalar replay uses the same on-disk format and independent long reduction.
    bool zero() const { return *this == Field62{}; }
    const unsigned char* bytes() const { return reinterpret_cast<const unsigned char*>(limbs.data()); }
    unsigned char* bytes() { return reinterpret_cast<unsigned char*>(limbs.data()); }

    Field62 operator+(const Field62& other) const {
        Field62 result;
        for (int i = 0; i < 62; ++i) result.bytes()[i] = (bytes()[i]+other.bytes()[i]) % 3;
        return result;
    }

    Field62 operator-(const Field62& other) const {
        Field62 result;
        for (int i = 0; i < 62; ++i) result.bytes()[i] = (bytes()[i]+3-other.bytes()[i]) % 3;
        return result;
    }

    Field62 operator*(const Field62& other) const {
        mp_limb_t product[16];
        mpn_mul_n(product, limbs.data(), other.limbs.data(), 8);
        auto* bytes = reinterpret_cast<unsigned char*>(product);
        for (int i = 0; i <= 122; ++i) bytes[i] %= 3;
        for (int i = 122; i >= 62; --i) {
            bytes[i-62] = (bytes[i-62]+3-bytes[i]) % 3;
            bytes[i-52] = (bytes[i-52]+bytes[i]) % 3;
        }
        Field62 result;
        std::memcpy(result.bytes(), bytes, 62);
        return result;
    }
#endif
};
