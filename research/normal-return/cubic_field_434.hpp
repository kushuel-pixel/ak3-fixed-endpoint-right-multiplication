#pragma once

#include "cubic_field_62.hpp"
#include <algorithm>
#include <utility>

// B[u]/(u^7+u^2-1), with B = F_(3^62). The degree-7 polynomial over F_3
// stays irreducible over B because gcd(7,62)=1.
struct Field434 {
    using B = Field62;
    std::array<B, 7> coeff{};

    static Field434 one() {
        Field434 result;
        result.coeff[0] = B::one();
        return result;
    }

    bool zero() const {
        return std::all_of(coeff.begin(), coeff.end(), [](const B& a) { return a.zero(); });
    }
    bool operator==(const Field434& b) const { return coeff == b.coeff; }

    Field434 operator+(const Field434& b) const {
        Field434 result;
        for (int i = 0; i < 7; ++i) result.coeff[i] = coeff[i]+b.coeff[i];
        return result;
    }
    Field434 operator-(const Field434& b) const {
        Field434 result;
        for (int i = 0; i < 7; ++i) result.coeff[i] = coeff[i]-b.coeff[i];
        return result;
    }

    // CRT data for a polynomial product of degree <= 12. Evaluate at 0, 1,
    // -1 and infinity, then take residues modulo u^2+1, u^2+u+2, u^2-u+2
    // and u^3-u+1. Each residue contributes its coefficients and pair sums.
    // Their 19 componentwise products determine the quadratic and cubic
    // products by polarization. Interpolate then reduce by u^7+u^2-1.
    // '+' and '-' mean +/-1. The verifier checks every product u^i*u^j.
    inline static constexpr char evaluate[19][8] = {
        "+......",
        "+++++++",
        "+-+-+-+",
        "......+",
        "+.-.+.-",
        ".+.-.+.",
        "++--++-",
        "+.+--.-",
        ".+--.-+",
        "++.+--.",
        "+.++-.-",
        ".++-.--",
        "++-.--+",
        "+..-.-+",
        ".+.+-++",
        "..+.+-+",
        "++..-.-",
        "+.+-++-",
        ".+++..-",
    };
    inline static constexpr char interpolate[7][20] = {
        "+-+-++-++.--.......",
        "++.-.--++.+-+---..+",
        "++...--....++-..-.+",
        "-.+-+.++--++...++-+",
        "+++++-.+.+-+-+.-.++",
        "...-+-.-++--.+---.-",
        "+...--+++.-+-+-..-.",
    };

    template<std::size_t N>
    static constexpr int count(const char (&form)[N], char sign) {
        int n = 0;
        for (char c : form) if (c == sign) ++n;
        return n;
    }

    template<const auto& forms, std::size_t row, std::size_t size>
    static B linear(const std::array<B, size>& a) {
#if defined(__AVX512VBMI__) && defined(__AVX512BW__)
        constexpr int negative = count(forms[row], '-');
        constexpr int positive = count(forms[row], '+');
        constexpr int offset = 3*((2*negative+2)/3);
        auto sum = _mm512_set1_epi8(offset);
        #pragma GCC unroll 19
        for (std::size_t i = 0; i < size; ++i) {
            if (forms[row][i] == '+') sum = _mm512_add_epi8(sum, a[i].load());
            if (forms[row][i] == '-') sum = _mm512_sub_epi8(sum, a[i].load());
        }
        if constexpr (offset+2*positive <= 15) return B::from_vector(B::small_mod_three(sum));
        return B::from_vector(B::mod_three(sum));
#else
        B sum{};
        for (std::size_t i = 0; i < size; ++i) {
            if (forms[row][i] == '+') sum = sum+a[i];
            if (forms[row][i] == '-') sum = sum-a[i];
        }
        return sum;
#endif
    }

    template<std::size_t... I>
    std::array<B, 19> products(const Field434& b, std::index_sequence<I...>) const {
        return {(linear<evaluate, I>(coeff)*linear<evaluate, I>(b.coeff))...};
    }

    template<std::size_t... I>
    static Field434 from_products(const std::array<B, 19>& values, std::index_sequence<I...>) {
        return {{linear<interpolate, I>(values)...}};
    }

    Field434 operator*(const Field434& b) const {
        return from_products(products(b, std::make_index_sequence<19>{}), std::make_index_sequence<7>{});
    }

    Field434 conjugate() const {
        // Relative Frobenius fixes B and maps u to u^(3^6), as 62 = 6 mod 7.
        static const auto table = [] {
            std::array<std::array<int, 7>, 7> image{};
            for (int k = 0; k < 7; ++k) {
                auto& v = image[k];
                v[k] = 1;
                for (int j = 0; j < 6; ++j) {
                    std::array<int, 19> cube{};
                    for (int i = 0; i < 7; ++i) cube[3*i] = v[i];
                    for (int d = 18; d >= 7; --d) {
                        cube[d-7] = (cube[d-7]+cube[d]) % 3;
                        cube[d-5] = (cube[d-5]+2*cube[d]) % 3;
                    }
                    std::copy_n(cube.begin(), 7, v.begin());
                }
            }
            return image;
        }();
        Field434 result;
        for (int i = 0; i < 7; ++i) {
            for (int j = 0; j < 7; ++j) {
                if (table[i][j] == 1) result.coeff[j] = result.coeff[j]+coeff[i];
                if (table[i][j] == 2) result.coeff[j] = result.coeff[j]-coeff[i];
            }
        }
        return result;
    }

    Field434 inverse() const {
        Field434 v = conjugate(), others = v;
        for (int i = 2; i < 7; ++i) {
            v = v.conjugate();
            others = others*v;
        }
        const Field434 norm = *this * others;
        for (int i = 1; i < 7; ++i)
            if (!norm.coeff[i].zero()) throw std::logic_error("relative norm outside base field");
        const B reciprocal = norm.coeff[0].inverse();
        for (B& b : others.coeff) b = b*reciprocal;
        return others;
    }
};
