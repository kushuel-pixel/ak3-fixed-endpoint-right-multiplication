// Ranks of the eight-letter multilinear Lie quotients on the pure fourteen roots.
#include "cubic_path_reduction.hpp"
#include <array>

constexpr int labels = 14;
constexpr int full_mask = (1 << labels)-1;

std::vector<int> orbit_of(int subset) {
    std::vector<int> orbit;
    int rotated = subset;
    do {
        orbit.push_back(rotated);
        rotated = ((rotated << 1) & full_mask) | (rotated >> (labels-1));
    } while (rotated != subset);
    return orbit;
}

std::size_t octet_dimension(const Field& field, const std::array<std::vector<Scalar>, 6>& cubes,
                            int octet, int last, int cutoff) {
    Rules rules;
    for (int degree = 3; degree <= 8; ++degree) {
        Rules added;
        for (int subset = octet; subset; subset = (subset-1) & octet) {
            if (__builtin_popcount(static_cast<unsigned>(subset)) != degree) continue;
            Interval interval(field, rules, degree, subset, last);
            if (degree <= cutoff) interval.complete(interval.select(cubes[degree], labels));
            else interval.complete();
            const auto dimension = interval.save_new_rules(added);
            if (degree == 8) return dimension;
        }
        rules.merge(added);
    }
    throw std::logic_error("missing eight-root interval");
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: reduce_cubic_octets DIRECTORY\n";
        return 2;
    }
    const std::filesystem::path directory(argv[1]);
    Field field{read_table(directory / "zech.bin", order)};
    std::array<std::vector<Scalar>, 6> cubes;
    int count = labels*(labels-1);
    for (int k = 3; k <= 5; ++k) {
        count *= labels+1-k;
        cubes[k] = read_table(directory / ("cube"+std::to_string(k)+".bin"), count);
    }
    // These smaller ideals leave nonzero Lie classes on the first octet.
    if (octet_dimension(field, cubes, 255, 7, 3) != 1107 ||
        octet_dimension(field, cubes, 255, 7, 4) != 225)
        throw std::runtime_error("short relation controls");
    int representatives = 0, covered = 0;
    for (int octet = 1; octet <= full_mask; ++octet) {
        if (__builtin_popcount(static_cast<unsigned>(octet)) != 8) continue;
        const auto orbit = orbit_of(octet);
        if (*std::min_element(orbit.begin(), orbit.end()) != octet) continue;
        int last = 0;
        while ((octet >> (last+1)) != 0) ++last;
        if (octet_dimension(field, cubes, octet, last, 5) != 0)
            throw std::runtime_error("nonzero Lie quotient at octet mask " + std::to_string(octet));
        ++representatives;
        covered += static_cast<int>(orbit.size());
    }
    if (representatives != 217 || covered != 3003) throw std::runtime_error("incomplete octet coverage");
    std::cout << "First octet, dimensions with cubes through lengths 3, 4, 5: 1107, 225, 0\n"
              << "Zero Lie dimension on " << representatives << " orbits covering " << covered << " octets\n";
}
