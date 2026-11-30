// Exact normal forms of the multilinear proper-cube ideal. Input tables are
// exported by check_cubic_nine_root_full.py --reduction-input DIRECTORY.
#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Scalar = std::uint32_t;
using Word = std::uint64_t;  // labels 0..8 stored as the nibbles 1..9
using Row = std::vector<std::pair<int, Scalar>>;
using Rule = std::vector<std::pair<Word, Scalar>>;
using Rules = std::unordered_map<Word, Rule>;

constexpr Scalar order = 4782968;
constexpr Scalar zero = order;  // logarithmic representation
constexpr Scalar one = 0;

std::vector<Scalar> read_table(const std::filesystem::path& path, std::size_t count) {
    std::ifstream input(path, std::ios::binary);
    std::vector<Scalar> table(count);
    for (Scalar& entry : table) {
        unsigned char bytes[4];
        if (!input.read(reinterpret_cast<char*>(bytes), 4))
            throw std::runtime_error("short table: " + path.string());
        entry = bytes[0] | (Scalar(bytes[1]) << 8) | (Scalar(bytes[2]) << 16) | (Scalar(bytes[3]) << 24);
        if (entry > order) throw std::runtime_error("invalid field encoding");
    }
    if (input.peek() != std::char_traits<char>::eof()) throw std::runtime_error("extra table entries");
    return table;
}

struct Field {
    std::vector<Scalar> zech;  // log(1 + g^i)
    static Scalar wrap(Scalar a) { return a >= order ? a-order : a; }
    static Scalar multiply(Scalar a, Scalar b) { return a == zero || b == zero ? zero : wrap(a+b); }
    static Scalar divide(Scalar a, Scalar nonzero) { return a == zero ? zero : wrap(a+order-nonzero); }

    Scalar subtract(Scalar a, Scalar b) const {
        if (b == zero) return a;
        const Scalar minus_b = wrap(b + order/2);
        if (a == zero) return minus_b;
        const Scalar factor = zech[wrap(minus_b + order - a)];
        return factor == zero ? zero : wrap(a + factor);
    }
};

Word mask_nibbles(int count) { return (Word(1) << (4*count)) - 1; }

Word subword(Word word, int degree, int start, int length) {
    return (word >> (4*(degree-start-length))) & mask_nibbles(length);
}

// Lexicographic rank among all partial permutations of nine labels.
int path_index(Word word, int degree) {
    int used = 0;
    int rank = 0;
    for (int i = 0; i < degree; ++i) {
        int digit = static_cast<int>(subword(word, degree, i, 1)) - 1;
        int smaller_used = __builtin_popcount(static_cast<unsigned>(used & ((1 << digit)-1)));
        rank = (9-i)*rank + digit - smaller_used;
        used |= 1 << digit;
    }
    return rank;
}

struct Overlap {
    Word word;
    int left, right;  // lengths of the two overlapping leading words
};

class Interval {
    const Field& field;
    const Rules& proper;
    int degree;
    std::vector<Word> words;
    std::unordered_map<Word, int> index;
    std::vector<Row> pivots;
    std::vector<Overlap> overlaps;
    std::vector<int> initially_normal;

    Row extend(Word word, int start, int length) const {
        const int shift = 4*(degree-start-length);
        const Word outside = word & ~(mask_nibbles(length) << shift);
        const Rule& rule = proper.at(subword(word, degree, start, length));
        Row row;
        row.reserve(rule.size());
        for (auto [middle, value] : rule)
            row.emplace_back(index.at(outside | (middle << shift)), value);
        return row;
    }

    void insert(std::vector<Scalar>& row) {
        reduce(row);
        for (int i : initially_normal) {
            if (row[i] == zero) continue;
            const Scalar leading = row[i];
            for (int j : initially_normal)
                if (row[j] != zero) pivots[i].emplace_back(j, field.divide(row[j], leading));
            break;
        }
    }

public:
    Interval(const Field& field, const Rules& proper, int degree, int subset)
        : field(field), proper(proper), degree(degree) {
        std::vector<int> digits;
        for (int i = 0; i < 9; ++i)
            if (subset & (1 << i)) digits.push_back(i+1);
        do {
            Word word = 0;
            for (int digit : digits) word = (word << 4) | digit;
            index.emplace(word, static_cast<int>(words.size()));
            words.push_back(word);
        } while (std::next_permutation(digits.begin(), digits.end()));

        pivots.resize(words.size());
        for (int i = 0; i < static_cast<int>(words.size()); ++i) {
            Word word = words[i];
            std::vector<int> left, right;
            for (int length = 3; length < degree; ++length) {
                for (int start = 0; start+length <= degree; ++start) {
                    if (!proper.count(subword(word, degree, start, length))) continue;
                    if (pivots[i].empty()) pivots[i] = extend(word, start, length);
                    if (start == 0) left.push_back(length);
                    if (start+length == degree) right.push_back(length);
                }
            }
            if (pivots[i].empty()) initially_normal.push_back(i);
            for (int a : left)
                for (int b : right)
                    if (a+b > degree) overlaps.push_back({word, a, b});
        }
    }

    void reduce(std::vector<Scalar>& row) const {
        for (int i = 0; i < static_cast<int>(words.size()); ++i) {
            Scalar c = row[i];
            if (c == zero) continue;
            for (auto [j, b] : pivots[i])
                row[j] = field.subtract(row[j], field.multiply(c, b));
        }
    }

    void complete(const std::vector<Scalar>& cube) {
        std::vector<Scalar> row(words.size(), zero);
        // At nine both endpoints coincide: Q imposes centrality of A^3, so
        // no generator consisting only of the top cube is inserted.
        if (degree < 9) {
            for (int i = 0; i < static_cast<int>(words.size()); ++i)
                row[i] = cube[path_index(words[i], degree)];
            insert(row);
        }
        // Disjoint substitutions commute; overlaps in proper subwords have
        // already been treated. Only prefix/suffix overlaps spanning this
        // entire word can require a new rule.
        for (auto [word, left, right] : overlaps) {
            std::fill(row.begin(), row.end(), zero);
            for (auto [i, v] : extend(word, 0, left)) row[i] = v;
            for (auto [i, v] : extend(word, degree-right, right)) row[i] = field.subtract(row[i], v);
            insert(row);
        }
    }

    std::size_t save_new_rules(Rules& added) const {
        std::size_t dimension = 0;
        for (int i : initially_normal) {
            if (pivots[i].empty()) {
                ++dimension;
            } else {
                Rule rule;
                for (auto [j, c] : pivots[i]) rule.emplace_back(words[j], c);
                added.emplace(words[i], std::move(rule));
            }
        }
        return dimension;
    }
};

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: reduce_cubic_nine_paths DIRECTORY\n";
        return 2;
    }
    const std::filesystem::path directory(argv[1]);
    Field field{read_table(directory / "zech.bin", order)};
    Rules rules;
    for (int degree = 3; degree <= 9; ++degree) {
        int count = 1;
        for (int i = 0; i < degree; ++i) count *= 9-i;
        std::vector<Scalar> cube;
        if (degree < 9) cube = read_table(directory / ("cube"+std::to_string(degree)+".bin"), count);
        Rules added;
        std::size_t dimension = 0;
        for (int subset = 1; subset < 512; ++subset) {
            if (__builtin_popcount(static_cast<unsigned>(subset)) != degree) continue;
            Interval interval(field, rules, degree, subset);
            interval.complete(cube);
            dimension += interval.save_new_rules(added);
            if (degree == 9) {
                auto difference = read_table(directory / "difference.bin", count);
                interval.reduce(difference);
                if (std::any_of(difference.begin(), difference.end(), [](Scalar x){ return x != zero; }))
                    throw std::runtime_error("nonzero remainder");
                std::cout << "zero remainder on " << count << " paths\n";
                if (dimension != 38276) throw std::runtime_error("unexpected top dimension");
            }
        }
        std::cout << "length " << degree << ", new rules " << added.size()
                  << ", sum of quotient dimensions " << dimension << std::endl;
        rules.merge(added);
    }
}
