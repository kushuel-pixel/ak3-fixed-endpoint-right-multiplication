#pragma once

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
using Word = std::uint64_t;  // distinct labels stored as nonzero nibbles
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

// Lexicographic rank among all partial permutations of the alphabet.
int path_index(Word word, int degree, int alphabet_size) {
    int used = 0;
    int rank = 0;
    for (int i = 0; i < degree; ++i) {
        int digit = static_cast<int>(subword(word, degree, i, 1)) - 1;
        int smaller_used = __builtin_popcount(static_cast<unsigned>(used & ((1 << digit)-1)));
        rank = (alphabet_size-i)*rank + digit - smaller_used;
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
    Interval(const Field& field, const Rules& proper, int degree, int subset, int last_label = -1)
        : field(field), proper(proper), degree(degree) {
        std::vector<int> digits;
        for (int i = 0; (subset >> i) != 0; ++i)
            if (subset & (1 << i)) digits.push_back(i+1);
        // A relation involving the distinguished label can only occur as a suffix.
        // Relations on subsets without that label may still occur anywhere.
        const bool fixed_end = last_label >= 0 && (subset & (1 << last_label));
        if (fixed_end) digits.erase(std::find(digits.begin(), digits.end(), last_label+1));
        do {
            Word word = 0;
            for (int digit : digits) word = (word << 4) | digit;
            if (fixed_end) word = (word << 4) | (last_label+1);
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

    std::vector<Scalar> select(const std::vector<Scalar>& table, int alphabet_size) const {
        std::vector<Scalar> row;
        row.reserve(words.size());
        for (Word word : words) row.push_back(table[path_index(word, degree, alphabet_size)]);
        return row;
    }

    void complete(std::vector<Scalar> row = {}) {
        if (!row.empty()) insert(row);
        else row.resize(words.size(), zero);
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
