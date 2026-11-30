#pragma once

// Rooted multilinear reduction for octets with relations on intervals of lengths 3–5.
#include <algorithm>
#include <array>
#include <filesystem>
#include <fstream>
#include <set>
#include <stdexcept>
#include <vector>

using Word = std::vector<int>;
using Octet = std::array<int, 8>;
namespace fs = std::filesystem;

inline int factorial(int n) {
    int f = 1;
    for (int i = 2; i <= n; ++i) f *= i;
    return f;
}

inline int word_code(const Word& word) {
    int code = 1;
    for (int label : word) code = 8*code+label;
    return code;
}

struct Term { int cube, prefix_block, suffix_rank; };
using Relation = std::vector<Term>;

struct Layout {
    Word labels;
    std::vector<Relation> rows;
};

struct Plan {
    std::array<Layout, 128> subsets;
    std::set<int> cube_words;

    Plan() {
        std::vector<int> ranks(1 << 22);
        for (int mask = 1; mask < 128; ++mask) {
            Layout& layout = subsets[mask];
            Word& labels = layout.labels;
            for (int i = 0; i < 7; ++i)
                if (mask & (1 << i)) labels.push_back(i);
            Word word = labels;
            int rank = 0;
            do { ranks[word_code(word)] = rank++; } while (std::next_permutation(word.begin(), word.end()));

            auto term = [&](const Word& w, const Word& inner) {
                const int cube = word_code(inner);
                cube_words.insert(cube);
                const int block = std::find(labels.begin(), labels.end(), w.front())-labels.begin();
                return Term{cube, block, ranks[word_code(Word(w.begin()+1, w.end()))]};
            };

            // Same ordering as remaining_relations() in the Python verifier.
            // The terminal letter 7 is implicit on w and explicit on inner.
            if (labels.size() >= 2 && labels.size() <= 4) {
                Relation row;
                Word w = labels;
                do {
                    Word inner = w;
                    inner.push_back(7);
                    row.push_back(term(w, inner));
                } while (std::next_permutation(w.begin(), w.end()));
                layout.rows.push_back(std::move(row));
            }
            for (int length = 3; length <= 5 && length <= int(labels.size()); ++length) {
                std::vector<int> selected(labels.size());
                std::fill_n(selected.begin(), length, 1);
                do {
                    Word inner, suffix;
                    for (std::size_t i = 0; i < labels.size(); ++i)
                        (selected[i] ? inner : suffix).push_back(labels[i]);
                    do {
                        Relation row;
                        Word perm = inner;
                        do {
                            Word w = perm;
                            w.insert(w.end(), suffix.begin(), suffix.end());
                            row.push_back(term(w, perm));
                        } while (std::next_permutation(perm.begin(), perm.end()));
                        layout.rows.push_back(std::move(row));
                    } while (std::next_permutation(suffix.begin(), suffix.end()));
                } while (std::prev_permutation(selected.begin(), selected.end()));
            }
        }
    }
};

template<class F> F read_sweep_field(std::istream& in);

inline void require_end(std::istream& in) {
    if (in.peek() != std::char_traits<char>::eof()) throw std::runtime_error("extra input data");
}

template<class F, int RootCount>
struct CommutatorTable {
    std::vector<F> values = std::vector<F>(2*RootCount*RootCount*RootCount);

    explicit CommutatorTable(const fs::path& path) {
        std::ifstream in(path, std::ios::binary);
        for (int length = 1; length <= 3; ++length) {
            for (int i = 0; i < RootCount; ++i) {
                const int a = RootCount+i;
                if (length == 1) { values[a] = read_sweep_field<F>(in); continue; }
                for (int j = 0; j < RootCount; ++j) {
                    if (i == j) continue;
                    const int b = a*RootCount+j;
                    if (length == 2) { values[b] = read_sweep_field<F>(in); continue; }
                    for (int k = 0; k < RootCount; ++k)
                        if (k != i && k != j) values[b*RootCount+k] = read_sweep_field<F>(in);
                }
            }
        }
        require_end(in);
    }

    F cube(const Word& path) const {
        // A^3-I=(A-I)^3. A has weight zero, so cuts have no diagonal twist.
        const int size = path.size();
        int codes[5][4]{};
        for (int start = 0; start < size; ++start) {
            int code = 1;
            for (int len = 1; len <= 3 && start+len <= size; ++len) {
                code = code*RootCount+path[start+len-1];
                codes[start][len] = code;
            }
        }
        F sum;
        for (int i = 1; i <= 3; ++i)
            for (int j = 1; j <= 3; ++j) {
                const int k = size-i-j;
                if (k >= 1 && k <= 3)
                    sum = sum + values[codes[0][i]] * values[codes[i][j]] * values[codes[i+j][k]];
            }
        return sum;
    }
};

template<class F>
struct NormalForms {
    int dimension = 0;
    std::vector<F> values;  // permutation rank, then free column
};

template<class F>
struct Echelon {
    int width, rank = 0;
    std::vector<std::vector<F>> pivots;
    explicit Echelon(int n): width(n), pivots(n) {}

    void insert(std::vector<F>& row) {
        for (int col = 0; col < width; ++col) {
            const F scale = row[col];
            if (scale.zero()) continue;
            auto& pivot = pivots[col];
            if (pivot.empty()) {
                const F inverse = scale.inverse();
                pivot.resize(width);
                for (int j = col+1; j < width; ++j)
                    if (!row[j].zero()) pivot[j] = row[j]*inverse;
                ++rank;
                return;
            }
            for (int j = col+1; j < width; ++j)
                if (!pivot[j].zero()) row[j] = row[j]-scale*pivot[j];
        }
    }

    std::vector<F> quotient() const {
        const int dim = width-rank;
        int free = dim;
        std::vector<F> transform(width*dim);
        for (int col = width-1; col >= 0; --col) {
            F* row = &transform[col*dim];
            if (pivots[col].empty()) {
                row[--free] = F::one();
                continue;
            }
            for (int j = col+1; j < width; ++j) {
                const F& scale = pivots[col][j];
                if (scale.zero()) continue;
                const F* rhs = &transform[j*dim];
                for (int k = 0; k < dim; ++k)
                    if (!rhs[k].zero()) row[k] = row[k]-scale*rhs[k];
            }
        }
        return transform;
    }
};

struct Outcome { int width, minor_rank, dimension; };

// Consecutive octets often differ in only the last degree-31 index. A
// shorter suffix depends only on its own labels and the fixed endpoint.
template<class F>
struct SuffixCache {
    Octet previous;
    std::array<NormalForms<F>, 128> forms;
    SuffixCache() { previous.fill(-1); }
};

template<class F, int RootCount>
Outcome solve(const Octet& roots, const Plan& plan, const CommutatorTable<F, RootCount>& commutator,
              const std::set<int>& minor, std::istream* reference = nullptr, SuffixCache<F>* cache = nullptr) {
    std::vector<F> cubes(1 << 16);
    for (int code : plan.cube_words) {
        Word path;
        for (int n = code; n > 1; n >>= 3) path.push_back(roots[n & 7]);
        std::reverse(path.begin(), path.end());
        cubes[code] = commutator.cube(path);
    }
    std::array<NormalForms<F>, 128> local_forms;
    auto& forms = cache ? cache->forms : local_forms;
    int unchanged = 0;
    if (cache && cache->previous.back() == roots.back()) {
        for (int i = 0; i < 7; ++i)
            if (cache->previous[i] == roots[i]) unchanged |= 1 << i;
    }
    forms[0] = {1, {F::one()}};
    for (int mask = 1; mask < 128; ++mask) {
        if (mask != 127 && (mask & unchanged) == mask) continue;
        const Layout& layout = plan.subsets[mask];
        std::vector<int> offset;
        int width = 0;
        for (int label : layout.labels) {
            offset.push_back(width);
            width += forms[mask ^ (1 << label)].dimension;
        }
        Echelon<F> matrix(width);
        std::vector<F> row(width);
        auto insert = [&](int index) {
            std::fill(row.begin(), row.end(), F{});
            for (const Term term : layout.rows[index]) {
                const auto& child = forms[mask ^ (1 << layout.labels[term.prefix_block])];
                const F& scale = cubes[term.cube];
                if (scale.zero() || !child.dimension) continue;
                const F* suffix = &child.values[term.suffix_rank*child.dimension];
                F* dst = &row[offset[term.prefix_block]];
                for (int j = 0; j < child.dimension; ++j)
                    if (!suffix[j].zero()) dst[j] = dst[j]+scale*suffix[j];
            }
            if (mask == 127 && reference) {
                if (width != 140) throw std::runtime_error("reference width");
                for (const F& value : row)
                    if (!(value == read_sweep_field<F>(*reference))) throw std::runtime_error("reference matrix mismatch");
            }
            matrix.insert(row);
        };
        if (mask == 127) {
            for (int index : minor) insert(index);
            const int minor_rank = matrix.rank;
            for (int i = 0; matrix.rank < width && i < int(layout.rows.size()); ++i)
                if (!minor.count(i)) insert(i);
            if (cache) cache->previous = roots;
            return {width, minor_rank, width-matrix.rank};
        }
        for (int i = 0; matrix.rank < width && i < int(layout.rows.size()); ++i) insert(i);
        NormalForms<F>& result = forms[mask];
        const int dim = result.dimension = width-matrix.rank;
        if (!dim) continue;
        const auto transform = matrix.quotient();
        const int permutations = factorial(layout.labels.size()-1);
        result.values.assign(layout.labels.size()*permutations*dim, F{});
        for (int block = 0; block < int(layout.labels.size()); ++block) {
            const auto& child = forms[mask ^ (1 << layout.labels[block])];
            for (int r = 0; r < permutations; ++r) {
                F* dst = &result.values[(block*permutations+r)*dim];
                for (int col = 0; col < child.dimension; ++col) {
                    const F& scale = child.values[r*child.dimension+col];
                    if (scale.zero()) continue;
                    const F* src = &transform[(offset[block]+col)*dim];
                    for (int j = 0; j < dim; ++j)
                        if (!src[j].zero()) dst[j] = dst[j]+scale*src[j];
                }
            }
        }
    }
    throw std::logic_error("missing top interval");
}
