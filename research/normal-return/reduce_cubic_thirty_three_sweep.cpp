// Verify the saved 140 rows over F_(3^62) on blocks of thirty-three-root octets.
#include "cubic_field_62.hpp"
#include <algorithm>
#include <array>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using F = Field62;
using Word = std::vector<int>;
using Octet = std::array<int, 8>;
namespace fs = std::filesystem;

int factorial(int n) {
    int f = 1;
    for (int i = 2; i <= n; ++i) f *= i;
    return f;
}

int word_code(const Word& word) {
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

F read_field(std::istream& in) {
    F result;
    if (!in.read(reinterpret_cast<char*>(result.limbs.data()), 64))
        throw std::runtime_error("incomplete field element");
    const auto* bytes = reinterpret_cast<const unsigned char*>(result.limbs.data());
    if (bytes[62] || bytes[63] || *std::max_element(bytes, bytes+62) > 2)
        throw std::runtime_error("invalid ternary coefficient");
    return result;
}

void require_end(std::istream& in) {
    if (in.peek() != std::char_traits<char>::eof()) throw std::runtime_error("extra input data");
}

struct Commutator {
    std::vector<F> values = std::vector<F>(2*33*33*33);

    explicit Commutator(const fs::path& path) {
        std::ifstream in(path, std::ios::binary);
        for (int length = 1; length <= 3; ++length) {
            for (int i = 0; i < 33; ++i) {
                const int a = 33+i;
                if (length == 1) { values[a] = read_field(in); continue; }
                for (int j = 0; j < 33; ++j) {
                    if (i == j) continue;
                    const int b = a*33+j;
                    if (length == 2) { values[b] = read_field(in); continue; }
                    for (int k = 0; k < 33; ++k)
                        if (k != i && k != j) values[b*33+k] = read_field(in);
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
                code = code*33+path[start+len-1];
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

struct NormalForms {
    int dimension = 0;
    std::vector<F> values;  // permutation rank, then free column
};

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

Outcome solve(const Octet& roots, const Plan& plan, const Commutator& commutator,
              const std::set<int>& minor, std::istream* reference = nullptr) {
    std::vector<F> cubes(1 << 16);
    for (int code : plan.cube_words) {
        Word path;
        for (int n = code; n > 1; n >>= 3) path.push_back(roots[n & 7]);
        std::reverse(path.begin(), path.end());
        cubes[code] = commutator.cube(path);
    }
    std::array<NormalForms, 128> forms;
    forms[0] = {1, {F::one()}};
    for (int mask = 1; mask < 128; ++mask) {
        const Layout& layout = plan.subsets[mask];
        std::vector<int> offset;
        int width = 0;
        for (int label : layout.labels) {
            offset.push_back(width);
            width += forms[mask ^ (1 << label)].dimension;
        }
        Echelon matrix(width);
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
                    if (!(value == read_field(*reference))) throw std::runtime_error("reference matrix mismatch");
            }
            matrix.insert(row);
        };
        if (mask == 127) {
            for (int index : minor) insert(index);
            const int minor_rank = matrix.rank;
            for (int i = 0; matrix.rank < width && i < int(layout.rows.size()); ++i)
                if (!minor.count(i)) insert(i);
            return {width, minor_rank, width-matrix.rank};
        }
        for (int i = 0; matrix.rank < width && i < int(layout.rows.size()); ++i) insert(i);
        NormalForms& result = forms[mask];
        const int dim = result.dimension = width-matrix.rank;
        if (!dim) continue;
        const auto transform = matrix.quotient();
        const int permutations = factorial(layout.labels.size()-1);
        result.values.resize(layout.labels.size()*permutations*dim);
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

Octet parse_case(const std::string& line) {
    Octet roots;
    std::istringstream in(line);
    std::set<int> seen;
    for (int& x : roots)
        if (!(in >> x) || x < 0 || x > 32 || !seen.insert(x).second) throw std::runtime_error("invalid octet");
    in >> std::ws;
    if (!in.eof() || roots.back() != 31 || !std::is_sorted(roots.begin(), roots.end()-1))
        throw std::runtime_error("invalid octet ordering");
    return roots;
}

void controls(const fs::path& dir, const Plan& plan, const Commutator& a, const std::set<int>& rows) {
    std::ifstream arithmetic(dir/"arithmetic.bin", std::ios::binary);
    for (int i = 0; i < 128; ++i) {
        F x = read_field(arithmetic), y = read_field(arithmetic);
        for (const auto& v : {x+y, x-y, x*y, x.inverse()})
            if (!(v == read_field(arithmetic))) throw std::runtime_error("FLINT arithmetic control");
    }
    require_end(arithmetic);
    std::ifstream ref(dir/"reference.bin", std::ios::binary);
    const Octet first{0,1,2,3,4,5,11,31}, second{0,1,2,3,4,10,32,31};
    for (const auto& octet : {first, second}) {
        const Outcome result = solve(octet, plan, a, rows, &ref);
        if (result.minor_rank != 140 || result.dimension) throw std::runtime_error("reference rank");
    }
    require_end(ref);
    const Outcome fallback = solve(second, plan, a, {0});
    if (fallback.width != 140 || fallback.minor_rank != 1 || fallback.dimension)
        throw std::runtime_error("one-row fallback control");
}

int main(int argc, char** argv) {
    try {
        if (argc < 4) throw std::runtime_error("usage: sweep DIRECTORY ROWS --check | {octets|progressions} START COUNT JOBS");
        const fs::path directory(argv[1]);
        std::ifstream row_file(argv[2]);
        std::set<int> rows;
        int number;
        while (row_file >> number) rows.insert(number);
        const Plan plan;
        if (!row_file.eof() || rows.size() != 140 || *rows.begin() < 0 || *rows.rbegin() >= int(plan.subsets[127].rows.size()))
            throw std::runtime_error("invalid saved 140 rows");
        const Commutator commutator(directory/"commutator.bin");
        const std::string selection(argv[3]);
        if (selection == "--check" && argc == 4) {
            controls(directory, plan, commutator, rows);
            std::cout << "FLINT arithmetic, both 140 by 140 matrices and the full-row fallback agree\n";
            return 0;
        }
        if (argc != 7 || (selection != "octets" && selection != "progressions"))
            throw std::runtime_error("invalid batch arguments");
        const int start = std::stoi(argv[4]), count = std::stoi(argv[5]), jobs = std::stoi(argv[6]);
        const int total = selection == "octets" ? 108546 : 30;
        if (start < 0 || count <= 0 || count > total || start > total-count || jobs <= 0)
            throw std::runtime_error("invalid batch range or job count");
        std::ifstream input(directory/(selection+".txt"));
        std::string line;
        std::vector<Octet> cases;
        for (int i = 0; i < start+count; ++i) {
            if (!std::getline(input, line)) throw std::runtime_error("incomplete orbit list");
            if (i >= start) cases.push_back(parse_case(line));
        }
        // Emit bounded, ordered blocks so an interrupted sweep has a usable prefix.
        for (int block = 0; block < count; block += 256) {
            const int size = std::min(256, count-block);
            std::vector<Outcome> results(size);
            #pragma omp parallel for num_threads(jobs) schedule(dynamic)
            for (int i = 0; i < size; ++i) results[i] = solve(cases[block+i], plan, commutator, rows);
            for (int i = 0; i < size; ++i) {
                const auto& result = results[i];
                std::cout << start+block+i << ' ' << result.width << ' ' << result.minor_rank << ' ' << result.dimension << '\n';
            }
            std::cout.flush();
            if (!std::cout) throw std::runtime_error("failed writing orbit results");
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
