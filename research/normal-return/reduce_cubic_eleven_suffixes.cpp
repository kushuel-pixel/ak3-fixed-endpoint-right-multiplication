// Quotient of chain shuffles by cubic and quartic or quintic interval rows.
// Tables and the lexicographically ordered power row come from check_cubic_eleven_power.py.
#include "cubic_path_reduction.hpp"
#include <array>
#include <atomic>
#include <future>
#include <map>

namespace {
using Vector = std::vector<Scalar>;
using Matrix = std::vector<Row>;

struct Edge {
    int label, destination, offset;
    Matrix prepend;
};

struct State {
    int dimension = 0;
    int width = 0;
    std::size_t paths = 0;
    std::vector<Edge> edges;
};

using Path = std::array<const Edge*, 5>;
struct Term { Path path; Scalar coefficient; };
using Groups = std::map<int, std::vector<Term>>;

bool insert_pivot(const Field& field, Vector& row, int first, Matrix& pivots, std::vector<bool>& used) {
    const int width = static_cast<int>(row.size());
    for (int j = first; j < width; ++j) {
        Scalar lead = row[j];
        if (lead == zero) continue;
        if (!used[j]) {
            used[j] = true;
            for (int k = j+1; k < width; ++k)
                if (row[k] != zero) pivots[j].emplace_back(k, Field::divide(row[k], lead));
            return true;
        }
        for (auto [k, value] : pivots[j])
            row[k] = field.subtract(row[k], Field::wrap(lead + value));
    }
    return false;
}

int reduce_remainder(const Field& field, Vector& remainder, const Matrix& pivots, const std::vector<bool>& used) {
    for (std::size_t j = 0; j < remainder.size(); ++j) {
        Scalar lead = remainder[j];
        if (lead == zero || !used[j]) continue;
        for (auto [k, value] : pivots[j])
            remainder[k] = field.subtract(remainder[k], Field::wrap(lead + value));
        remainder[j] = zero;
    }
    return static_cast<int>(std::count_if(remainder.begin(), remainder.end(), [](Scalar v){ return v != zero; }));
}

class SuffixQuotient {
    const Field& field;
    const Vector& quartics;
    const Vector& quintics;
    bool reverse;
    int alphabet_size;
    unsigned excluded_pair;
    std::vector<State> states;

    // Both factors are nonzero. Field elements are logarithms, with order representing zero.
    void add_multiple(Vector& result, const Row& row, Scalar factor, int offset = 0) const {
        for (auto [j, value] : row) {
            Scalar product = Field::wrap(factor + value);
            // Adding a product is subtracting its negative (log(-1) = order/2).
            result[offset+j] = field.subtract(result[offset+j], Field::wrap(product + order/2));
        }
    }

    void collect(int id, int length, int depth, Path& path, Groups& groups, unsigned seen = 0) const {
        if (depth == length) {
            if (!states[id].dimension) return;
            Scalar coefficient = one;
            if (length >= 4) {
                int code = 0;
                for (int k = 0; k < length; ++k)
                    code = alphabet_size*code + path[reverse ? length-1-k : k]->label;
                coefficient = (length == 4 ? quartics : quintics).at(code);
            }
            if (coefficient != zero) groups[id].push_back({path, coefficient});
            return;
        }
        for (const Edge& edge : states[id].edges) {
            // Anything with a suffix in a zero quotient already vanishes.
            if (!states[edge.destination].dimension) continue;
            // Leave intervals containing both cut labels for a later joint reduction.
            unsigned labels = seen | ((1U << edge.label) & excluded_pair);
            if (excluded_pair && labels == excluded_pair) continue;
            path.at(depth) = &edge;
            collect(edge.destination, length, depth+1, path, groups, labels);
        }
    }

    Row prepend(const Edge& edge, int dimension, const Row& suffix) const {
        if (suffix.size() == 1) {
            const auto [j, scale] = suffix.front();
            Row result = edge.prepend[j];
            for (auto& entry : result) entry.second = Field::wrap(scale + entry.second);
            return result;
        }
        Vector dense(dimension, zero);
        for (auto [j, value] : suffix) add_multiple(dense, edge.prepend[j], value);
        Row result;
        for (int j = 0; j < dimension; ++j)
            if (dense[j] != zero) result.emplace_back(j, dense[j]);
        return result;
    }

    void add_term(Vector& row, const Term& term, int length, int column) const {
        Row suffix{{column, term.coefficient}};
        for (int k = length-1; k > 0; --k) {
            suffix = prepend(*term.path[k], states[term.path[k-1]->destination].dimension, suffix);
            if (suffix.empty()) return;
        }
        add_multiple(row, suffix, one, term.path[0]->offset);
    }

    // Nonempty-prefix relations already hold in the direct sum over first edges.
    // Group each remaining interval by its destination, keeping all suffix basis vectors.
    template<typename VisitRow>
    void interval_rows(int id, int width, VisitRow visit) const {
        const int last = quintics.empty() ? 4 : 5;
        for (int length = 3; length <= last; ++length) {
            Groups groups;
            Path path{};
            collect(id, length, 0, path, groups);
            for (const auto& [dest, terms] : groups) {
                for (int b = 0; b < states[dest].dimension; ++b) {
                    Vector row(width, zero);
                    for (const Term& term : terms) add_term(row, term, length, b);
                    Row sparse;
                    for (int j = 0; j < width; ++j)
                        if (row[j] != zero) sparse.emplace_back(j, row[j]);
                    if (!sparse.empty() && !visit(std::move(sparse))) return;
                }
            }
        }
    }

    void solve(int id, const std::filesystem::path* decision_file, bool stream_root = false) {
        State& state = states[id];
        int width = 0;
        for (Edge& edge : state.edges) {
            const State& child = states[edge.destination];
            edge.offset = width;
            width += child.dimension;
            state.paths += child.paths;
        }
        state.width = width;
        Matrix pivots(width);
        std::vector<bool> used(width);
        int rank = 0;
        Vector remainder;
        if (decision_file) {
            Vector weights = read_table(*decision_file, state.paths);
            remainder.assign(width, zero);
            std::size_t first = 0;
            for (const Edge& edge : state.edges) {
                Vector image = project(edge.destination, weights, first);
                std::copy(image.begin(), image.end(), remainder.begin() + edge.offset);
                first += states[edge.destination].paths;
            }
            const int support = reduce_remainder(field, remainder, pivots, used);
            std::cout << "decision input: paths " << state.paths << ", states " << states.size()
                      << ", root width " << width << ", initial support " << support << std::endl;
            if (support == 0) {
                std::cout << "decision zero before root rows\n";
                return;
            }
        }
        bool early_zero = false;
        std::size_t rows_used = 0;
        int checked_rank = 0;
        if (width) {
            Vector row(width);
            auto insert_row = [&](Row sparse) {
                ++rows_used;
                int previous_rank = rank;
                std::fill(row.begin(), row.end(), zero);
                for (auto [j, value] : sparse) row[j] = value;
                int first = sparse.front().first;
                // Release each input row as the echelon basis grows.
                Row{}.swap(sparse);
                rank += insert_pivot(field, row, first, pivots, used);
                // Dependent rows can dominate late in the run, so also check
                // after a block of input rows when the basis has changed.
                if (decision_file && rank != checked_rank &&
                    (rows_used % 256 == 0 || (rank != previous_rank && rank % 256 == 0))) {
                    checked_rank = rank;
                    early_zero = reduce_remainder(field, remainder, pivots, used) == 0;
                }
                if (stream_root && rows_used % 2048 == 0)
                    std::cerr << "root rows " << rows_used << ", pivots " << rank << '\n';
                return !early_zero && rank != width;
            };
            if (stream_root) {
                interval_rows(id, width, insert_row);
            } else {
                // Short rows first limit fill-in in the largest suffix states.
                Matrix rows;
                interval_rows(id, width, [&](Row sparse) {
                    rows.push_back(std::move(sparse));
                    return true;
                });
                std::stable_sort(rows.begin(), rows.end(),
                                 [](const Row& a, const Row& b) { return a.size() < b.size(); });
                for (Row& sparse : rows)
                    if (!insert_row(std::move(sparse))) break;
            }
        }

        state.dimension = width-rank;
        if (decision_file) {
            if (early_zero) {
                std::cout << "decision zero with " << rank << " root pivots after " << rows_used << " rows\n";
                return;
            }
            const int support = reduce_remainder(field, remainder, pivots, used);
            std::cout << "decision " << (support ? "nonzero" : "zero") << ", dimension " << state.dimension
                      << ", support " << support << ", root rows " << rows_used << '\n';
            return;
        }
        Matrix normal(width);
        if (state.dimension) {
            int free_column = state.dimension;
            for (int j = width-1; j >= 0; --j) {
                if (!used[j]) {
                    normal[j].emplace_back(--free_column, one);
                    continue;
                }
                Vector image(state.dimension, zero);
                for (auto [k, value] : pivots[j])
                    add_multiple(image, normal[k], Field::wrap(value + order/2));
                for (int k = 0; k < state.dimension; ++k)
                    if (image[k] != zero) normal[j].emplace_back(k, image[k]);
            }
        }
        for (Edge& edge : state.edges)
            for (int j = 0; j < states[edge.destination].dimension; ++j)
                edge.prepend.push_back(std::move(normal[edge.offset+j]));
    }

    Vector project(int id, const Vector& weights, std::size_t first) const {
        const State& state = states[id];
        if (!state.dimension) return {};
        if (state.edges.empty()) return {weights.at(first)};
        Vector result(state.dimension, zero);
        for (const Edge& edge : state.edges) {
            Vector child = project(edge.destination, weights, first);
            for (int j = 0; j < static_cast<int>(child.size()); ++j)
                if (child[j] != zero) add_multiple(result, edge.prepend[j], child[j]);
            first += states[edge.destination].paths;
        }
        return result;
    }

    // Find the lexicographic index of a path representing a given unit vector.
    std::size_t unit_index(int id, int column) const {
        if (states[id].edges.empty()) return 0;
        std::size_t first = 0;
        for (const Edge& edge : states[id].edges) {
            for (int j = 0; j < static_cast<int>(edge.prepend.size()); ++j)
                if (edge.prepend[j] == Row{{column, one}})
                    return first + unit_index(edge.destination, j);
            first += states[edge.destination].paths;
        }
        throw std::runtime_error("no path for a free column");
    }

    Word word_at(int id, std::size_t ordinal) const {
        if (states[id].edges.empty()) return 0;
        for (const Edge& edge : states[id].edges) {
            const std::size_t count = states[edge.destination].paths;
            if (ordinal < count) {
                const Word tail = word_at(edge.destination, ordinal);
                int shift = 0;
                for (Word rest = tail; rest; rest >>= 4) shift += 4;
                return (Word(edge.label + 1) << shift) | tail;
            }
            ordinal -= count;
        }
        throw std::runtime_error("path index out of range");
    }

    const Edge& step(int id, int label) const {
        for (const Edge& edge : states[id].edges)
            if (edge.label == label) return edge;
        throw std::runtime_error("edge label missing");
    }

public:
    SuffixQuotient(const Field& field, const Vector& quartics, const Vector& quintics, bool reverse, int alphabet_size,
                   const std::vector<std::vector<int>>& chains, const std::filesystem::path* decision_file,
                   int jobs, bool stream_root, unsigned excluded_pair, int layers_to_skip = 0)
        : field(field), quartics(quartics), quintics(quintics), reverse(reverse), alphabet_size(alphabet_size),
          excluded_pair(excluded_pair) {
        int size = 1;
        int letters = 0;
        std::vector<int> strides;
        for (const auto& chain : chains) {
            strides.push_back(size);
            size *= chain.size()+1;
            letters += static_cast<int>(chain.size());
        }
        states.resize(size);
        states.back().dimension = 1;
        states.back().paths = 1;
        std::vector<std::vector<int>> layers(letters + 1);
        for (int id = size-2; id >= 0; --id) {
            int remaining = 0;
            for (std::size_t k = 0; k < chains.size(); ++k) {
                int length = chains[k].size();
                int pos = id/strides[k] % (length+1);
                remaining += length - pos;
                if (pos < length) {
                    int label = chains[k][reverse ? length-1-pos : pos];
                    states[id].edges.push_back({label, id+strides[k], 0, {}});
                }
            }
            layers[remaining].push_back(id);
        }
        for (int n = 1; n <= letters; ++n) {
            const auto& layer = layers[n];
            if (n > letters - layers_to_skip) {
                for (int id : layer) {
                    State& state = states[id];
                    for (Edge& edge : state.edges) {
                        edge.offset = state.width;
                        const State& child = states[edge.destination];
                        state.width += child.dimension;
                        state.paths += child.paths;
                    }
                }
                continue;
            }
            const int workers = std::min(jobs, static_cast<int>(layer.size()));
            if (workers == 1) {
                for (int id : layer) solve(id, id == 0 ? decision_file : nullptr, id == 0 && stream_root);
            } else {
                // Outgoing edges always go to the preceding layer. Threads in
                // this layer write separate states and read only completed ones.
                std::atomic<std::size_t> next{0};
                std::vector<std::future<void>> running;
                for (int j = 0; j < workers; ++j) {
                    running.push_back(std::async(std::launch::async, [&] {
                        for (std::size_t k = next++; k < layer.size(); k = next++) solve(layer[k], nullptr);
                    }));
                }
                for (auto& worker : running) worker.get();
            }
            if ((decision_file && n < letters) || layers_to_skip) {
                int width = 0;
                for (int id : layer) width = std::max(width, states[id].width);
                std::cerr << "suffix length " << n << ", states " << layer.size() << ", max width " << width << '\n';
            }
        }
    }

    std::size_t path_count(int id = 0) const { return states[id].paths; }
    int dimension(int id) const { return states[id].dimension; }
    int width(int id) const { return states[id].width; }
    const std::vector<Edge>& outgoing(int id) const { return states[id].edges; }
    int advance(int id, int label) const { return step(id, label).destination; }
    Vector image_weights(int id, const Vector& weights) const {
        if (weights.size() != states[id].paths) throw std::runtime_error("block weight count");
        return project(id, weights, 0);
    }
    Word basis_word(int id, int column) const { return word_at(id, unit_index(id, column)); }

    Row image_word(int id, Word word, int degree) const {
        if (!states[id].dimension) return {};
        if (degree == 0) return {{0, one}};
        const Edge& edge = step(id, static_cast<int>(subword(word, degree, 0, 1)) - 1);
        Row tail = image_word(edge.destination, word & mask_nibbles(degree-1), degree-1);
        if (tail.empty()) return {};
        return prepend(edge, states[id].dimension, tail);
    }

    template<typename VisitWord>
    void visit_words(int id, Word prefix, VisitWord& visit) const {
        if (states[id].edges.empty()) {
            visit(prefix);
            return;
        }
        for (const Edge& edge : states[id].edges)
            visit_words(edge.destination, (prefix << 4) | (edge.label + 1), visit);
    }

    template<typename VisitRow>
    void visit_boundary(int id, VisitRow& visit) const {
        interval_rows(id, states[id].width, visit);
    }

    void check_power(const std::filesystem::path& file) const {
        Vector weights = read_table(file, states[0].paths);
        Vector residue = project(0, weights, 0);
        if (!residue.empty()) {
            std::size_t i = unit_index(0, 0);
            if (weights[i] == zero) throw std::runtime_error("missing coefficient at the unit path");
            // Perturb the actual input, then recompute the entire image.
            weights[i] = field.subtract(weights[i], order/2);
            Vector control = project(0, weights, 0);
            control[0] = field.subtract(control[0], one);
            if (control != residue) throw std::runtime_error("unit-path perturbation failed");
        }
        int maximum_width = 0;
        for (const auto& state : states) maximum_width = std::max(maximum_width, state.width);
        std::cout << states[0].dimension << ' ' << states.size() << ' ' << maximum_width << ' '
                  << std::count_if(residue.begin(), residue.end(), [](Scalar v){ return v != zero; }) << '\n';
    }
};

Word reversed_word(Word word) {
    Word result = 0;
    for (; word; word >>= 4) result = (result << 4) | (word & 15);
    return result;
}

struct EndpointBlock {
    int state = 0;
    int offset = 0;
    Vector weights;
};

struct FoldedColumn {
    // A mirrored column uses the linear image of the reversed unit path.
    int offset = 0;
    int mirror_state = -1;
    int basis = 0;
    Row mirrored;
};

// First impose the relations contained strictly between the endpoints.
// Reversal identifies the two orders of distinct endpoints. Equal endpoints
// still require the differences of each interior basis word and its reverse.
void check_folded(const Vector& weights, const Field& field,
                  const SuffixQuotient& suffixes, const std::vector<int>& labels, int degree, bool exact) {
    constexpr int alphabet_size = 9;
    constexpr int repeated = 8;
    std::array<EndpointBlock, alphabet_size*alphabet_size> blocks;
    auto block = [&](int a, int b) -> EndpointBlock& { return blocks[a*alphabet_size+b]; };
    int width = 0;
    for (int a : labels) {
        for (int b : labels) {
            if (a > b || (a == b && a != repeated)) continue;
            EndpointBlock& entry = block(a, b);
            entry.state = suffixes.advance(suffixes.advance(0, a), b);
            entry.offset = width;
            width += suffixes.dimension(entry.state);
        }
    }
    std::cout << "folded input: paths " << suffixes.path_count()
              << ", endpoint width " << width << std::endl;

    Vector remainder(width, zero);
    {
        if (weights.size() != suffixes.path_count()) throw std::runtime_error("folded path count");
        std::size_t ordinal = 0;
        auto collect_weight = [&](Word word) {
            const int a = static_cast<int>(subword(word, degree, 0, 1)) - 1;
            const int b = static_cast<int>(word & 15) - 1;
            Scalar value = weights[ordinal++];
            if (a > b) return;
            if (a < b && value != zero) value = Field::wrap(value + order/2);  // 2 = -1
            block(a, b).weights.push_back(value);
        };
        suffixes.visit_words(0, 0, collect_weight);
        for (int a : labels) {
            for (int b : labels) {
                if (a > b || (a == b && a != repeated)) continue;
                EndpointBlock& entry = block(a, b);
                const Vector image = suffixes.image_weights(entry.state, entry.weights);
                std::copy(image.begin(), image.end(), remainder.begin() + entry.offset);
                Vector{}.swap(entry.weights);
            }
        }
    }

    Matrix pivots(width);
    std::vector<bool> used(width);
    Vector row(width, zero);
    int rank = 0;
    int checked_rank = 0;
    std::size_t rows = 0;
    auto insert = [&]() {
        const auto first = std::find_if(row.begin(), row.end(), [](Scalar v) { return v != zero; });
        if (first != row.end()) {
            ++rows;
            rank += insert_pivot(field, row, static_cast<int>(first - row.begin()), pivots, used);
        }
        std::fill(row.begin(), row.end(), zero);
    };
    auto subtract_image = [&](const EndpointBlock& entry, Word middle, Scalar factor) {
        for (auto [j, value] : suffixes.image_word(entry.state, middle, degree-2))
            row[entry.offset+j] = field.subtract(row[entry.offset+j], Field::wrap(value + factor));
    };

    const EndpointBlock& equal = block(repeated, repeated);
    for (int j = 0; j < suffixes.dimension(equal.state); ++j) {
        row[equal.offset+j] = one;
        subtract_image(equal, reversed_word(suffixes.basis_word(equal.state, j)), one);
        insert();
    }
    checked_rank = rank;
    std::cout << "folded equal-endpoint pivots " << rank
              << ", boundary width " << width-rank << std::endl;
    if (!exact && reduce_remainder(field, remainder, pivots, used) == 0) {
        std::cout << "folded decision zero before boundary rows\n";
        return;
    }

    // The other boundary is the reverse of this one. All suffix relations
    // already hold inside the endpoint blocks, so a suffix basis suffices.
    for (int b : labels) {
        const int begin = suffixes.advance(0, b);
        std::vector<FoldedColumn> columns(suffixes.width(begin));
        for (const Edge& edge : suffixes.outgoing(begin)) {
            const int a = edge.label;
            const EndpointBlock& entry = block(std::min(a, b), std::max(a, b));
            for (int j = 0; j < suffixes.dimension(edge.destination); ++j) {
                FoldedColumn& column = columns[edge.offset+j];
                column.offset = entry.offset;
                column.basis = j;
                if (a > b) column.mirror_state = entry.state;
            }
        }
        bool target_zero = false;
        auto visit = [&](const Row& original) {
            for (auto [i, coefficient] : original) {
                FoldedColumn& column = columns[i];
                if (column.mirror_state < 0) {
                    row[column.offset+column.basis] = coefficient;
                    continue;
                }
                if (column.mirrored.empty()) {
                    const Word unit = suffixes.basis_word(column.mirror_state, column.basis);
                    column.mirrored = suffixes.image_word(column.mirror_state, reversed_word(unit), degree-2);
                    if (column.mirrored.empty()) throw std::runtime_error("reversal lost a basis vector");
                }
                const Scalar negative = Field::wrap(coefficient + order/2);
                for (auto [j, value] : column.mirrored) {
                    const int dest = column.offset+j;
                    row[dest] = field.subtract(row[dest], Field::wrap(value + negative));
                }
            }
            insert();
            if (!exact && rank != checked_rank && (rows % 256 == 0 || rank == width)) {
                checked_rank = rank;
                target_zero = reduce_remainder(field, remainder, pivots, used) == 0;
            }
            return !target_zero && rank != width;
        };
        suffixes.visit_boundary(begin, visit);
        std::cerr << "folded endpoint " << b << ", rows " << rows << ", pivots " << rank << '\n';
        if (rank == width) break;
        if (target_zero) {
            std::cout << "folded decision zero with " << rank << " pivots after " << rows << " rows\n";
            return;
        }
    }
    const int support = reduce_remainder(field, remainder, pivots, used);
    std::cout << "folded decision " << (support ? "nonzero" : "zero")
              << ", dimension " << width-rank << ", support " << support << ", rows " << rows << '\n';
}

void check_reversed_table(const Vector& table, int degree) {
    for (int i = 0; i < static_cast<int>(table.size()); ++i) {
        int reversed = 0;
        int code = i;
        for (int k = 0; k < degree; ++k) {
            reversed = 9*reversed + code%9;
            code /= 9;
        }
        Scalar expected = table[i];
        if (degree == 4 && expected != zero) expected = Field::wrap(expected + order/2);
        if (table[reversed] != expected) throw std::runtime_error("invalid interval reversal sign");
    }
}

int read_jobs(int argc, char** argv, int& arg) {
    if (argc <= arg || std::string(argv[arg]) != "--jobs") return 1;
    if (argc <= arg+1) throw std::runtime_error("missing jobs value");
    const int jobs = std::stoi(argv[arg+1]);
    if (jobs <= 0) throw std::runtime_error("jobs must be positive");
    arg += 2;
    return jobs;
}

int folded_main(int argc, char** argv, const std::filesystem::path& directory, bool exact) {
    int arg = 3;
    const bool quintic = argc > arg && std::string(argv[arg]) == "--quintic";
    arg += quintic;
    const int jobs = read_jobs(argc, argv, arg);
    if (argc != arg+1) throw std::runtime_error("folded mode requires the singleton count");
    const int singletons = std::stoi(argv[arg]);
    if (singletons < 3 || singletons > 8) throw std::runtime_error("folded mode uses 3 to 8 singleton labels");
    std::vector<std::vector<int>> chains;
    std::vector<int> labels;
    for (int i = 0; i < singletons; ++i) {
        chains.push_back({i});
        labels.push_back(i);
    }
    chains.push_back({8, 8, 8});
    labels.push_back(8);
    Field field{read_table(directory / "zech.bin", order)};
    Vector quartics = read_table(directory / "quartics.bin", 9*9*9*9);
    Vector quintics = quintic ? read_table(directory / "quintics.bin", 9*9*9*9*9) : Vector{};
    check_reversed_table(quartics, 4);
    check_reversed_table(quintics, 5);
    const int degree = singletons+3;
    std::size_t paths = 1;
    for (int k = 4; k <= degree; ++k) paths *= k;
    const Vector weights = read_table(directory / "forward.bin", paths);
    if (weights != read_table(directory / "reverse.bin", paths))
        throw std::runtime_error("folded target must be reversal invariant");
    SuffixQuotient suffixes(field, quartics, quintics, false, 9, chains, nullptr, jobs, false, 0, 2);
    check_folded(weights, field, suffixes, labels, degree, exact);
    return 0;
}
}

int main(int argc, char** argv) {
    if (argc < 4) throw std::runtime_error(
        "usage: reducer DIRECTORY forward|reverse [--third-orbit [--quintic] [--decision [--stream-root]] "
        "[--jobs N] [--internal-pair A B]] CHAIN_SIZES...; "
        "or reducer DIRECTORY folded|folded-exact [--quintic] [--jobs N] SINGLETONS");
    const std::filesystem::path directory = argv[1];
    const std::string direction = argv[2];
    if (direction == "folded" || direction == "folded-exact")
        return folded_main(argc, argv, directory, direction == "folded-exact");
    if (direction != "forward" && direction != "reverse") throw std::runtime_error("invalid direction");
    const bool third = std::string(argv[3]) == "--third-orbit";
    const bool quintic = third && argc > 4 && std::string(argv[4]) == "--quintic";
    const int optional = 3 + third + quintic;
    const bool decision = third && argc > optional && std::string(argv[optional]) == "--decision";
    int first_size = optional + decision;
    const bool stream_root = decision && argc > first_size && std::string(argv[first_size]) == "--stream-root";
    first_size += stream_root;
    const int jobs = third ? read_jobs(argc, argv, first_size) : 1;
    const int singletons = third ? 8 : 7;
    const int alphabet_size = singletons + 1;
    unsigned excluded_pair = 0;
    if (third && argc > first_size && std::string(argv[first_size]) == "--internal-pair") {
        if (argc <= first_size+2) throw std::runtime_error("missing internal-pair labels");
        int first = std::stoi(argv[first_size+1]);
        int second = std::stoi(argv[first_size+2]);
        if (first < 0 || first >= singletons || second < 0 || second >= singletons || first == second)
            throw std::runtime_error("internal-pair labels must be distinct singletons");
        excluded_pair = (1U << first) | (1U << second);
        first_size += 3;
    }
    std::vector<std::vector<int>> chains;
    int label = 0;
    for (int i = first_size; i < argc; ++i) {
        int size = std::stoi(argv[i]);
        if (size <= 0 || size > singletons-label) throw std::runtime_error("invalid chain size");
        chains.emplace_back();
        for (int j = 0; j < size; ++j) chains.back().push_back(label++);
    }
    if (label != singletons) throw std::runtime_error("wrong number of singleton labels");
    chains.emplace_back(third ? 3 : 4, singletons);
    Field field{read_table(directory / "zech.bin", order)};
    const int square = alphabet_size*alphabet_size;
    Vector quartics = read_table(directory / "quartics.bin", square*square);
    Vector quintics = quintic ? read_table(directory / "quintics.bin", square*square*alphabet_size) : Vector{};
    const auto weight_file = directory / (direction + ".bin");
    SuffixQuotient quotient(field, quartics, quintics, direction == "reverse", alphabet_size, chains,
                            decision ? &weight_file : nullptr, jobs, stream_root, excluded_pair);
    if (!decision) quotient.check_power(weight_file);
}
