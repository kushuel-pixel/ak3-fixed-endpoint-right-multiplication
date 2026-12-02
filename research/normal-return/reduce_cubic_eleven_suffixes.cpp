// Quotient of chain shuffles by cubic and quartic or quintic interval rows.
// Tables and the lexicographically ordered power row come from check_cubic_eleven_power.py.
#include "cubic_path_reduction.hpp"
#include <array>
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
    std::size_t paths = 0;
    std::vector<Edge> edges;
};

using Path = std::array<const Edge*, 5>;
struct Term { Path path; Scalar coefficient; };
using Groups = std::map<int, std::vector<Term>>;

class SuffixQuotient {
    const Field& field;
    const Vector& quartics;
    const Vector& quintics;
    bool reverse;
    int alphabet_size;
    std::vector<State> states;
    int maximum_width = 0;

    // Both factors are nonzero. Field elements are logarithms, with order representing zero.
    void add_multiple(Vector& result, const Row& row, Scalar factor, int offset = 0) const {
        for (auto [j, value] : row) {
            Scalar product = Field::wrap(factor + value);
            // Adding a product is subtracting its negative (log(-1) = order/2).
            result[offset+j] = field.subtract(result[offset+j], Field::wrap(product + order/2));
        }
    }

    void collect(int id, int length, int depth, Path& path, Groups& groups) const {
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
            path.at(depth) = &edge;
            collect(edge.destination, length, depth+1, path, groups);
        }
    }

    void add_term(Vector& row, const Term& term, int length, int column) const {
        Row suffix{{column, term.coefficient}};
        for (int k = length-1; k > 0; --k) {
            const Edge& edge = *term.path[k];
            Vector next(states[term.path[k-1]->destination].dimension, zero);
            for (auto [j, value] : suffix) add_multiple(next, edge.prepend[j], value);
            suffix.clear();
            for (int j = 0; j < static_cast<int>(next.size()); ++j)
                if (next[j] != zero) suffix.emplace_back(j, next[j]);
        }
        add_multiple(row, suffix, one, term.path[0]->offset);
    }

    // Nonempty-prefix relations already hold in the direct sum over first edges.
    // Group each remaining interval by its destination, keeping all suffix basis vectors.
    Matrix interval_rows(int id, int width) const {
        Matrix rows;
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
                    if (!sparse.empty()) rows.push_back(std::move(sparse));
                }
            }
        }
        return rows;
    }

    void solve(int id) {
        State& state = states[id];
        int width = 0;
        for (Edge& edge : state.edges) {
            const State& child = states[edge.destination];
            edge.offset = width;
            width += child.dimension;
            state.paths += child.paths;
        }
        maximum_width = std::max(maximum_width, width);
        Matrix pivots(width);
        std::vector<bool> used(width);
        int rank = 0;
        if (width) {
            // Short rows first limit fill-in in the largest suffix states.
            Matrix rows = interval_rows(id, width);
            std::stable_sort(rows.begin(), rows.end(),
                             [](const Row& a, const Row& b) { return a.size() < b.size(); });
            Vector row(width);
            for (Row& sparse : rows) {
                std::fill(row.begin(), row.end(), zero);
                for (auto [j, value] : sparse) row[j] = value;
                int first = sparse.front().first;
                // Release each input row as the echelon basis grows.
                Row{}.swap(sparse);
                for (int j = first; j < width; ++j) {
                    Scalar lead = row[j];
                    if (lead == zero) continue;
                    if (!used[j]) {
                        used[j] = true;
                        for (int k = j+1; k < width; ++k)
                            if (row[k] != zero) pivots[j].emplace_back(k, Field::divide(row[k], lead));
                        ++rank;
                        break;
                    }
                    for (auto [k, value] : pivots[j])
                        row[k] = field.subtract(row[k], Field::wrap(lead + value));
                }
                if (rank == width) break;
            }
        }

        state.dimension = width-rank;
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

public:
    SuffixQuotient(const Field& field, const Vector& quartics, const Vector& quintics, bool reverse, int alphabet_size,
                   const std::vector<std::vector<int>>& chains)
        : field(field), quartics(quartics), quintics(quintics), reverse(reverse), alphabet_size(alphabet_size) {
        int size = 1;
        std::vector<int> strides;
        for (const auto& chain : chains) {
            strides.push_back(size);
            size *= chain.size()+1;
        }
        states.resize(size);
        states.back().dimension = 1;
        states.back().paths = 1;
        // Advancing any chain increases the mixed-radix index.
        for (int id = size-2; id >= 0; --id) {
            for (std::size_t k = 0; k < chains.size(); ++k) {
                int length = chains[k].size();
                int pos = id/strides[k] % (length+1);
                if (pos < length) {
                    int label = chains[k][reverse ? length-1-pos : pos];
                    states[id].edges.push_back({label, id+strides[k], 0, {}});
                }
            }
            solve(id);
        }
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
        std::cout << states[0].dimension << ' ' << states.size() << ' ' << maximum_width << ' '
                  << std::count_if(residue.begin(), residue.end(), [](Scalar v){ return v != zero; }) << '\n';
    }
};
}

int main(int argc, char** argv) {
    if (argc < 4) throw std::runtime_error(
        "usage: reducer DIRECTORY forward|reverse [--third-orbit [--quintic]] CHAIN_SIZES...");
    const std::filesystem::path directory = argv[1];
    const std::string direction = argv[2];
    if (direction != "forward" && direction != "reverse") throw std::runtime_error("invalid direction");
    const bool third = std::string(argv[3]) == "--third-orbit";
    const bool quintic = third && argc > 4 && std::string(argv[4]) == "--quintic";
    const int singletons = third ? 8 : 7;
    const int alphabet_size = singletons + 1;
    std::vector<std::vector<int>> chains;
    int label = 0;
    for (int i = 3 + third + quintic; i < argc; ++i) {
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
    SuffixQuotient quotient(field, quartics, quintics, direction == "reverse", alphabet_size, chains);
    quotient.check_power(directory / (direction + ".bin"));
}
