// Verify ranked four-plus-four representatives over F_(3^434).
#include "cubic_field_434.hpp"
#include "cubic_octet_sweep.hpp"
#include <iostream>
#include <sstream>
#include <string>
#include <omp.h>

using F = Field434;
using Commutator = CommutatorTable<F, 38>;
constexpr int total = 5075;

template<> F read_sweep_field<F>(std::istream& in) {
    F result;
    for (auto& coeff : result.coeff) {
        auto* p = reinterpret_cast<unsigned char*>(coeff.limbs.data());
        if (!in.read(reinterpret_cast<char*>(p), 64) || p[62] || p[63] ||
            *std::max_element(p, p+62) > 2) throw std::runtime_error("invalid tower coefficient");
    }
    return result;
}

std::vector<Octet> read_cases(const fs::path& path) {
    std::ifstream in(path);
    std::vector<Octet> all;
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream row(line);
        Octet labels;
        for (int& v : labels) if (!(row >> v)) throw std::runtime_error("incomplete quartet labels");
        row >> std::ws;
        if (!row.eof() || labels[7] != 0 || labels[0] < 1 || labels[2] >= 7 ||
            labels[3] != 7 || labels[6] >= 38 || !std::is_sorted(labels.begin(), labels.end()-1) ||
            std::adjacent_find(labels.begin(), labels.end()-1) != labels.end()-1)
            throw std::runtime_error("invalid quartet labels");
        all.push_back(labels);
    }
    if (all.size() != total || !std::is_sorted(all.begin(), all.end()) ||
        std::adjacent_find(all.begin(), all.end()) != all.end())
        throw std::runtime_error("incomplete or unordered quartet list");
    return all;
}

void controls(const fs::path& dir, const Plan& plan, const Commutator& a,
              const std::set<int>& rows, const std::vector<Octet>& cases) {
    // Bilinearity makes the 49 products of basis elements a complete check
    // of the outer CRT multiplication against u^7 = 1-u^2.
    std::array<F, 13> powers{};
    powers[0] = F::one();
    for (int k = 1; k <= 12; ++k) {
        const auto& x = powers[k-1].coeff;
        auto& y = powers[k].coeff;
        for (int j = 1; j < 7; ++j) y[j] = x[j-1];
        y[0] = x[6];
        y[2] = y[2]-x[6];
    }
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < 7; ++j)
            if (!(powers[i]*powers[j] == powers[i+j])) throw std::runtime_error("outer basis product");

    std::ifstream arithmetic(dir/"arithmetic.bin", std::ios::binary);
    for (int i = 0; i < 64; ++i) {
        F x = read_sweep_field<F>(arithmetic), y = read_sweep_field<F>(arithmetic);
        for (const auto& value : {x+y, x-y, x*y, x.inverse()})
            if (!(value == read_sweep_field<F>(arithmetic))) throw std::runtime_error("FLINT tower arithmetic");
    }
    require_end(arithmetic);

    std::ifstream reference(dir/"reference.bin", std::ios::binary);
    SuffixCache<F> cache;
    solve(cases[1], plan, a, rows, nullptr, &cache);
    const Outcome first = solve(cases.front(), plan, a, rows, &reference, &cache);
    require_end(reference);
    if (first.width != 140 || first.minor_rank != 140 || first.dimension != 0)
        throw std::runtime_error("reference minor");
    const Outcome fallback = solve(cases.front(), plan, a, {0}, nullptr, &cache);
    if (fallback.width != 140 || fallback.minor_rank != 1 || fallback.dimension != 0)
        throw std::runtime_error("one-row fallback");
}

int main(int argc, char** argv) {
    try {
        if (argc != 4 && argc != 6)
            throw std::runtime_error("usage: quartets DIRECTORY ROWS --check | START COUNT JOBS");
        const fs::path dir(argv[1]);
        const Plan plan;
        std::set<int> rows;
        std::ifstream row_file(argv[2]);
        int index;
        while (row_file >> index)
            if (!rows.insert(index).second) throw std::runtime_error("duplicate selected row");
        if (!row_file.eof() || rows.size() != 140 || *rows.begin() < 0 ||
            *rows.rbegin() >= int(plan.subsets[127].rows.size())) throw std::runtime_error("invalid saved rows");
        const auto cases = read_cases(dir/"cases.txt");
        const Commutator a(dir/"comm.bin");
        if (argc == 4) {
            if (std::string(argv[3]) != "--check") throw std::runtime_error("unknown control option");
            controls(dir, plan, a, rows, cases);
            std::cout << "Tower arithmetic, the cached 140 by 140 matrix and the full-row fallback agree\n";
            return 0;
        }
        const int start = std::stoi(argv[3]), count = std::stoi(argv[4]), jobs = std::stoi(argv[5]);
        if (start < 0 || count <= 0 || count > total || start > total-count || jobs < 1 || jobs > total)
            throw std::runtime_error("invalid batch range or job count");
        const int workers = std::min(jobs, count);
        std::vector<SuffixCache<F>> caches(workers);
        std::cout << "t0 t1 t2 t3 z0 z1 z2 z3 top_columns saved_rank quotient_dimension\n";
        for (int offset = 0; offset < count; offset += 2*workers) {
            const int size = std::min(2*workers, count-offset);
            std::vector<Outcome> results(size);
            #pragma omp parallel for num_threads(workers) schedule(static)
            for (int i = 0; i < size; ++i)
                results[i] = solve(cases[start+offset+i], plan, a, rows, nullptr, &caches[omp_get_thread_num()]);
            for (int i = 0; i < size; ++i) {
                const Octet& x = cases[start+offset+i];
                const Outcome& v = results[i];
                std::cout << 0;
                for (int j = 0; j < 3; ++j) std::cout << ' ' << 2*x[j];
                for (int j = 3; j < 7; ++j) std::cout << ' ' << x[j]-7;
                std::cout << ' ' << v.width << ' ' << v.minor_rank << ' ' << v.dimension << '\n';
            }
            std::cout.flush();
            if (!std::cout) throw std::runtime_error("failed writing quartet results");
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
