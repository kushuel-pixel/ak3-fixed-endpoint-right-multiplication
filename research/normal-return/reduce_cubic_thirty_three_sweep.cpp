// Verify the saved 140 rows over F_(3^62) on blocks of thirty-three-root octets.
#include "cubic_field_62.hpp"
#include "cubic_octet_sweep.hpp"
#include <iostream>
#include <sstream>
#include <string>

using F = Field62;
using Commutator = CommutatorTable<F, 33>;

template<> F read_sweep_field<F>(std::istream& in) {
    F result;
    if (!in.read(reinterpret_cast<char*>(result.limbs.data()), 64))
        throw std::runtime_error("incomplete field element");
    const auto* bytes = reinterpret_cast<const unsigned char*>(result.limbs.data());
    if (bytes[62] || bytes[63] || *std::max_element(bytes, bytes+62) > 2)
        throw std::runtime_error("invalid ternary coefficient");
    return result;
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
        F x = read_sweep_field<F>(arithmetic), y = read_sweep_field<F>(arithmetic);
        for (const auto& v : {x+y, x-y, x*y, x.inverse()})
            if (!(v == read_sweep_field<F>(arithmetic))) throw std::runtime_error("FLINT arithmetic control");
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
