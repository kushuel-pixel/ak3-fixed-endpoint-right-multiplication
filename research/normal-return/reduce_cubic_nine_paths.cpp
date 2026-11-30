// Exact normal forms of the multilinear proper-cube ideal. Input tables are
// exported by check_cubic_nine_root_full.py --reduction-input DIRECTORY.
#include "cubic_path_reduction.hpp"

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) {
        std::cerr << "Usage: reduce_cubic_nine_paths DIRECTORY [LAST_LABEL_0_TO_8]\n";
        return 2;
    }
    const std::filesystem::path directory(argv[1]);
    const int last = argc == 3 ? std::stoi(argv[2]) : -1;
    if (argc == 3 && (last < 0 || last >= 9)) throw std::runtime_error("invalid last label");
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
            Interval interval(field, rules, degree, subset, last);
            // At the resonant top only the proper cubes generate relations.
            if (degree < 9) interval.complete(interval.select(cube, 9));
            else interval.complete();
            dimension += interval.save_new_rules(added);
            if (degree == 9) {
                auto difference = interval.select(read_table(directory / "difference.bin", count), 9);
                interval.reduce(difference);
                if (std::any_of(difference.begin(), difference.end(), [](Scalar x){ return x != zero; }))
                    throw std::runtime_error("nonzero remainder");
                std::cout << "zero remainder on " << difference.size() << " paths\n";
                if (dimension != (last < 0 ? 38276u : 0u)) throw std::runtime_error("unexpected top dimension");
            }
        }
        std::cout << "length " << degree << ", new rules " << added.size()
                  << ", sum of quotient dimensions " << dimension << std::endl;
        rules.merge(added);
    }
}
