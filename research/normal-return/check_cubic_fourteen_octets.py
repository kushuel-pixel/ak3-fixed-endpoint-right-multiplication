"""Export the length 3–5 proper cubes for the 217 eight-root Lie rank tests."""
import argparse
from itertools import combinations
from pathlib import Path

import numpy as np

from check_cubic_five_root_gaps import chain_matrices
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import check
from check_cubic_nine_root_full import LogField, coefficients, ordered_paths, path_codes, ternary


def shuffles(left, right):
    for slots in combinations(range(len(left)+len(right)), len(left)):
        first, second = iter(left), iter(right)
        yield tuple(next(first) if i in slots else next(second) for i in range(len(left)+len(right)))


def verify_lie_expansion(field, paths, cubes, keys, base):
    """Rebuild each generator from right-nested brackets ending in its largest letter."""
    for degree in range(3, 6):
        words = paths[degree]
        selected = np.flatnonzero(words[:, -1] == words.max(axis=1))
        rooted = words[selected]
        coefficients = cubes[degree][selected]
        rebuilt = np.full(len(words), field.n, dtype=np.int32)
        for mask in range(1 << (degree-1)):
            left = [i for i in range(degree-1) if (mask >> i) & 1]
            right = [i for i in reversed(range(degree-1)) if not (mask >> i) & 1]
            # Each commutator puts its letter on the left, or on the right with a minus sign.
            permutation = left+[degree-1]+right
            index = np.searchsorted(keys[degree], path_codes(rooted[:, permutation], base))
            term = field.negative(coefficients) if len(right) % 2 else coefficients
            rebuilt[index] = field.add(rebuilt[index], term)
        check(np.array_equal(rebuilt, cubes[degree]), "all proper cube coordinates are Lie coefficients")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    _, model, roots, *_ = prior()
    roots = roots[:14]
    field = LogField()
    paths = ordered_paths(len(roots), 5)
    cubes, _ = coefficients(field, paths, model, roots, include_powers=False)
    keys = [path_codes(p, len(roots)) for p in paths]
    verify_lie_expansion(field, paths, cubes, keys, len(roots))

    def cube(path):
        row = np.asarray([path], dtype=np.int8)
        index = np.searchsorted(keys[len(path)], path_codes(row, len(roots)))[0]
        return cubes[len(path)][index]

    # Compare ordinary FLINT triangles, then check the shuffle coproduct directly.
    for path in ((9, 1, 12), (13, 4, 9, 7), (2, 0, 11, 6, 13)):
        _, _, a, *_ = chain_matrices(model, roots, path)
        # chain_matrices uses spectator roots on all diagonal entries. A has weight zero.
        check(field.exp[cube(path)] == ternary((a @ a @ a)[0, -1]), "independent proper cube")
    # The first nonzero product of two proper cube coefficients has length six.
    # Evaluate those six-letter shuffles directly instead of exporting a sixth table.
    left, right = (0, 2, 4), (1, 3, 5)
    total = model.zero
    for path in shuffles(left, right):
        _, _, a, *_ = chain_matrices(model, roots, path)
        total += (a @ a @ a)[0, -1]
    product = field.multiply(cube(left), cube(right))
    check(product != field.n and ternary(total) == field.exp[product], "nonzero (3,3) shuffle product")
    args.directory.mkdir(parents=True, exist_ok=True)
    field.sums[:field.n].astype("<u4").tofile(args.directory / "zech.bin")
    for degree in range(3, 6):
        cubes[degree].astype("<u4").tofile(args.directory / f"cube{degree}.bin")
    print("FLINT controls and nonzero (3,3) shuffle product agree")


if __name__ == "__main__":
    main()
