"""Construct a common conjugating word through eight edges of the 16-root path models."""
from itertools import combinations
from math import prod

import numpy as np
from flint import nmod_poly

from check_cubic_five_root_family import signed_rows
from check_cubic_five_root_gaps import chain_matrices
from check_cubic_four_root_paths import POWER, shift_walk
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import PowerBasis, check


def layer_filters(field, roots, one):
    variable = nmod_poly([0, 1], 3)
    filters = []
    for degree in range(1, 9):
        ratios = {prod(subset, start=one) for subset in combinations(roots, degree)}
        check(one not in ratios, f"nontrivial endpoint ratio in degree {degree}")
        seen = set()
        modulus = nmod_poly([1], 3)
        for ratio in ratios:
            if ratio not in seen:
                modulus *= PowerBasis(field, ratio).mod
                conjugate = ratio
                while conjugate not in seen:
                    seen.add(conjugate)
                    conjugate = conjugate**3
        check(seen == ratios and modulus.degree() == len(ratios), "complete Frobenius factors")
        unit = int(modulus(1))
        check(unit != 0, "the defect filter is invertible at 1")
        numerator = 1 - modulus*pow(unit, -1, 3)
        multiplier, rest = divmod(numerator, variable-1)
        check(rest == 0 and ((variable-1)*multiplier-1) % modulus == 0, "inverse of s-1 on this layer")
        filters.append(multiplier)
    return filters


def replay(model, chosen, filters):
    path = tuple(range(len(chosen)))
    _, _, _, _, r, e, _ = chain_matrices(model, chosen, path)
    ei = model.inverse(e)
    size = len(path)+1
    identity = model.diag([model.one]*size)
    w = identity
    for degree, row in enumerate(signed_rows(filters[:len(path)]), 1):
        defect = w @ r @ model.inverse(w) @ ei
        prefix = shift_walk(model, e, defect, row) @ POWER(ei, len(row))
        w = prefix @ w
        delta = w @ r - e @ w
        check(all(delta[i, j] == model.zero for i in range(size) for j in range(i, min(size, i+degree+1))),
              f"literal group word clears every entry through degree {degree}")
    check(np.array_equal(w @ r, e @ w), "literal transporter on the full chain")


def main():
    field, model, roots, *_ = prior()
    filters = layer_filters(field, roots, model.one)
    print("degrees of the eight defect multipliers:", [h.degree() for h in filters], flush=True)
    for chosen in (roots[:4]+roots[-2:], roots[:6]+roots[-2:]):
        replay(model, chosen, filters)
        print("literal defect word passes on a", len(chosen), "edge chain", flush=True)
    resonances = [p for p in combinations(range(16), 9) if prod((roots[i] for i in p), start=model.one) == model.one]
    check(resonances == [tuple(range(k, 14, 2))+(14, 15) for k in (0, 1)], "the first two product-one subsets")
    print("first product-one subsets:", resonances)


if __name__ == "__main__":
    main()
