"""Construct the defect filters and check the next product-one subset."""
import argparse
from itertools import combinations
from math import prod

import numpy as np
from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly

from check_cubic_five_root_family import signed_rows
from check_cubic_five_root_gaps import chain_matrices
from check_cubic_four_root_paths import POWER, shift_walk
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import F31, PowerBasis, check


def layer_filters(field, roots, one, last_degree=8):
    variable = nmod_poly([0, 1], 3)
    filters = []
    for degree in range(1, last_degree+1):
        ratios = {prod(subset, start=one) for subset in combinations(roots, degree)}
        if degree == 9:
            # The separate full-path certificate clears the ratio-one coordinates.
            ratios.remove(one)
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


def verify_frontier(model, roots):
    pure = roots[:14]
    product_one = [p for k in range(1, 17) for p in combinations(range(16), k)
                   if prod((roots[i] for i in p), start=model.one) == model.one]
    check(product_one == [tuple(range(i, 14, 2))+(14, 15) for i in (0, 1)] + [tuple(range(14))],
          "all nonempty product-one subsets of the sixteen roots")

    # The degree-31 field meets the degree-14 field in F_3. Every nonempty
    # proper subset of these conjugates has exponent strictly between 0 and N/2.
    extension = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F31))
    u = extension.gen()
    order = 3**31-1
    check(u**order == 1 and all(u**(order//int(q)) != 1 for q, _ in fmpz(order).factor()),
          "degree-31 generator has full multiplicative order")
    check(sum(3**i for i in range(31)) == order//2 and u**(order//2) == -extension.one(),
          "only all 31 conjugates together have product -1")

    # Repeated weights occur in tensor powers of the abelianized group.
    # Three copies of t^(3^i) carry to the next conjugate, cyclically.
    order14 = (3**14-1)//4
    t = pure[0]
    check(t**order14 == model.one and
          all(t**(order14//int(p)) != model.one for p, _ in fmpz(order14).factor()),
          "exact order of the degree-fourteen root")
    weights = [sum((k//3**i) % 3 for i in range(14))
               for k in range(order14, 3**14, order14)]
    check(weights == [14, 14, 14, 28], "minimum positive weight of a product-one multiset")
    print("degree-fourteen root order and ternary weights of its multiples:", order14, weights)

    # The middle slope depends only on the product of the subset and is
    # Frobenius equivariant. Each ratio needs one 2-by-2 calculation per orbit.
    singular = set()
    seen = set()
    for length in range(1, 15):
        for subset in combinations(pure, length):
            ratio = prod(subset, start=model.one)
            if ratio not in seen:
                x = model.diag([ratio, model.one])
                y = model.diag([ratio**6, model.one])
                y[0, 1] = model.one
                free = model.words(x, y)[0][0, 1] == model.zero
                conjugate = ratio
                while conjugate not in seen:
                    seen.add(conjugate)
                    if free:
                        singular.add(conjugate)
                    conjugate = conjugate**3
            check((ratio in singular) == (length == 1), "fourteen-root middle slopes")
    print("fourteen-root middle relation has free entries only on the fourteen edges")

    path = tuple(range(14))
    _, _, a, _, r, e, _ = chain_matrices(model, pure, path)
    x = model.diag([prod(pure[i:], start=model.one) for i in range(15)])
    cube = a @ a @ a
    identity = model.diag([model.one]*15)
    rp, ep = POWER(r, 3**14-1), POWER(e, 3**14-1)
    check(all(matrix[i, j] == identity[i, j] for matrix in (rp, ep)
              for i in range(15) for j in range(i, 15) if (i, j) != (0, 14)), "fourteen-root proper intervals")
    values = [sum(int(c)*3**i for i, c in enumerate(v.to_list())) for v in
              (rp[0, 14], ep[0, 14], (rp-ep)[0, 14], (cube @ x-x @ cube)[0, 3])]
    check(values == [1007766, 2973952, 4470401, 3606475], "raw fourteen-root path and its noncentral cube")
    print("first fourteen-root path, raw powers / difference / cube relation:", values)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through-thirteen", action="store_true",
                        help="include the layers beyond the separately certified resonant ninth layer")
    args = parser.parse_args()
    field, model, roots, *_ = prior()
    filters = layer_filters(field, roots, model.one, 13 if args.through_thirteen else 8)
    print("degrees of the defect multipliers:", [h.degree() for h in filters], flush=True)
    for chosen in (roots[:4]+roots[-2:], roots[:6]+roots[-2:]):
        replay(model, chosen, filters)
        print("literal defect word passes on a", len(chosen), "edge chain", flush=True)
    resonances = [p for p in combinations(range(16), 9) if prod((roots[i] for i in p), start=model.one) == model.one]
    check(resonances == [tuple(range(k, 14, 2))+(14, 15) for k in (0, 1)], "the first two product-one subsets")
    print("first product-one subsets:", resonances)
    if args.through_thirteen:
        replay(model, roots[:13], filters)
        verify_frontier(model, roots)
        print("literal word passes on the first thirteen-root chain")


if __name__ == "__main__":
    main()
