"""Test quartet-preserving commutator corrections on the first five degree-14 roots."""
from collections import defaultdict
from itertools import combinations, permutations
from math import prod

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly

from check_cubic_four_root_paths import (POWER, check_quartet_eigenvalues, echelon, ordered_word,
                                         remainder, shift_walk)
from check_cubic_four_root_signs import complete_middle, eigenbasis
from check_cubic_mixed_triples import F14, Paths, PowerBasis, check, read_counts
from check_cubic_quartet_family import read_family_coefficients


MULTIPLIERS = ("011-1-11-11000", "11-0-001--00--", "--11-11--1-011", "-0011010101101")


def ideal_pivots(cube, interval, paths, zero):
    """Multiply each homogeneous interval of the cube by all composable outer paths."""
    s, t = interval
    edges = paths[0]
    if len(edges) < 3:
        check(all(c == zero for c in cube[interval].values()), "cube starts in degree three")
        return []
    rows = []
    for outside in range(len(edges) - 2):
        for fixed in permutations(edges, outside):
            for left in range(outside + 1):
                prefix, suffix = fixed[:left], fixed[left:]
                stop = len(edges) - len(suffix)
                a = s | sum(1 << i for i in prefix)
                b = t ^ sum(1 << i for i in suffix)
                rows.append([cube[a, b][p[left:stop]] if p[:left] == prefix and p[stop:] == suffix
                             else zero for p in paths])
    return echelon(rows, zero)


def chain_matrices(model, roots, path):
    """Solve the middle relation on a maximal chain, including repeated y-eigenvalues."""
    vertices = [0]
    for i in path:
        vertices.append(vertices[-1] | (1 << i))
    x = model.diag([prod((a for i, a in enumerate(roots) if not s & (1 << i)), start=model.one)
                    for s in vertices])
    size = len(vertices)
    identity = model.diag([model.one] * size)
    u = identity.copy()
    for i in range(size-1):
        u[i, i+1] = model.one
    bands = [[(i, i+k) for i in range(size-k)] for k in range(2, size)]
    y = complete_middle(model, x, POWER(x, 6), u, bands)
    middle, a, z, r, e, d = model.words(x, y)
    check(np.array_equal(middle, identity), "full middle relation")
    check(all(d[i, j] == identity[i, j] for i in range(size) for j in range(size) if j-i < 2),
          "D-I starts in degree two")
    return vertices, y, a, z, r, e, d


def chain_action(model, roots, path):
    vertices, y, a, z, r, e, d = chain_matrices(model, roots, path)
    size = len(vertices)
    identity = model.diag([model.one] * size)
    basis = eigenbasis(y, model)
    inv = model.inverse(basis)
    n = inv @ d @ basis - identity
    check(all(n[i, j] == model.zero for i in range(size) for j in range(size) if j-i < 2),
          "D-I starts in degree two")
    return vertices, y, a, z, r, e, d, basis, inv, n


def gap_directions(y, n, endpoint, max_gap, zero):
    """Top entries of the shifted commutators, scaled by the endpoint difference."""
    return [endpoint * sum((n[0, i]*n[i, 5]*((y[i, i]/y[5, 5])**j - (y[0, 0]/y[i, i])**j)
                            for i in (2, 3)), zero) for j in range(1, max_gap+1)]


def main():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14), var="t")
    model = Paths(field)
    zero, one, identity = model.zero, model.one, model.identity
    roots = [field.gen()**(3**i) for i in range(14)]
    eigenvalues = [{prod(p, start=one)**6 for p in combinations(roots, k)} for k in (4, 5)]
    check([len(v) for v in eigenvalues] == [1001, 2002] and eigenvalues[0].isdisjoint(eigenvalues[1]),
          "five-root eigenvalues are distinct and independent of all quartets")
    modulus = nmod_poly([1], 3)
    for p, _ in check_quartet_eigenvalues(field.gen(), one):
        gamma = prod((roots[i] for i in p), start=one)**6
        modulus *= PowerBasis(field, gamma).mod
    roots = roots[:5]
    top = PowerBasis(field, prod(roots, start=one)**6)
    scale = top.evaluate(modulus)
    check(modulus.degree() == 1001 and top.mod.degree() == 14 and scale != zero,
          "five-root eigenvalue lies outside the quartet orbits")
    counts = read_counts("cubic_shift_radius8646.txt")
    coefficients = read_family_coefficients()
    polynomials = [nmod_poly([-1 if c == "-" else int(c) for c in text], 3) for text in MULTIPLIERS]
    extra = [[(0, 1, -1)[int(c)] for c in modulus * poly] for poly in polynomials]
    cube, word = defaultdict(dict), defaultdict(dict)
    gaps, repaired = {}, {}
    for p in permutations(range(5)):
        vertices, y, a, z, r, e, d, _, _, n = chain_action(model, roots, p)
        yi, di = model.inverse(y), model.inverse(d)
        check(all(PowerBasis(field, y[i, i]/y[i+4, i+4]).evaluate(modulus) == zero for i in (0, 1)),
              "quartet modulus kills both degree-four eigenvalues")

        prefix, repair = identity, identity
        for j, row in enumerate(extra, 1):
            h = POWER(y, j) @ d @ POWER(yi, j)
            c = d @ h @ di @ model.inverse(h)
            if j <= 2:
                base = coefficients[j-1]
                prefix = prefix @ shift_walk(model, y, c, base) @ POWER(yi, len(base))
            repair = repair @ shift_walk(model, y, c, row) @ POWER(yi, len(row))
        w = prefix @ ordered_word(model, y, d, z, counts)
        left = w @ r
        check(all(repair[i, j] == identity[i, j] for i in range(6) for j in range(6) if (i, j) != (0, 5)),
              "literal four-gap prefix fixes all proper intervals")
        repaired[p] = (repair @ left - e @ repair @ w)[0, 5]
        for table, matrix in [(cube, a @ a @ a - identity), (word, left - e @ w)]:
            for i in range(6):
                for j in range(i, 6):
                    terms = table[vertices[i], vertices[j]]
                    check(terms.get(p[i:j], matrix[i, j]) == matrix[i, j], "agreement on common subpaths")
                    terms[p[i:j]] = matrix[i, j]

        # For N = D-I and N_j = Ad(y)^j N, the commutator increment is NN_j-N_jN.
        # Multiplying by the quartet modulus leaves only its top eigencoordinate.
        # The unitriangular eigenbasis fixes the top matrix unit.
        endpoint = scale * (left[5, 5] - e[0, 0]*w[5, 5])
        gaps[p] = gap_directions(y, n, endpoint, 20, zero)

    check(len(cube) == 243 and len(gaps) == 120, "all five-root intervals and maximal paths")
    for interval, terms in cube.items():
        paths = sorted(terms)
        pivots = ideal_pivots(cube, interval, paths, zero)
        residual = remainder([word[interval][p] for p in paths], pivots, zero)
        if interval != (0, 31):
            check(all(v == zero for v in residual), f"proper interval {interval}")
            continue
        directions = [remainder([gaps[p][i] for p in paths], pivots, zero) for i in range(20)]
        ranks = [(len(echelon(directions[:j], zero)), len(echelon(directions[:j] + [residual], zero)))
                 for j in range(1, 21)]
        check(len(pivots) == 60 and ranks == [(1, 2), (2, 3), (3, 4)] + [(4, 4)]*17,
              "gap four first spans the residual for quartet-modulus multiples")
        # Track the first four row operations to recover the coefficients of -residual.
        augmented = [row + [field(i == j) for j in range(4)] for i, row in enumerate(directions[:4])]
        rest = remainder([-v for v in residual] + [zero]*4, echelon(augmented, zero), zero)
        check(all(v == zero for v in rest[:-4]), "four-gap solution")
        check([top.lift(-v) for v in rest[-4:]] == polynomials, "four stored multipliers")
        values = [top.evaluate(poly) for poly in polynomials]
        check(all(v + sum((c*row[i] for c, row in zip(values, directions)), zero) == zero
                  for i, v in enumerate(residual)), "all 120 coordinates after the four-gap repair")
        check(all(v == zero for v in remainder([repaired[p] for p in paths], pivots, zero)),
              "direct replay of the repaired word on all 120 paths")
        print("five roots: 242 proper intervals pass; cube ideal has top rank 60 on 120 paths")
        print("gap ranks and augmented ranks for successive gaps 1 to 4:", ranks[:4])
        print("multipliers of the quartet modulus (constant terms first):",
              ["".join("01-"[int(poly[i])] for i in range(14)) for poly in polynomials])


if __name__ == "__main__":
    main()
