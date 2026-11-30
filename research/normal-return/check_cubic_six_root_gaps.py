"""Test the common four- and five-root word on the first six degree-14 roots."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, permutations
from math import prod

import numpy as np
from flint import nmod_poly

from check_cubic_five_root_family import digits, literal_prefix, record_chain, signed_rows
from check_cubic_five_root_gaps import chain_action, ideal_pivots
from check_cubic_four_root_paths import echelon, ordered_word, remainder
from check_cubic_mixed_quartets import polynomial, prior
from check_cubic_mixed_quintets import mixed_inputs
from check_cubic_mixed_triples import HERE, PowerBasis, check
from check_cubic_quartet_family import mixed_orbits


@cache
def full_coefficients():
    system, _, _ = mixed_inputs()
    field, model, roots, previous, _, prefix, _ = system
    lines = (HERE / "cubic_shift_169_mixed_quintets.txt").read_text().splitlines()
    check(len(lines) == 4 and all(len(s) == 2366 and set(s) <= set("01-") for s in lines),
          "four mixed quintet multipliers")
    combined = [nmod_poly(row, 3) + previous*polynomial(line) for row, line in zip(prefix, lines)]
    modulus = previous
    for p, _ in mixed_orbits(roots, model.one, size=5):
        beta = prod((roots[i] for i in p), start=model.one)**6
        modulus *= PowerBasis(field, beta).mod
    chosen = roots[:6]
    earlier = {prod(group, start=model.one)**6 for size in (4, 5) for group in combinations(roots, size)}
    sextets = [{prod((roots[i] for i in p), start=model.one)**6 for p in combinations(range(16), 6)
                if sum(i >= 14 for i in p) == count} for count in range(3)]
    pure_quartets = {prod(group, start=model.one)**6 for group in combinations(roots[:14], 4)}
    check(len(earlier) == 6188 and len(set.union(*sextets)) == 8008 and sextets[2] == pure_quartets
          and earlier.isdisjoint(sextets[0] | sextets[1]), "exact collisions with four- and five-root spectra")
    top = PowerBasis(field, prod(chosen, start=model.one)**6)
    check(modulus.degree() == 6188 and top.mod.degree() == 14 and top.evaluate(modulus) != model.zero,
          "the six-root top is independent of every previous factor")
    for size in (4, 5):
        for subset in combinations(chosen, size):
            beta = prod(subset, start=model.one)**6
            check(PowerBasis(field, beta).evaluate(modulus) == model.zero, "proper-interval eigenvalue")
    return combined, top, modulus


@cache
def gap_coefficients(beta):
    field, _, _, _, _, _, _, combined = prior()
    basis = PowerBasis(field, beta)
    return [basis.evaluate(poly) for poly in combined]


def commutator_prefix(y, n, identity, coefficients):
    size = len(y)
    ratios = {(i, k): y[i, i]/y[k, k] for i in range(size) for k in range(i+2, size)}

    # [1+N,1+N_j]-1 = (NN_j-N_jN)(1-N-N_j) through degree six.
    # Distinct commutator increments have zero product on a six-edge chain.
    prefix = identity.copy()
    shifted = [n]
    for gap in range(1, 5):
        step = n.copy()
        for pair, beta in ratios.items():
            step[pair] *= beta**gap
        shifted.append(step)
    simple = []
    for gap, step in enumerate(shifted[1:], 1):
        comm = (n @ step - step @ n) @ (identity - n - step)
        simple.append(comm)
        for (i, k), beta in ratios.items():
            if k-i >= 4:
                prefix[i, k] += comm[i, k]*coefficients(beta)[gap-1]

    return prefix, shifted, simple


def read_chain(path):
    _, model, roots, counts, _, _, _, combined = prior()
    vertices, y, a, z, r, e, d, basis, inv, n = chain_action(model, roots[:6], path)
    size = len(vertices)
    identity = model.diag([model.one]*size)
    prefix, shifted, simple = commutator_prefix(y, n, identity, gap_coefficients)
    base = ordered_word(model, y, d, z, counts)
    w = basis @ prefix @ inv @ base
    if path == tuple(range(6)):
        rows = signed_rows(combined)
        check(np.array_equal(w, literal_prefix(model, y, d, rows) @ base), "literal six-root prefix")
    left = w @ r
    endpoint = left[-1, -1] - e[0, 0]*w[-1, -1]
    # For any gap j, its top entry is a sum of weights times beta_S^j.
    # S is a subset of 2, 3 or 4 edges. The cubic term has the sole split 2+2+2.
    weights = defaultdict(lambda: model.zero)
    for split in (2, 3, 4):
        value = n[0, split]*n[split, 6]
        weights[vertices[6] ^ vertices[split]] += value
        weights[vertices[split]] -= value
    front, middle, back = (vertices[k] ^ vertices[k+2] for k in (0, 2, 4))
    triple = n[0, 2]*n[2, 4]*n[4, 6]
    for mask, sign in ((middle, -1), (front, 1), (middle|back, -1), (front|back, 1)):
        weights[mask] += sign*triple

    nested = [(outer @ comm - comm @ outer)[0, 6] for comm in simple for outer in shifted[:4]]
    tables = [a @ a @ a - identity, left - e @ w]
    entries = [[list(map(int, matrix[i, k].to_list())) for i in range(size) for k in range(i, size)]
               for matrix in tables]
    return (vertices, entries, {mask: list(map(int, (endpoint*v).to_list())) for mask, v in weights.items()},
            [list(map(int, (endpoint*v).to_list())) for v in nested],
            [list(map(int, (endpoint*c[0, 6]).to_list())) for c in simple])


def check_resonant_chain(path):
    _, model, roots, *_ = prior()
    chosen = roots[:4] + roots[-2:]
    _, y, *_ = chain_action(model, chosen, path)
    for i in range(3):
        for k in range(i+4, 7):
            subset = (chosen[p] for p in path[i:k])
            check(y[i, i]/y[k, k] == prod(subset, start=model.one)**6, "resonant chain eigenvalues")
    check(y[0, 0]/y[6, 6] == prod(chosen[:4], start=model.one)**6, "pure quartet at the top")
    return len(set(y.diagonal())) < 7


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    field, model, roots, counts, m4, m5, _, pure = prior()
    roots = roots[:6]
    zero = model.zero
    masks = [s for s in range(64) if s.bit_count() in (2, 3, 4)]
    betas = {s: prod((a for i, a in enumerate(roots) if s & (1 << i)), start=model.one)**6 for s in masks}
    check(len(set(betas.values())) == len(masks) == 50, "50 independent exponential sequences in the gap")
    paths = list(permutations(range(6)))
    cube, word = defaultdict(dict), defaultdict(dict)
    weights, nested, simple = [], [], []
    with ProcessPoolExecutor(args.jobs) as pool:
        for path, (vertices, entries, coeffs, triple, gaps) in zip(paths, pool.map(read_chain, paths, chunksize=3)):
            for table, values in zip((cube, word), entries):
                matrix = np.empty((7, 7), dtype=object)
                matrix[np.triu_indices(7)] = [field(v) for v in values]
                record_chain(table, vertices, path, matrix)
            coeffs = {s: field(v) for s, v in coeffs.items()}
            check(all(sum((v*betas[s]**j for s, v in coeffs.items()), zero) == field(row)
                      for j, row in enumerate(gaps, 1)), "spectral weights agree with matrix commutators")
            weights.append([coeffs.get(s, zero) for s in masks])
            nested.append([field(v) for v in triple])
            simple.append([field(v) for v in gaps] +
                          [sum((v*betas[s]**j for s, v in coeffs.items()), zero) for j in range(5, 10)])
        repeated = sum(pool.map(check_resonant_chain, paths, chunksize=6))
        check(repeated == 240, "the first doubly mixed sextet diagonalizes, including all repeated cases")

    top_interval = (0, 63)
    check(len(cube) == 729 and len(word[top_interval]) == 720, "complete six-root path algebra")
    for interval, terms in cube.items():
        if interval != top_interval:
            subpaths = sorted(terms)
            pivots = ideal_pivots(cube, interval, subpaths, zero)
            residual = remainder([word[interval][p] for p in subpaths], pivots, zero)
            check(all(v == zero for v in residual), f"proper interval {interval}")
    pivots = ideal_pivots(cube, top_interval, paths, zero)
    residual = remainder([word[top_interval][p] for p in paths], pivots, zero)
    def reduced_columns(table):
        return [remainder(row, pivots, zero) for row in zip(*table)]

    gaps = reduced_columns(simple)
    combined, top, modulus = full_coefficients()
    changes = [p-q for p, q in zip(combined, pure)]
    check(all(change % (m4*m5) == 0 for change in changes), "pure quartet and quintet residues agree")
    # On these six pure roots the mixed lifts change only E_06 in the prefix.
    delta = [top.evaluate(change) for change in changes]
    residual = [v + sum((a*row[i] for a, row in zip(delta, gaps[:4])), zero) for i, v in enumerate(residual)]
    _, y, _, z, r, e, d, _, _, _ = chain_action(model, roots, paths[0])
    base = ordered_word(model, y, d, z, counts)
    w = literal_prefix(model, y, d, signed_rows(combined)) @ base
    direct = word[top_interval][paths[0]] + sum((a*v for a, v in zip(delta, simple[0][:4])), zero)
    check((w @ r - e @ w)[0, 6] == direct, "full literal mixed prefix on the first six-root chain")
    spectrum = reduced_columns(weights)
    triples = reduced_columns(nested)
    def profile(rows):
        basis = echelon(rows, zero)
        rest = remainder(residual, basis, zero)
        return len(basis), len(basis) + any(v != zero for v in rest)

    ranks = [profile(gaps[:j]) for j in range(1, 10)]
    check(len(pivots) == 461 and ranks == [(j, j+1) for j in range(1, 9)] + [(9, 9)],
          "gap nine first spans the six-root residual")
    witness = next((p, sum(int(c)*3**i for i, c in enumerate(v.to_list())))
                   for p, v in zip(paths, residual) if v != zero)
    check(witness == ((0, 5, 3, 2, 1, 4), 1006372), "first nonzero coordinate of the common five-root word")
    print("proper intervals pass: 728; top ideal rank:", len(pivots), "first residual coordinate:", witness)
    print("successive gaps:", ranks, flush=True)
    all_gaps, with_nested = profile(spectrum), profile(gaps[:4]+triples)
    check(all_gaps == with_nested == (9, 9), "all integer gaps and the nested corrections on this sextet")
    print("all integer gaps; four gaps and nested:", all_gaps, with_nested, flush=True)

    scale = top.evaluate(modulus)
    tracked = [[scale*x for x in row] + [field(i == j) for j in range(9)] for i, row in enumerate(gaps)]
    rest = remainder([-x for x in residual] + [zero]*9, echelon(tracked, zero), zero)
    values = [-v for v in rest[-9:]]
    check(all(x + sum((scale*v*row[i] for v, row in zip(values, gaps)), zero) == zero
              for i, x in enumerate(residual)), "corrected top in all 720 coordinates")
    polys = [modulus*top.lift(v) for v in values]
    repair = signed_rows(polys)
    maximum = max(k+j for j, row in enumerate(repair, 1) for k, c in enumerate(row) if c)
    check(maximum == 6210, "the six-root repair uses only shifts inside the radius")
    fixed = literal_prefix(model, y, d, repair) @ w
    predicted = w @ r - e @ w
    predicted[0, 6] += sum((scale*v*c for v, c in zip(values, simple[0])), zero)
    check(np.array_equal(fixed @ r - e @ fixed, predicted), "full matrix of the signed nine-gap repair")
    print("nine local multipliers:", [digits(top.lift(v), 14) for v in values], "maximum shift:", maximum)


if __name__ == "__main__":
    main()
