"""Repair two six-root orbits whose top eigenvalues coincide with pure quartet eigenvalues."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import permutations
from math import prod

import numpy as np
from flint import nmod_poly

from check_cubic_five_root_family import digits, literal_prefix, record_chain, signed_rows
from check_cubic_five_root_gaps import chain_action, ideal_pivots
from check_cubic_four_root_paths import POWER, echelon, ordered_word, remainder, shift_walk
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import HERE, PowerBasis, check
from check_cubic_six_root_gaps import commutator_prefix, full_coefficients


QUARTETS = ((0, 1, 2, 3), (0, 1, 2, 4))
NESTED = [(k, j) for j in range(1, 4) for k in range(4)][:9]


@cache
def coefficients(beta):
    field = prior()[0]
    basis = PowerBasis(field, beta)
    return [basis.evaluate(poly) for poly in full_coefficients()[0]]


def read_chain(task):
    quartet, path = task
    _, model, roots, counts, *_ = prior()
    chosen = [roots[i] for i in (*quartet, 14, 15)]
    vertices, y, a, z, r, e, d, basis, inv, n = chain_action(model, chosen, path)
    identity = model.diag([model.one]*7)
    prefix, shifted, comms = commutator_prefix(y, n, identity, coefficients)
    base = ordered_word(model, y, d, z, counts)
    w = basis @ prefix @ inv @ base
    if path in (tuple(range(6)), (0, 4, 1, 5, 2, 3)):
        direct = literal_prefix(model, y, d, signed_rows(full_coefficients()[0])) @ base
        check(np.array_equal(direct, w), "literal common word, repeated and distinct eigenvalues")

    left = w @ r
    endpoint = left[6, 6] - e[0, 0]*w[6, 6]
    triple = n[0, 2]*n[2, 4]*n[4, 6]
    front, middle, back = [y[i, i]/y[i+2, i+2] for i in (0, 2, 4)]
    for j, comm in enumerate(comms, 1):
        for k, outer in enumerate(shifted[:4]):
            value = triple*(front**k*(back**j-middle**j) - back**k*(middle**j-front**j))
            check(value == (outer @ comm - comm @ outer)[0, 6], "degree-six nested commutator")
    matrices = [a @ a @ a - identity, left - e @ w]
    entries = [[list(map(int, matrix[i, k].to_list())) for i in range(7) for k in range(i, 7)] for matrix in matrices]
    return vertices, entries, list(map(int, (endpoint*triple).to_list()))


def analyze(quartet, readings):
    field, model, roots, *_ = prior()
    chosen = [roots[i] for i in (*quartet, 14, 15)]
    zero = model.zero

    def beta(mask):
        return prod((a for i, a in enumerate(chosen) if mask & (1 << i)), start=model.one)**6

    paths = list(permutations(range(6)))
    pairs = {s: beta(s) for s in range(64) if s.bit_count() == 2}
    check(len(set(pairs.values())) == 15, "different two-edge eigenvalues")
    cube, word = defaultdict(dict), defaultdict(dict)
    top = PowerBasis(field, beta(63))
    _, previous_six, modulus = full_coefficients()
    for s in range(64):
        if s.bit_count() >= 4:
            check(PowerBasis(field, beta(s)).evaluate(modulus) == zero, "the earlier nine-gap prefix is invisible")
    nested, spectrum = [], []
    partitions = sorted({tuple(sorted((a, b, 63^a^b))) for a in pairs for b in pairs if not a & b})
    for path, (vertices, entries, scalar) in zip(paths, readings):
        for table, values in zip((cube, word), entries):
            matrix = np.empty((7, 7), dtype=object)
            matrix[np.triu_indices(7)] = [field(v) for v in values]
            record_chain(table, vertices, path, matrix)
        front, middle, back = (vertices[k+2]^vertices[k] for k in (0, 2, 4))
        a, b, c = (pairs[s] for s in (front, middle, back))
        value = field(scalar)
        nested.append([value*(a**k*(c**j-b**j) - c**k*(b**j-a**j)) for k, j in NESTED])
        partition = tuple(sorted((front, middle, back)))
        # For each partition into three pairs, the three middle-pair weights
        # sum to zero. Two differences therefore bound all integer k,j.
        spectrum.append([value*(int(middle == m)-int(middle == p[2])) if p == partition else zero
                         for p in partitions for m in p[:2]])
    top_interval = (0, 63)
    check(len(cube) == 729 and len(word[top_interval]) == 720, "all resonant intervals and paths")
    for interval, terms in cube.items():
        if interval != top_interval:
            subpaths = sorted(terms)
            pivots = ideal_pivots(cube, interval, subpaths, zero)
            rest = remainder([word[interval][p] for p in subpaths], pivots, zero)
            check(all(x == zero for x in rest), f"proper interval {interval}")
    pivots = ideal_pivots(cube, top_interval, paths, zero)
    residual = remainder([word[top_interval][p] for p in paths], pivots, zero)
    witness = next(((p, sum(int(c)*3**i for i, c in enumerate(v.to_list()))) for p, v in zip(paths, residual)
                    if v != zero), None)

    def reduced(table):
        return [remainder(row, pivots, zero) for row in zip(*table)]

    def profile(rows):
        directions = echelon(rows, zero)
        rest = remainder(residual, directions, zero)
        return len(directions), len(directions) + any(v != zero for v in rest)

    rows = reduced(nested)
    complete = reduced(spectrum)
    ranks = [profile(rows[:k]) for k in range(1, 10)]
    expected = (793147, 1992696)[QUARTETS.index(quartet)]
    check(len(pivots) == 461 and witness == ((0, 5, 3, 2, 1, 4), expected), "top obstruction")
    check(ranks == [(k, k+1) for k in range(1, 9)] + [(9, 9)] and profile(complete) == (9, 9),
          "first nine nested commutators span the difference and attain the full rank bound")

    # The old pure sextet is fixed by multiplying every nested row by its minimal polynomial.
    scale = top.evaluate(previous_six.mod)
    check(top.mod.degree() == 14 and scale != zero, "independent pure and resonant top eigenvalues")
    tracked = [[scale*v for v in row]+[field(i == j) for j in range(9)] for i, row in enumerate(rows[:9])]
    rest = remainder([-v for v in residual]+[zero]*9, echelon(tracked, zero), zero)
    values = [-v for v in rest[-9:]]
    check(all(v + sum((scale*h*row[i] for h, row in zip(values, rows)), zero) == zero
              for i, v in enumerate(residual)), "all 720 repaired coordinates")
    print(quartet, "728 proper intervals pass; top ideal rank", len(pivots), "witness", witness,
          "successive nested ranks", ranks, flush=True)
    return top, values


def literal_repair(quartet, rows, values):
    _, model, roots, counts, *_ = prior()
    chosen = [roots[i] for i in (*quartet, 14, 15)]
    path = tuple(range(6))
    _, y, _, z, r, e, d, _, _, _ = chain_action(model, chosen, path)
    yi = model.inverse(y)
    shifts = [POWER(y, k) @ d @ POWER(yi, k) for k in range(4)]

    def comm(g, h):
        return g @ h @ model.inverse(g) @ model.inverse(h)

    w = literal_prefix(model, y, d, signed_rows(full_coefficients()[0])) @ ordered_word(model, y, d, z, counts)
    identity = model.diag([model.one]*7)
    fixed = identity
    top = model.zero
    for (k, j), row, value in zip(NESTED, rows, values):
        generator = comm(shifts[k], comm(d, shifts[j]))
        fixed = fixed @ shift_walk(model, y, generator, row) @ POWER(yi, len(row))
        top += value*generator[0, 6]
    predicted = identity.copy()
    predicted[0, 6] = top
    check(np.array_equal(fixed, predicted), "literal integer nested prefix on the repeated-eigenvalue path")
    actual = (fixed @ w) @ r - e @ (fixed @ w)
    expected = w @ r - e @ w
    expected[0, 6] += top*((w @ r)[6, 6] - e[0, 0]*w[6, 6])
    check(np.array_equal(actual, expected), "literal repaired word")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--write", action="store_true", help="save the nine common coefficient rows")
    args = parser.parse_args()
    _, model, *_ = prior()
    paths = list(permutations(range(6)))
    results = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for quartet in QUARTETS:
            readings = pool.map(read_chain, ((quartet, p) for p in paths), chunksize=3)
            results.append(analyze(quartet, readings))
    polynomials = [nmod_poly([], 3) for _ in range(9)]
    modulus = nmod_poly([1], 3)
    for basis, values in results:
        scale = basis.evaluate(modulus)
        check(scale != model.zero, "distinct resonant orbits")
        for j, value in enumerate(values):
            polynomials[j] += modulus*basis.lift((value - basis.evaluate(polynomials[j]))/scale)
        modulus *= basis.mod
    _, old_six, _ = full_coefficients()
    rows = signed_rows(old_six.mod*p for p in polynomials)
    maximum = max(i+max(k, j) for (k, j), row in zip(NESTED, rows) for i, c in enumerate(row) if c)
    check(modulus.degree() == 28 and maximum == 44, "nested shifts inside the original radius")
    for quartet, (basis, values) in zip(QUARTETS, results):
        check([basis.evaluate(p) for p in polynomials] == values, "one word for both orbits")
        literal_repair(quartet, rows, [basis.evaluate(old_six.mod)*v for v in values])
    lines = [digits(p, 28) for p in polynomials]
    path = HERE / "cubic_shift_two_resonant_sextets.txt"
    if args.write:
        path.write_text("\n".join(lines)+"\n")
    else:
        check(path.read_text().splitlines() == lines, "stored nine-row certificate")
    print("two resonant orbits repaired; largest added shift", maximum)


if __name__ == "__main__":
    main()
