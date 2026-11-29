"""Check all F9 pair weights and the ordered shift product on four-root paths."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import prod
import re

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_mat

from check_cubic_four_root_signs import complete_middle, eigenbasis
from check_cubic_mixed_triples import F14, HERE, Paths, check, read_counts


PAIRS = tuple(combinations(range(4), 2))
POWER = np.linalg.matrix_power


def shift_walk(model, y, d, counts):
    """Return the ordered product of d^n y for the entries n in counts."""
    blocks = {n: POWER(model.inverse(d) if n < 0 else d, abs(n)) @ y for n in set(counts)}

    @cache
    def chunk(ns):
        if len(ns) == 1:
            return blocks[ns[0]]
        k = len(ns) // 2
        return chunk(ns[:k]) @ chunk(ns[k:])

    walk = model.diag([model.one] * len(y))
    for j in range(0, len(counts), 12):
        walk = walk @ chunk(tuple(counts[j:j+12]))
    return walk


def ordered_word(model, y, d, z, counts):
    yi = model.inverse(y)
    return POWER(yi, 8646) @ shift_walk(model, y, d, counts) @ POWER(yi, len(counts)-8646) @ z


def read_signed_factors(model, vertices, y, d, factors):
    """Independent direct product of arbitrary signed shifts on the eight vertices."""
    basis = eigenbasis(y, model)
    inv = model.inverse(basis)
    identity = model.diag([model.one] * len(y))
    source = inv @ d @ basis - identity
    entries = {}
    for i, s in enumerate(vertices):
        for j, t in enumerate(vertices):
            if source[i, j] != model.zero:
                check(s & t == s and (t ^ s).bit_count() >= 2, "discrepancy starts in degree two")
                entries[i, j] = (source[i, j], y[i, i] / y[j, j])
    total = source * model.zero
    # Any degree-four product has endpoints 0,7 and passes through a two-element subset.
    middle = [i for i, s in enumerate(vertices) if s.bit_count() == 2]
    for k, n in factors:
        step = {ij: value * beta**k for ij, (value, beta) in entries.items()}
        # (I+H)(I+N_k)^n, valid also for negative n since triple products vanish.
        for i in middle:
            tail = step.get((i, 7), model.zero)
            total[0, 7] += (n*total[0, i] + (n*(n-1)//2)*step.get((0, i), model.zero)) * tail
        for ij, value in step.items():
            total[ij] += n * value
    return basis @ (identity + total) @ inv


def check_lean_tables(model, x, y, r, e, a, z, d):
    """Compare the field matrices with the input tables expanded in Lean."""
    xi, yi = model.inverse(x), model.inverse(y)
    f = xi @ POWER(y, 3) @ x @ POWER(yi, 4)
    matrices = dict(x=x, xi=xi, y=y, yi=yi, r=r, ri=model.inverse(r), e=e, ei=model.inverse(e),
                    a=a, f=f, z=z, zi=model.inverse(z), d=d, di=model.inverse(d))
    source = (HERE / "AK3LiftCubicFourPathAction.lean").read_text()
    stored = dict(re.findall(r"^  (\w+) := fourTable\(#\[([\d,\s]+)\]\)", source, re.MULTILINE))
    check(stored.keys() == matrices.keys(), "all Lean tables present")
    for name, matrix in matrices.items():
        digits = [sum(int(c)*3**i for i, c in enumerate(v.to_list())) for row in matrix[:-1] for v in row]
        check(digits == [int(s) for s in stored[name].split(",")] and
              list(matrix[-1]) == [model.zero]*7 + [model.one], f"Lean matrix {name}")


def evaluate(model, roots, vertices, edges, counts, repairs):
    """Read the full matrices for one directed subset graph."""
    one = model.one
    identity = model.diag([one] * len(vertices))
    x = model.diag([prod((a for i, a in enumerate(roots) if not s & (1 << i)), start=one) for s in vertices])
    u = identity.copy()
    for i, j, weight in edges:
        u[i, j] = weight
    bands = [[(i, j) for i, s in enumerate(vertices) for j, t in enumerate(vertices)
              if s & t == s and (s ^ t).bit_count() == k] for k in (2, 3, 4)]
    y = complete_middle(model, x, POWER(x, 6), u, bands)
    middle, a, z, r, e, d = model.words(x, y)
    check(np.array_equal(middle, identity), "full middle relation")
    check(all(d[i, j] == identity[i, j] for i, s in enumerate(vertices) for j, t in enumerate(vertices)
              if (s ^ t).bit_count() < 2), "D-I starts in degree two")
    yi = model.inverse(y)

    @cache
    def shift(k):
        return POWER(y, k) @ d @ POWER(yi, k)

    def comm(i, j):
        g, h = shift(i), shift(j)
        return g @ h @ model.inverse(g) @ model.inverse(h)

    order = d @ shift(1), shift(1) @ d
    values = {"cube": a @ a @ a - identity, "order": order[0] - order[1],
              "gap2": comm(0, 2) - identity}
    if counts is None:
        return values
    word = ordered_word(model, y, d, z, counts)
    if len(vertices) == 8:
        check_lean_tables(model, x, y, r, e, a, z, d)
        original = [(i-8646, n) for i, n in enumerate(counts) if n]
        check(np.array_equal(read_signed_factors(model, vertices, y, d, original) @ z, word),
              "direct signed-index evaluation of the original")
    left, right = word @ r, e @ word
    values["word"] = left - right
    for tag, rows in repairs.items():
        corrected = identity
        for gap, row in enumerate(rows, 1):
            # The k-th commutator is y^k [D_0,D_gap] y^-k.
            corrected = corrected @ shift_walk(model, y, comm(0, gap), row) @ POWER(yi, len(row))
        corrected = corrected @ word
        values[tag] = corrected @ r - e @ corrected
        if len(vertices) == 8:
            prefix = []
            for gap, row in enumerate(rows, 1):
                for k, n in enumerate(row):
                    if n:
                        i, j = (k, k+gap) if n > 0 else (k+gap, k)
                        prefix.extend([(i, 1), (j, 1), (i, -1), (j, -1)])
            check(np.array_equal(read_signed_factors(model, vertices, y, d, prefix+original) @ z, corrected),
                  "direct signed-index evaluation of the correction")
    return values, (order[0][0, -1], order[1][0, -1], left[0, -1], right[0, -1])


def path_tables(model, roots, counts, repairs):
    """Each interval coefficient is indexed by its start, end, and ordered edges."""
    tables = defaultdict(lambda: defaultdict(dict))
    for ordering in permutations(range(4)):
        vs = [0]
        for i in ordering:
            vs.append(vs[-1] | (1 << i))
        values, _ = evaluate(model, roots, vs, [(i, i+1, model.one) for i in range(4)], counts, repairs)
        for tag, matrix in values.items():
            for i in range(5):
                for j in range(i, 5):
                    terms = tables[tag][vs[i], vs[j]]
                    path = ordering[i:j]
                    check(path not in terms or terms[path] == matrix[i, j], "independent of maximal chain")
                    terms[path] = matrix[i, j]
    return tables


def test_weights(table, choices, q, zero):
    """Multiply each path by its pair weights and sum in the power basis of F_(3^14).

    The initial subset supplies the same nonzero monomial for every path between
    the given endpoints. It can be removed when checking a zero entry.
    """
    ok = np.ones(len(choices), dtype=bool)
    for terms in table.values():
        if all(c == zero for c in terms.values()):
            continue
        value = np.zeros((len(choices), 14), dtype=np.int16)
        for path, c in terms.items():
            bits = [i for i, (l, r) in enumerate(PAIRS)
                    if l in path and r in path and path.index(l) < path.index(r)]
            exponents = choices[:, bits].sum(axis=1) % 8
            multiples = np.array([[int(d) for d in (c * q**j).to_list()] for j in range(8)], dtype=np.int16)
            value += multiples[exponents]
        ok &= np.all(value % 3 == 0, axis=1)
    return ok


def remainder(row, pivots, zero):
    row = list(row)
    for k, p in pivots:
        if row[k] != zero:
            c = row[k]
            row = [a-c*b for a, b in zip(row, p)]
    return row


def echelon(rows, zero):
    pivots = []
    for row in rows:
        reduced = remainder(row, pivots, zero)
        k = next((i for i, x in enumerate(reduced) if x != zero), None)
        if k is not None:
            pivots.append((k, [x / reduced[k] for x in reduced]))
            pivots.sort(key=lambda item: item[0])
    return pivots


def cube_ideal_intervals(cube, zero):
    """Two-sided ideal generated by A^3-I in the finite acyclic path algebra.

    The idempotents isolate each interval. The generator starts in degree three.
    At degree four it can also be multiplied by one arrow on either side.
    """
    for (s, t), coeffs in cube.items():
        paths = sorted(coeffs)
        degree = (t ^ s).bit_count()
        rows = [[coeffs[p] for p in paths]]
        if degree == 4:
            for i in range(4):
                rows.append([cube[1 << i, t][p[1:]] if p[0] == i else zero for p in paths])
                rows.append([cube[s, t ^ (1 << i)][p[:-1]] if p[-1] == i else zero for p in paths])
        pivots = echelon(rows, zero)
        check(len(pivots) == (8 if degree == 4 else int(degree == 3)), "dimension of ideal in interval")
        yield (s, t), paths, rows, pivots


def solve_two_gaps(order, gap2, word, alpha):
    """Solve the top interval in the quotient, using both reduced commutator rows."""
    a, b = [[(1-alpha)*c for c in row] for row in (order, gap2)]
    target = [-c for c in word]
    pair = next(((i, j) for i, j in combinations(range(len(word)), 2) if a[i]*b[j] != a[j]*b[i]), None)
    check(pair is not None, "independent commutator gaps in the top quotient")
    i, j = pair
    det = a[i]*b[j] - a[j]*b[i]
    u = (target[i]*b[j] - target[j]*b[i]) / det
    v = (a[i]*target[j] - a[j]*target[i]) / det
    check(all(u*x+v*y == z for x, y, z in zip(a, b, target)), "two commutator coefficients")
    return alpha**6, u, v


def check_path_quotient(tables, zero, alpha, separated):
    for (s, t), paths, rows, pivots in cube_ideal_intervals(tables["cube"], zero):
        degree = (t ^ s).bit_count()
        for tag in ["order", "word", "repaired", "joint"]:
            row = [tables[tag][s, t][p] for p in paths]
            survives = any(v != zero for v in remainder(row, pivots, zero))
            check(survives == (degree == 4 and tag in separated), f"{tag} in four-root quotient")
        if degree == 4:
            def vector(tag):
                return [tables[tag][s, t][p] for p in paths]
            check(len(echelon(rows + [vector("order"), vector("gap2")], zero)) == 10 and
                  len(echelon(rows + [vector("order"), vector("word")], zero)) == 10,
                  "independent second gap; the first gap alone cannot repair the word")

            # Left multiplication by a top translation changes Wr-eW by
            # (1-alpha) times its entry. Shifting both indices by k scales it by gamma^k.
            reduced = [remainder(vector(tag), pivots, zero) for tag in ("order", "gap2", "word")]
            solution = solve_two_gaps(*reduced, alpha)
    return solution


def check_joint_obstruction(tables, zero, unpack):
    """Separate the fixed joint word on (t, t^3, t^9, t^243)."""
    intervals = {(s, t) for s in range(16) for t in range(16) if s & t == s}
    check(tables["cube"].keys() == intervals, "all subset intervals present")
    for interval, paths, rows, pivots in cube_ideal_intervals(tables["cube"], zero):
        joint = [tables["joint"][interval][p] for p in paths]
        reduced = remainder(joint, pivots, zero)
        if interval != (0, 15):
            check(all(v == zero for v in reduced), f"joint passes interval {interval}")
            continue

        check(len(paths) == 24 and len(pivots) == 8 and len(echelon(rows + [joint], zero)) == 9,
              "joint raises the top ideal rank from eight to nine")
        # This functional on four of the 24 paths also separates the unreduced
        # word row from the ideal without using the choice of echelon pivots.
        weights = {(0, 1, 2, 3): unpack(1820215), (0, 1, 3, 2): unpack(2),
                   (0, 2, 1, 3): unpack(3580571), (0, 3, 1, 2): unpack(1)}

        def pairing(row):
            return sum((row[paths.index(p)] * w for p, w in weights.items()), zero)

        check(all(pairing(row) == zero for row in rows), "functional kills every top ideal row")
        check(pairing(joint) == reduced[paths.index((0, 3, 1, 2))] == unpack(1761109),
              "nonzero joint obstruction")


def interpolate(solutions):
    """Read both gap polynomials in one common power basis for these quartets."""
    degree = 14 * len(solutions)
    powers = [[int(c) for gamma, _, _ in solutions for c in (gamma**k).to_list()] for k in range(degree)]
    scalars = [[int(c) for values in solutions for c in values[j].to_list()] for j in (1, 2)]
    digits = nmod_mat(scalars, 3) * nmod_mat(powers, 3).inv()
    return [[[0, 1, -1][int(c)] for c in row] for row in digits.tolist()]


def check_quartet_eigenvalues(t, one):
    roots = [t**(3**i) for i in range(14)]
    values = {p: prod((roots[i] for i in p), start=one)**6 for p in combinations(range(14), 4)}
    check(len(set(values.values())) == len(values) == 1001, "distinct eigenvalues of the 1001 quartets")
    seen = set()
    lengths = Counter()
    representatives = []
    for p, gamma in values.items():
        if p in seen:
            continue
        orbit = {tuple(sorted((i+j) % 14 for i in p)) for j in range(14)}
        check(not (orbit & seen) and {values[r] for r in orbit} == {gamma**(3**j) for j in range(14)},
              "disjoint Frobenius orbits of quartets and eigenvalues")
        lengths[len(orbit)] += 1
        representatives.append((p, len(orbit)))
        seen.update(orbit)
    check(lengths == {14: 70, 7: 3} and len(seen) == 1001, "degrees for subsequent interpolation")
    return representatives


def main():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14), var="t")
    t = field.gen()
    model = Paths(field)
    one, zero = model.one, model.zero
    roots = [t**k for k in (1, 3, 9, 27)]
    check_quartet_eigenvalues(t, one)

    def unpack(n):
        return field([(n // 3**i) % 3 for i in range(14)])

    def pack(a):
        return sum(int(v) * 3**i for i, v in enumerate(a.to_list()))

    q = unpack(1158831)
    check(q*q+q == one and q**4 == -one, "generator of F9 units")
    counts = read_counts("cubic_shift_radius8646.txt")
    repairs = {}
    for tag, filename, columns in [("repaired", "cubic_shift_four_path_repair.txt", 14),
                                   ("joint", "cubic_shift_two_quartets.txt", 28)]:
        repairs[tag] = [[-1 if c == "-" else int(c) for c in line]
                        for line in (HERE / filename).read_text().splitlines()]
        check(len(repairs[tag]) == 2 and all(len(row) == columns for row in repairs[tag]) and
              all(c in (-1, 0, 1) for row in repairs[tag] for c in row), "signed commutator columns")
    check(len(counts) == 17293 and sum(c != 0 for row in repairs["repaired"] for c in row) == 17,
          "ordered word and first correction sizes")
    tables = path_tables(model, roots, counts, repairs)
    choices = np.array(np.unravel_index(np.arange(8**6), (8,)*6)).T
    valid = choices[test_weights(tables["cube"], choices, q, zero)]
    check(len(valid) == 369 and sum(all(x % 4 == 0 for x in row) for row in valid) == 15, "admissible F9 weights")
    check(test_weights(tables["order"], valid, q, zero).all() and
          test_weights(tables["word"], valid, q, zero).all(), "all admissible pair weights commute and pass")

    # Cross-check the path summation using direct 16 by 16 matrices on three
    # choices, including a failed cube and a valid weight outside the signs.
    samples = np.array([valid[0], next(row for row in valid if any(row % 4)), [1, 2, 3, 4, 5, 6]])
    direct_cube = []
    for choice in samples:
        edges = []
        for s in range(16):
            for j in range(4):
                if not s & (1 << j):
                    exponent = sum(choice[k] for k, (i, r) in enumerate(PAIRS) if r == j and s & (1 << i))
                    edges.append((s, s | (1 << j), q**int(exponent % 8)))
        vals = evaluate(model, roots, list(range(16)), edges, None, repairs)
        direct_cube.append((vals["cube"] == zero).all())
    check(direct_cube == [True, True, False] and
          np.array_equal(direct_cube, test_weights(tables["cube"], samples, q, zero)), "direct cube cross-check")
    first = check_path_quotient(tables, zero, prod(roots, start=one), {"order", "word"})
    check(interpolate([first]) == repairs["repaired"], "first quartet correction by interpolation")
    other = [t**k for k in (1, 3, 9, 81)]
    second = check_path_quotient(path_tables(model, other, counts, repairs), zero, prod(other, start=one),
                                 {"order", "word", "repaired"})
    check(interpolate([first, second]) == repairs["joint"], "simultaneous interpolation of both quartets")
    third = [t**k for k in (1, 3, 9, 243)]
    check_joint_obstruction(path_tables(model, third, counts, {"joint": repairs["joint"]}), zero, unpack)

    # Independent small representation; ordered endpoints are read on the full
    # matrices, without using the 24 maximal-chain tests.
    h = unpack(1381791)
    vertices = [0, 1, 3, 5, 9, 7, 11, 15]
    edges = [(0,1,one), (1,2,one), (1,3,one), (1,4,one), (2,5,h), (3,5,-h),
             (2,6,-one), (4,6,one), (5,7,one), (6,7,one)]
    vals, endpoints = evaluate(model, roots, vertices, edges, counts, repairs)
    check((vals["cube"] == zero).all() and (vals["repaired"] == zero).all() and (vals["joint"] == zero).all(), "eight-vertex relations and repair")
    for tag in ("order", "word"):
        check([(i, j) for i in range(8) for j in range(8) if vals[tag][i, j] != zero] == [(0,7)],
              f"eight-vertex separation for {tag}")
    check(tuple(map(pack, endpoints)) == (1780889, 4401418, 721497, 3639063), "encoded upper-right entries")
    print("F9 pair weights: 369 of 262144 admissible; all commute at shifts 0,1 and pass the ordered word")
    print("eight vertices: order entries 1780889 and 4401418; word endpoints 721497 and 3639063")
    print("24 maximal paths: cube ideal has top dimension 8; two commutator gaps raise the rank to 10")
    print("17 commutators repair the first quartet and fail the second (t^81)")
    print(sum(c != 0 for row in repairs["joint"] for c in row), "commutators repair all intervals of both quartets")
    print("joint at t^243: 80 proper intervals pass; top rank 8 -> 9, witness 1761109")


if __name__ == "__main__":
    main()
