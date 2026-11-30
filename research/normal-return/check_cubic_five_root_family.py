"""Solve and replay the gap 1..4 correction on the degree-14 five-root orbits."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, permutations
from math import prod

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly

from check_cubic_five_root_gaps import MULTIPLIERS, chain_action, chain_matrices, gap_directions, ideal_pivots
from check_cubic_four_root_paths import POWER, check_quartet_eigenvalues, echelon, ordered_word, remainder, shift_walk
from check_cubic_mixed_triples import F14, HERE, Paths, PowerBasis, check, read_counts
from check_cubic_quartet_family import read_family_coefficients


FIRST_MIXED = ("10011101101-10", "101---000-0001")


class OrderedCoefficients:
    """Read the ordered shift product in the y-eigenbasis, where (D-I)^3 = 0."""
    def __init__(self, field, counts, prefix):
        self.field = field
        self.counts = counts
        self.polys = fq_default_poly_ctx(field)
        self.linear = self.polys(counts)
        self.prefix = [self.polys(row) for row in prefix]
        self.pairs = {}
        self.orientations = {}

    @cache
    def single(self, a):
        return self.linear(a) / a**8646

    @cache
    def ordered_pairs(self, a):
        # At the later index l, sum the contributions from earlier indices k < l
        # and from two factors within the signed power at l itself.
        previous, power = self.field.zero(), self.field.one()
        coefficients = []
        for n in self.counts:
            coefficients.append(n*previous + (n*(n-1)//2)*power)
            previous += n*power
            power *= a
        return self.polys(coefficients)

    def pair(self, a, b):
        key = (a, b)
        if key not in self.pairs:
            # Each ordered_pairs polynomial has 17293 coefficients. Keep one
            # per orbit of the first eigenvalue, rotating both arguments together.
            if a not in self.orientations:
                conjugate = a
                for j in range(14):
                    self.orientations.setdefault(conjugate, (a, (-j) % 14))
                    conjugate = conjugate**3
            a, twist = self.orientations[a]
            b = b.frobenius(twist)
            ab = a*b
            value = self.ordered_pairs(a)(b) / ab**8646
            for j, poly in enumerate(self.prefix, 1):
                value += poly(ab) * (b**j - a**j)
            # All input coefficients are integers.
            while (a, b) not in self.pairs:
                self.pairs[a, b] = value
                a, b, value = a**3, b**3, value**3
        return self.pairs[key]

    def product(self, model, y, n):
        ratios = {(i, j): y[i, i]/y[j, j] for i in range(6) for j in range(i+2, 6)}
        acc = model.identity.copy()
        for (i, j), a in ratios.items():
            acc[i, j] = n[i, j] * self.single(a)
            for k in range(i+2, j-1):
                acc[i, j] += n[i, k]*n[k, j]*self.pair(ratios[i, k], ratios[k, j])
        return acc


@cache
def inputs():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14), var="t")
    model = Paths(field)
    roots = [field.gen()**(3**i) for i in range(14)]
    modulus = nmod_poly([1], 3)
    for quartet, _ in check_quartet_eigenvalues(field.gen(), model.one):
        gamma = prod((roots[i] for i in quartet), start=model.one)**6
        modulus *= PowerBasis(field, gamma).mod
    check(modulus.degree() == 1001, "quartet modulus")
    counts = read_counts("cubic_shift_radius8646.txt")
    prefix = read_family_coefficients()
    return field, model, roots, modulus, counts, prefix, OrderedCoefficients(field, counts, prefix)


def literal_prefix(model, y, d, rows):
    yi, di = model.inverse(y), model.inverse(d)
    prefix = model.diag([model.one] * len(y))
    for j, row in enumerate(rows, 1):
        h = POWER(y, j) @ d @ POWER(yi, j)
        c = d @ h @ di @ model.inverse(h)
        prefix = prefix @ shift_walk(model, y, c, row) @ POWER(yi, len(row))
    return prefix


def record_chain(table, vertices, path, matrix):
    for i, s in enumerate(vertices):
        for j in range(i, len(vertices)):
            terms = table[s, vertices[j]]
            subpath = path[i:j]
            check(terms.get(subpath, matrix[i, j]) == matrix[i, j], "agreement on common paths")
            terms[subpath] = matrix[i, j]


def solve_quintet(quintet):
    return solve_quintet_system(quintet, *inputs())


def solve_quintet_system(quintet, field, model, roots, modulus, counts, prefix, coefficients):
    zero, one = model.zero, model.one
    roots = [roots[i] for i in quintet]
    top = PowerBasis(field, prod(roots, start=one)**6)
    scale = top.evaluate(modulus)
    check(top.mod.degree() == 14 and scale != zero, f"independent eigenvalue at {quintet}")
    quartet_betas = {prod(subset, start=one)**6 for subset in combinations(roots, 4)}
    check(all(PowerBasis(field, beta).evaluate(modulus) == zero for beta in quartet_betas),
          "the quartet modulus kills every degree-four eigenvalue")
    cube, word, gaps = defaultdict(dict), defaultdict(dict), {}
    for p in permutations(range(5)):
        vertices, y, a, z, r, e, d, basis, inv, n = chain_action(model, roots, p)
        check(all(y[i, i]/y[i+4, i+4] in quartet_betas for i in (0, 1)), "quartet eigenvalues on the chain")
        w = basis @ coefficients.product(model, y, n) @ inv @ z
        if p == (0, 1, 2, 3, 4):
            direct = literal_prefix(model, y, d, prefix) @ ordered_word(model, y, d, z, counts)
            check(np.array_equal(w, direct), f"independent ordered product at {quintet}")
        left = w @ r
        record_chain(cube, vertices, p, a @ a @ a - model.identity)
        record_chain(word, vertices, p, left - e @ w)
        endpoint = scale * (left[5, 5] - e[0, 0]*w[5, 5])
        gaps[p] = gap_directions(y, n, endpoint, 4, zero)

    check(len(cube) == 243 and len(gaps) == 120, "all intervals and paths")
    for interval, terms in cube.items():
        paths = sorted(terms)
        pivots = ideal_pivots(cube, interval, paths, zero)
        residual = remainder([word[interval][p] for p in paths], pivots, zero)
        if interval != (0, 31):
            check(all(v == zero for v in residual), f"proper interval {interval} at {quintet}")
            continue
        rows = [remainder([gaps[p][j] for p in paths], pivots, zero) for j in range(4)]
        ranks = [(len(echelon(rows[:j], zero)), len(echelon(rows[:j]+[residual], zero))) for j in range(1, 5)]
        check(ranks[-1] == (4, 4), f"four-gap ranks at {quintet}: {ranks}")
        augmented = [row + [field(i == j) for j in range(4)] for i, row in enumerate(rows)]
        rest = remainder([-v for v in residual] + [zero]*4, echelon(augmented, zero), zero)
        values = [-v for v in rest[-4:]]
        check(all(v + sum((c*row[i] for c, row in zip(values, rows)), zero) == zero
                  for i, v in enumerate(residual)), f"all top coordinates at {quintet}")
        result = len(pivots), tuple(ranks), [list(map(int, c.to_list())) for c in values]
    return result


def representatives():
    seen = set()
    for p in combinations(range(14), 5):
        if p not in seen:
            orbit = {tuple(sorted((i+j) % 14 for i in p)) for j in range(14)}
            check(len(orbit) == 14 and orbit.isdisjoint(seen), "full disjoint quintet orbit")
            seen.update(orbit)
            yield p
    check(len(seen) == 2002, "all degree-14 quintets")


def digits(poly, width):
    return "".join("01-"[int(poly[i])] for i in range(width))


def signed_rows(polynomials):
    return [[(0, 1, -1)[int(c)] for c in poly] for poly in polynomials]


def signed_gap_rows(modulus, polynomials):
    return signed_rows(modulus*poly for poly in polynomials)


def literal_replay(roots, extra):
    _, model, _, _, counts, prefix, _ = inputs()
    size = len(roots)
    identity = model.diag([model.one] * (size+1))
    cube, word = defaultdict(dict), defaultdict(dict)
    for p in permutations(range(size)):
        vertices, y, a, z, r, e, d = chain_matrices(model, roots, p)
        w = literal_prefix(model, y, d, extra) @ literal_prefix(model, y, d, prefix)
        w = w @ ordered_word(model, y, d, z, counts)
        record_chain(cube, vertices, p, a @ a @ a - identity)
        record_chain(word, vertices, p, w @ r - e @ w)
    failures = {}
    for interval, terms in cube.items():
        paths = sorted(terms)
        pivots = ideal_pivots(cube, interval, paths, model.zero)
        residual = remainder([word[interval][p] for p in paths], pivots, model.zero)
        witness = next(((p, v) for p, v in zip(paths, residual) if v != model.zero), None)
        if witness is not None:
            path, value = witness
            failures[interval] = (len(pivots), path, sum(int(c)*3**i for i, c in enumerate(value.to_list())))
    check(len(cube) == 3**size, "complete literal interval table")
    return failures


def check_mixed_extension(field, model, roots, quartet_modulus, quintet_modulus, polys, extra):
    q = field([(1158831 // 3**i) % 3 for i in range(14)])
    check(q*q+q == model.one and q**4 == -model.one, "quadratic root")
    extended = roots + [q, q**3]
    mixed_betas = {prod((extended[i] for i in p), start=model.one)**6
                   for p in combinations(range(16), 4) if p[-1] >= 14}
    pure_betas = {prod(p, start=model.one)**6 for k in (4, 5) for p in combinations(roots, k)}
    check(len(mixed_betas) == 819 and len(pure_betas) == 3003 and mixed_betas.isdisjoint(pure_betas),
          "the extra quartets have eigenvalues outside both pure families")
    mixed_roots = roots[:3] + [q]
    check(literal_replay(mixed_roots, extra) == {(0, 15): (8, (0, 3, 1, 2), 4311758)},
          "the canonical interpolants fail only the top mixed interval")

    # Lift the two local gap corrections by the product of both pure moduli.
    # Changing H_j by a multiple of the quintet modulus fixes its 143 residues.
    lifted = polys.copy()
    for j, text in enumerate(FIRST_MIXED):
        change = nmod_poly([-1 if c == "-" else int(c) for c in text], 3)
        lifted[j] = polys[j] + quintet_modulus*change
    check(not literal_replay(mixed_roots, signed_gap_rows(quartet_modulus, lifted)),
          "literal replay of the mixed extension on all 81 intervals")
    print("first mixed quartet: witness 4311758; lifting gaps 1 and 2 repairs all intervals")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="number of quintets to evaluate in parallel")
    parser.add_argument("--write", action="store_true", help="save the four reconstructed multiplier polynomials")
    args = parser.parse_args()
    field, model, roots, quartet_modulus, _, _, _ = inputs()
    quintets = list(representatives())
    modulus = nmod_poly([1], 3)
    polys = [nmod_poly([], 3) for _ in range(4)]
    profiles = Counter()
    solutions = []
    with ProcessPoolExecutor(args.jobs) as pool:
        for index, (p, (ideal_rank, ranks, values)) in enumerate(zip(quintets, pool.map(solve_quintet, quintets)), 1):
            gamma = prod((roots[i] for i in p), start=model.one)**6
            basis = PowerBasis(field, gamma)
            values = [field(v) for v in values]
            if index == 1:
                check(tuple(digits(basis.lift(v), 14) for v in values) == MULTIPLIERS, "first quintet reference")
            check(modulus.gcd(basis.mod) == 1, f"coprime quintet factor at {p}")
            scale = basis.evaluate(modulus)
            for j, v in enumerate(values):
                polys[j] += modulus*basis.lift((v-basis.evaluate(polys[j]))/scale)
            modulus *= basis.mod
            solutions.append((basis, values))
            profiles[ideal_rank, ranks] += 1
            if index <= 2 or index % 20 == 0:
                print(index, p, "ideal / gap / augmented", ideal_rank, ranks[-1], flush=True)
    check(len(quintets) == 143 and modulus.degree() == 2002 and modulus[0] != 0
          and modulus.gcd(quartet_modulus) == 1,
          "independent quartet and quintet moduli")
    check(all([basis.evaluate(poly) for poly in polys] == values for basis, values in solutions),
          "common interpolants satisfy every local system")
    previous = [nmod_poly([-1 if c == "-" else int(c) for c in text], 3) for text in MULTIPLIERS]
    previous_passes = [p for p, (basis, values) in zip(quintets, solutions)
                       if [basis.evaluate(poly) for poly in previous] == values]
    print("representatives passed by the original first-quintet multipliers:", previous_passes)
    lines = [digits(poly, 2002) for poly in polys]
    extra = signed_gap_rows(quartet_modulus, polys)
    check(not literal_replay([roots[i] for i in quintets[1]], extra), "literal replay on the second quintet")
    check_mixed_extension(field, model, roots, quartet_modulus, modulus, polys, extra)
    path = HERE / "cubic_shift_143_quintets.txt"
    if args.write:
        path.write_text("\n".join(lines)+"\n")
    else:
        check(lines == path.read_text().splitlines(), "stored quintet certificate")
    print("rank profiles:", dict(profiles))
    print("added commutators by gap:", [sum(n != 0 for n in row) for row in extra])
    print("largest added shift:", max(k+j for j, row in enumerate(extra, 1) for k, n in enumerate(row) if n))
    print("all 143 representatives pass; full literal replay on (0,1,2,3,5)")


if __name__ == "__main__":
    main()
