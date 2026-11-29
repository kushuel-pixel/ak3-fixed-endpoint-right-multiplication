"""Reconstruct the two gap polynomials and replay one word on all 73 quartets."""
from collections import Counter
from itertools import combinations
from math import comb, prod

from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly

from check_cubic_four_root_paths import (check_quartet_eigenvalues, cube_ideal_intervals,
                                         path_tables, remainder, solve_two_gaps)
from check_cubic_mixed_triples import F14, HERE, Paths, PowerBasis, check, read_counts


def check_word(model, roots, counts, coefficients, passes_top):
    tables = path_tables(model, roots, counts, {"family": coefficients})
    check(len(tables["cube"]) == 81, "all subset intervals")
    for interval, paths, _, pivots in cube_ideal_intervals(tables["cube"], model.zero):
        def reduced(tag):
            return remainder([tables[tag][interval][p] for p in paths], pivots, model.zero)

        # The family row comes from multiplying the actual signed factors,
        # independently of the two linear equations used for interpolation.
        passes = all(v == model.zero for v in reduced("family"))
        check(passes == (interval != (0, 15) or passes_top), f"word on interval {interval}")
        if interval == (0, 15):
            solution = solve_two_gaps(reduced("order"), reduced("gap2"), reduced("word"),
                                      prod(roots, start=model.one))
    return solution


def mixed_orbits(roots, one, size=4):
    """Four- or five-root Frobenius representatives containing quadratic roots."""
    expected_lengths = {4: {14: 58, 7: 1}, 5: {14: 169}}[size]
    eigenvalues = {prod((roots[i] for i in p), start=one)**6 for p in combinations(range(16), size)}
    check(len(eigenvalues) == comb(16, size), "distinct eigenvalues at this subset size")
    frobenius = [roots.index(x**3) for x in roots]
    seen = set()
    lengths = Counter()
    representatives = []
    for p in combinations(range(16), size):
        if p[-1] < 14 or p in seen:
            continue
        orbit = set()
        q = p
        while q not in orbit:
            orbit.add(q)
            q = tuple(sorted(frobenius[i] for i in q))
        check(q == p and orbit.isdisjoint(seen), "disjoint mixed orbits")
        seen.update(orbit)
        lengths[len(orbit)] += 1
        representatives.append((p, len(orbit)))
    check(len(seen) == comb(16, size) - comb(14, size) and lengths == expected_lengths, "mixed orbit coverage")
    return representatives


def read_family_coefficients():
    lines = (HERE / "cubic_shift_73_quartets.txt").read_text().splitlines()
    check(len(lines) == 2 and all(len(line) == 1001 and set(line) <= set("01-") for line in lines),
          "two signed gap polynomials, constant terms first")
    return [[-1 if c == "-" else int(c) for c in line] for line in lines]


def main():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14), var="t")
    model = Paths(field)
    roots = [field.gen()**(3**i) for i in range(14)]
    counts = read_counts("cubic_shift_radius8646.txt")
    coefficients = read_family_coefficients()
    polynomials = [nmod_poly(row, 3) for row in coefficients]
    modulus = nmod_poly([1], 3)
    reconstructed = [nmod_poly([], 3), nmod_poly([], 3)]
    for quartet, degree in check_quartet_eigenvalues(field.gen(), model.one):
        gamma, u, v = check_word(model, [roots[i] for i in quartet], counts, coefficients, True)
        basis = PowerBasis(field, gamma)
        check(basis.mod.degree() == degree and modulus.gcd(basis.mod) == 1,
              f"independent CRT factor at {quartet}")
        scale = basis.evaluate(modulus)
        for j, required in enumerate((u, v)):
            # lift also verifies descent to F_(3^7) on the three short orbits.
            change = basis.lift((required - basis.evaluate(reconstructed[j])) / scale)
            reconstructed[j] += modulus * change
        modulus *= basis.mod
    check(modulus.degree() == 1001 and reconstructed == polynomials, "CRT recovers the stored word")
    print("73 representatives / 1001 quartets: the same word passes all 81 intervals per representative")
    print(sum(n != 0 for row in coefficients for n in row), "commutators at gaps 1 and 2")

    q = field([(1158831 // 3**i) % 3 for i in range(14)])
    check(q*q+q == model.one and q**4 == -model.one, "quadratic root")
    mixed_orbits(roots + [q, q**3], model.one)
    check_word(model, roots[:3] + [q], counts, coefficients, False)
    print("first mixed quartet (t,t^3,t^9,q): only the top interval fails; the two gaps span the target")
    print("819 extra quartets / 59 orbits; distinct eigenvalues across all 1820 quartets")


if __name__ == "__main__":
    main()
