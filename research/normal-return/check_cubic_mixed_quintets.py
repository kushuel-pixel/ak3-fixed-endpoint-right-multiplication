"""Solve the four gap corrections on all 169 mixed five-root orbits."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from math import prod

from flint import nmod_poly

from check_cubic_five_root_family import (OrderedCoefficients, digits, literal_replay, signed_rows,
                                          solve_quintet_system)
from check_cubic_mixed_quartets import FIRST_MIXED_QUINTET, polynomial, prior
from check_cubic_mixed_triples import HERE, PowerBasis, check
from check_cubic_quartet_family import mixed_orbits


@cache
def mixed_inputs():
    field, model, roots, counts, m4, m5, h, base = prior()
    lines = (HERE / "cubic_shift_59_mixed_quartets.txt").read_text().splitlines()
    check(len(lines) == 2 and all(len(s) == 819 and set(s) <= set("01-") for s in lines),
          "stored mixed quartet multipliers")
    lifted = h.copy()
    combined = base.copy()
    for j, line in enumerate(lines):
        change = m5*polynomial(line)
        lifted[j] = h[j] + change
        combined[j] = base[j] + m4*change
    previous_modulus = m4*m5
    for p, _ in mixed_orbits(roots, model.one):
        gamma = prod((roots[i] for i in p), start=model.one)**6
        factor = PowerBasis(field, gamma).mod
        check(previous_modulus.gcd(factor) == 1, "independent mixed quartet factor")
        previous_modulus *= factor
    check(previous_modulus.degree() == 3822, "quartet and pure quintet conditions")
    prefix = signed_rows(combined)
    system = field, model, roots, previous_modulus, counts, prefix, OrderedCoefficients(field, counts, prefix)
    return system, m4, lifted


def solve(p):
    system, _, _ = mixed_inputs()
    return solve_quintet_system(p, *system)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--write", action="store_true", help="store the reconstructed mixed quintet multipliers")
    args = parser.parse_args()
    system, m4, lifted = mixed_inputs()
    field, model, roots, previous_modulus, _, _, _ = system
    orbits = mixed_orbits(roots, model.one, size=5)
    check([p for p, _ in orbits[:2]] == [(0, 1, 2, 3, 14), (0, 1, 2, 3, 15)], "handoff representatives")
    modulus = nmod_poly([1], 3)
    polys = [nmod_poly([], 3) for _ in range(4)]
    first = [polynomial(text) for text in FIRST_MIXED_QUINTET]
    solutions, old_passes = [], []
    profiles = Counter()
    with ProcessPoolExecutor(args.jobs) as pool:
        results = pool.map(solve, (p for p, _ in orbits))
        for i, ((p, degree), (ideal_rank, ranks, coordinates)) in enumerate(zip(orbits, results), 1):
            gamma = prod((roots[j] for j in p), start=model.one)**6
            basis = PowerBasis(field, gamma)
            check(degree == basis.mod.degree() == 14 and modulus.gcd(basis.mod) == 1, f"new factor at {p}")
            values = [field(row) for row in coordinates]
            if [basis.evaluate(poly) for poly in first] == values:
                old_passes.append(p)
            if i <= 2:
                texts = tuple(digits(basis.lift(v), degree) for v in values)
                print(p, "local multipliers", texts, flush=True)
                if i == 1:
                    check(texts == FIRST_MIXED_QUINTET, "reproduce shared multipliers")
            scale = basis.evaluate(modulus)
            for j, value in enumerate(values):
                polys[j] += modulus*basis.lift((value-basis.evaluate(polys[j])) / scale)
            modulus *= basis.mod
            solutions.append((basis, values))
            profiles[ideal_rank, ranks] += 1
            if i % 20 == 0:
                print(i, p, "ideal and gap ranks", ideal_rank, ranks[-1], flush=True)
    check(len(solutions) == 169 and modulus.degree() == 2366 and modulus[0] != 0
          and previous_modulus.gcd(modulus) == 1, "independent mixed quintet conditions")
    check(all(poly.degree() < modulus.degree() for poly in polys)
          and all([basis.evaluate(poly) for poly in polys] == values for basis, values in solutions),
          "common multipliers at every mixed quintet")
    check(profiles == {(60, ((1, 2), (2, 3), (3, 4), (4, 4))): 169}
          and old_passes == [orbits[0][0]], "mixed orbit ranks and the original first-orbit repair")
    extra = signed_rows(m4*old + previous_modulus*change for old, change in zip(lifted, polys))
    check(all((nmod_poly(row, 3)-m4*old) % previous_modulus == 0 for row, old in zip(extra, lifted)),
          "integer prefixes preserve every earlier condition")
    print("rank profiles", dict(profiles), "previous multipliers pass", old_passes, flush=True)
    maximum = max(k+j for j, row in enumerate(extra, 1) for k, c in enumerate(row) if c)
    check(maximum == 6191, "all shifts stay inside the original radius")
    print("prefix counts", [sum(c != 0 for c in row) for row in extra], "maximum shift", maximum, flush=True)
    for p in (orbits[1][0], next(p for p, _ in orbits if 14 in p and 15 in p)):
        check(not literal_replay([roots[i] for i in p], extra), f"full literal replay at {p}")
        print("all 243 literal intervals pass at", p, flush=True)
    lines = [digits(poly, 2366) for poly in polys]
    path = HERE / "cubic_shift_169_mixed_quintets.txt"
    if args.write:
        path.write_text("\n".join(lines)+"\n")
    else:
        check(path.read_text().splitlines() == lines, "stored four-row certificate")


if __name__ == "__main__":
    main()
