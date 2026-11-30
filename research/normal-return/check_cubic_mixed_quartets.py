"""Interpolate the two remaining gap corrections on all 59 mixed quartets."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import repeat
from math import prod

from flint import nmod_poly

from check_cubic_five_root_family import (FIRST_MIXED, OrderedCoefficients, digits, inputs, literal_replay,
                                          representatives, signed_gap_rows, solve_quintet_system)
from check_cubic_four_root_paths import cube_ideal_intervals, path_tables, remainder, solve_two_gaps
from check_cubic_mixed_triples import HERE, PowerBasis, check
from check_cubic_quartet_family import mixed_orbits, read_family_coefficients


FIRST_MIXED_QUINTET = ("-101-1--10-110", "1111-0-1-1--10", "10-011-11001-0", "---011-1---01-")


def polynomial(text):
    return nmod_poly([-1 if c == "-" else int(c) for c in text], 3)


@cache
def prior():
    field, model, roots, m4, counts, prefix, _ = inputs()
    m5 = nmod_poly([1], 3)
    for p in representatives():
        gamma = prod((roots[i] for i in p), start=model.one)**6
        m5 *= PowerBasis(field, gamma).mod
    check(m5.degree() == 2002 and m5.gcd(m4) == 1, "pure moduli")
    lines = (HERE / "cubic_shift_143_quintets.txt").read_text().splitlines()
    check(len(lines) == 4 and all(len(s) == 2002 and set(s) <= set("01-") for s in lines),
          "four stored quintet multipliers")
    q = field([(1158831 // 3**i) % 3 for i in range(14)])
    check(q*q+q == model.one and q**4 == -model.one, "quadratic root")
    h = [polynomial(s) for s in lines]
    base = [m4*poly for poly in h]
    for j, row in enumerate(prefix):
        base[j] += nmod_poly(row, 3)
    return field, model, roots+[q, q**3], counts, m4, m5, h, base


def solve_quartet(p, certificate=None):
    field, model, roots, counts, m4, m5, _, base = prior()
    roots = [roots[i] for i in p]
    alpha = prod(roots, start=model.one)
    basis = PowerBasis(field, alpha**6)
    scale = basis.evaluate(m4*m5)
    check(scale != model.zero, f"independent mixed eigenvalue at {p}")

    # On four-edge chains each commutator increment lives only on the top path.
    # Simultaneously shifting the two indices by k multiplies it by gamma^k,
    # even on chains with repeated diagonal entries. Reduce the four polynomials
    # before reading them; literal_replay checks the full-length indices below.
    local = [poly % basis.mod for poly in base]
    def lift_at_root(texts):
        lifted = local.copy()
        for j, text in enumerate(texts):
            lifted[j] = (local[j] + m4*m5*polynomial(text)) % basis.mod
        return lifted

    polynomials = {"canonical": local, "first": lift_at_root(FIRST_MIXED)}
    if certificate is not None:
        polynomials["common"] = lift_at_root(certificate)
    repairs = {tag: [[(0, 1, -1)[int(c)] for c in poly] for poly in rows]
               for tag, rows in polynomials.items()}
    tables = path_tables(model, roots, counts, repairs)
    check(len(tables["cube"]) == 81, "all mixed subset intervals")
    for interval, paths, _, pivots in cube_ideal_intervals(tables["cube"], model.zero):
        def reduced(tag):
            return remainder([tables[tag][interval][path] for path in paths], pivots, model.zero)

        old = reduced("first")
        residual = reduced("canonical")
        if certificate is not None:
            check(all(v == model.zero for v in reduced("common")), f"stored word at {p}, interval {interval}")
        if interval != (0, 15):
            check(all(v == model.zero for row in (old, residual) for v in row), f"proper interval at {p}")
            continue
        _, u, v = solve_two_gaps(reduced("order"), reduced("gap2"), residual, alpha)
        witness = next(((path, sum(int(c)*3**i for i, c in enumerate(value.to_list())))
                        for path, value in zip(paths, old) if value != model.zero), None)
        values = [u/scale, v/scale]
        # lift reconstructs every ambient coordinate, including on the short orbit.
        check(all(basis.evaluate(basis.lift(x)) == x for x in values), f"descent at {p}")
        result = [list(map(int, x.to_list())) for x in values], witness
    return result


def check_first_mixed_quintet(m4, m5, mixed_modulus, lifted):
    field, model, roots, counts, _, _, _, _ = prior()
    first = mixed_orbits(roots, model.one, size=5)[0][0]
    check(first == (0, 1, 2, 3, 14), "first mixed quintet")
    chosen = [roots[i] for i in first]
    basis = PowerBasis(field, prod(chosen, start=model.one)**6)

    # All commutator increments start in degree four. They commute and have
    # exponent three on these chains, so the two ordered prefixes can be combined.
    combined = [m4*poly for poly in lifted]
    for j, row in enumerate(read_family_coefficients()):
        combined[j] += nmod_poly(row, 3)
    prefix = [[(0, 1, -1)[int(c)] for c in poly] for poly in combined]
    ideal_rank, ranks, coordinates = solve_quintet_system(
        first, field, model, roots, m4*m5*mixed_modulus, counts, prefix, OrderedCoefficients(field, counts, prefix))
    check(ideal_rank == 60 and ranks == ((1, 2), (2, 3), (3, 4), (4, 4)), "first mixed quintet ranks")
    changes = [basis.lift(field(row)) for row in coordinates]
    texts = [digits(poly, 14) for poly in changes]
    check(tuple(texts) == FIRST_MIXED_QUINTET, "first mixed quintet multipliers")
    extended = [poly + m5*mixed_modulus*change for poly, change in zip(lifted, changes)]
    extra = signed_gap_rows(m4, extended)
    check(all((nmod_poly(row, 3) - m4*old) % (m4*m5*mixed_modulus) == 0 for row, old in zip(extra, lifted)),
          "the integer prefix preserves the pure families and all mixed quartets")
    check(max(i+j for j, row in enumerate(extra, 1) for i, n in enumerate(row) if n) == 3839,
          "mixed quintet correction stays inside radius 8646")
    check(not literal_replay(chosen, extra), "literal repair of all 243 mixed intervals")
    print("first mixed quintet: all 120 paths replayed; multipliers", texts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--write", action="store_true", help="save the reconstructed two-row certificate")
    args = parser.parse_args()
    field, model, roots, _, m4, m5, h, _ = prior()
    orbits = mixed_orbits(roots, model.one)
    check([p for p, _ in orbits[:2]] == [(0, 1, 2, 14), (0, 1, 2, 15)], "handoff representatives")
    modulus = nmod_poly([1], 3)
    k = [nmod_poly([], 3), nmod_poly([], 3)]
    local = []
    old_passes = []
    path = HERE / "cubic_shift_59_mixed_quartets.txt"
    certificate = None if args.write else path.read_text().splitlines()
    if certificate is not None:
        check(len(certificate) == 2 and all(len(s) == 819 and set(s) <= set("01-") for s in certificate),
              "two mixed multipliers, constant terms first")
    with ProcessPoolExecutor(args.jobs) as pool:
        results = pool.map(solve_quartet, (p for p, _ in orbits), repeat(certificate))
        for (p, degree), (coords, witness) in zip(orbits, results):
            gamma = prod((roots[i] for i in p), start=model.one)**6
            basis = PowerBasis(field, gamma)
            values = [field(row) for row in coords]
            check(basis.mod.degree() == degree and modulus.gcd(basis.mod) == 1, f"CRT factor at {p}")
            if witness is None:
                old_passes.append(p)
            if p == orbits[0][0]:
                check(tuple(digits(basis.lift(x), 14) for x in values) == FIRST_MIXED, "shared first mixed repair")
            if p == orbits[1][0] or degree == 7:
                print(p, "degree", degree, "previous witness", witness,
                      "local multipliers", [digits(basis.lift(x), degree) for x in values], flush=True)
            scale = basis.evaluate(modulus)
            for j, value in enumerate(values):
                k[j] += modulus*basis.lift((value-basis.evaluate(k[j]))/scale)
            modulus *= basis.mod
            local.append((basis, values))
    check(len(local) == 59 and modulus.degree() == 819 and modulus[0] != 0 and modulus.gcd(m4*m5) == 1,
          "59 independent mixed factors")
    check(old_passes == [orbits[0][0]], "the previously shared lift passes just the first mixed quartet")
    check(all([basis.evaluate(poly) for poly in k] == values for basis, values in local),
          "one pair of polynomials solves every mixed quartet")
    lifted = h.copy()
    for j in range(2):
        lifted[j] = h[j] + m5*k[j]
    extra = signed_gap_rows(m4, lifted)
    check(all((nmod_poly(row, 3) - m4*old) % (m4*m5) == 0 for row, old in zip(extra, h)),
          "the mixed prefix preserves the pure quartet and quintet residues")
    for p in (orbits[1][0], next(p for p, degree in orbits if degree == 7)):
        check(not literal_replay([roots[i] for i in p], extra), f"full signed word on all intervals at {p}")
    check_first_mixed_quintet(m4, m5, modulus, lifted)

    lines = [digits(poly, 819) for poly in k]
    if args.write:
        path.write_text("\n".join(lines)+"\n")
    else:
        check(certificate == lines, "stored mixed certificate")
    print("prior word passes", old_passes)
    print("all 59 mixed representatives / 819 quartets pass; local rank 2, augmented rank 2")
    print("prefix counts", [sum(n != 0 for n in row) for row in extra])
    print("largest prefix shift", max(i+j for j, row in enumerate(extra, 1) for i, n in enumerate(row) if n))


if __name__ == "__main__":
    main()
