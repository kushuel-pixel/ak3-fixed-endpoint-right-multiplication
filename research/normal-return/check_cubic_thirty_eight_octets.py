"""Check selected mixed octet types in the 38-root set."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_cubic_mixed_triples import F14, F31, Paths, check, compositum
from check_cubic_thirty_three import normalized_paths
from check_cubic_thirty_three_octets import canonical_indices, quotient_dimension


@lru_cache(maxsize=2)
def field_and_rows(sparse=False):
    if sparse:
        x = fmpz_mod_poly_ctx(3).gen()
        modulus = x**434 + x**67 - 1
        check(modulus.is_irreducible(), "degree-434 field modulus")
        field = fq_default_ctx(modulus=modulus)
        polynomials = fq_default_poly_ctx(field)

        def first_root(coefficients):
            return min((r for r, _ in polynomials(coefficients).roots()), key=lambda r: tuple(map(int, r.to_list())))

        t, z = first_root(F14), first_root(F31)
    else:
        field, t, z = compositum()
    rows = frozenset(map(int, Path(__file__).with_name("cubic_thirty_three_top_rows.txt").read_text().split()))
    check(len(rows) == 140, "saved 140 distinct top rows")
    return Paths(field), t, z, rows


def rooted_paths(first, last):
    return (p for size in range(first, last+1) for p in permutations(range(8), size)
            if 7 not in p or p[-1] == 7)


def cube_from_cuts(entries, path, zero):
    # A has weight zero, so concatenation in (A-I)^3 has no diagonal twist.
    return sum((entries[path[:i]] * entries[path[i:j]] * entries[path[j:]]
                for i, j in combinations(range(1, len(path)), 2)), zero)


def indices(gap):
    # Put the fixed endpoint t last. For a pair, omit the degree-14 index 12.
    t_indices = tuple(range(2, 12 if gap else 14, 2)) + (0,)
    z_indices = (0, gap) if gap else (0,)
    return t_indices, z_indices


def check_orbits(representatives):
    seen, z_sizes = set(), set()
    for t_indices, z_indices in representatives:
        size = len(z_indices)
        z_sizes.add(size)
        # The square Frobenius adds two to both indices, modulo 14 and 31.
        orbit = {(tuple(sorted((i+2*k) % 14 for i in t_indices)), tuple(sorted((j+2*k) % 31 for j in z_indices)))
                 for k in range(7*31)}
        orbit_size = 31 if size == 1 else 7*31
        check(len(orbit) == orbit_size and orbit.isdisjoint(seen), "distinct Frobenius orbits")
        seen.update(orbit)
    total = sum(comb(7, 8-size)*comb(31, size) for size in z_sizes)
    rooted = sum(comb(6, 7-size)*comb(31, size) for size in z_sizes)
    check(len(seen) == total, "all unordered octets of the selected types")
    check(sum(0 in ts for ts, _ in seen) == rooted, "all octets containing t")


def triple_cases():
    z_triples = [(0, a, b) for a, b in combinations(range(1, 31), 2)
                 if (0, a, b) == canonical_indices((0, a, b))]
    check(len(z_triples) == 145, "all cyclic triples of degree-31 indices")
    return [(gap, zs) for gap in range(1, 4) for zs in z_triples]


def triple_indices(gap, z_indices):
    # Omit t_12 and t_(12-2*gap), and put the fixed endpoint t_0 last.
    t_indices = tuple(i for i in range(2, 12, 2) if i != 12-2*gap) + (0,)
    return t_indices, z_indices


def check_roots(t_indices, z_indices, *, control=False, sparse=False):
    model, t, z, rows = field_and_rows(sparse)
    roots = [t**(3**i) for i in t_indices[:-1]] + [z**(3**j) for j in z_indices] + [t]
    entries = {p: value for p, _, value in normalized_paths(model, roots, rooted_paths(1, 3), commutator=True)}
    cubes = {p: cube_from_cuts(entries, p, model.zero) for p in rooted_paths(3, 5)}
    missing, width = quotient_dimension(model, cubes, rows)
    if control:
        # Independent check: evaluate the literal group word on every required
        # path, then eliminate rows in their original order without the minor.
        for p, _, value in normalized_paths(model, roots, rooted_paths(1, 5)):
            if len(p) >= 3:
                check(value == cubes[p], "literal and three-cut cube coefficients")
    dimension = missing
    if control or missing:
        dimension, full_width = quotient_dimension(model, cubes)
        check(full_width == width, "same top columns")
    return width, width-missing, dimension


def check_case(gap):
    return gap, *check_roots(*indices(gap), control=gap == 0)


def check_triple(case):
    roots = triple_indices(*case)
    result = check_roots(*roots, sparse=True)
    # First, middle and last representative, one per omitted t-pair distance.
    if case in ((1, (0, 1, 2)), (2, (0, 3, 25)), (3, (0, 10, 20))):
        check(result == check_roots(*roots, control=True), "literal cube and rank in the t+z basis")
    return result


def quintet_control(t_indices):
    zs = (0, 1, 2, 3, 4)
    result = check_roots(t_indices[1:]+(0,), zs, control=True)
    check(result == (140, 140, 0), "five-degree-31 control")
    return t_indices+zs+result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pairs", action="store_true", help="also test the 15 unordered degree-31 pair gaps")
    group.add_argument("--triples", action="store_true", help="test all 435 five-plus-three representatives")
    group.add_argument("--quintet-controls", action="store_true",
                       help="test the first degree-31 quintet for each of the five degree-14 triples")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.quintet_controls:
        triples = [p for p in combinations(range(0, 14, 2), 3)
                   if p == min(tuple(sorted((i+2*k) % 14 for i in p)) for k in range(7))]
        check(len(triples) == 5, "all cyclic triples of even degree-14 indices")
        print("t0 t1 t2 z0 z1 z2 z3 z4 top_columns saved_rank quotient_dimension", flush=True)
        with ProcessPoolExecutor(args.jobs) as pool:
            for row in pool.map(quintet_control, triples):
                print(*row, flush=True)
        return
    if args.triples:
        cases = triple_cases()
        check_orbits(triple_indices(*case) for case in cases)
        print("omitted_t_gap z0 z1 z2 top_columns saved_rank quotient_dimension", flush=True)
        with ProcessPoolExecutor(args.jobs) as pool:
            for (gap, zs), result in zip(cases, pool.map(check_triple, cases)):
                print(gap, *zs, *result, flush=True)
        return
    cases = range(16) if args.pairs else (0,)
    check_orbits(indices(gap) for gap in cases)
    print("z_count gap top_columns saved_rank quotient_dimension", flush=True)
    with ProcessPoolExecutor(args.jobs) as pool:
        for gap, width, rank, dimension in pool.map(check_case, cases):
            print(2 if gap else 1, gap, width, rank, dimension, flush=True)


if __name__ == "__main__":
    main()
