"""Check mixed octets with one or two degree-31 roots in the 38-root set."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path

from check_cubic_mixed_triples import Paths, check, compositum
from check_cubic_thirty_three import normalized_paths
from check_cubic_thirty_three_octets import quotient_dimension


@lru_cache(maxsize=1)
def field_and_rows():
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


def check_orbits(cases):
    seen = set()
    for gap in cases:
        t_indices, z_indices = indices(gap)
        # The square Frobenius adds two to both indices, modulo 14 and 31.
        orbit = {(tuple(sorted((i+2*k) % 14 for i in t_indices)), tuple(sorted((j+2*k) % 31 for j in z_indices)))
                 for k in range(7*31)}
        check(len(orbit) == (7*31 if gap else 31) and orbit.isdisjoint(seen), "distinct Frobenius orbits")
        seen.update(orbit)
    pairs = len(cases) > 1
    check(len(seen) == 31 + (7*comb(31, 2) if pairs else 0), "all unordered octets of the selected types")
    check(sum(0 in old for old, _ in seen) == 31 + (6*comb(31, 2) if pairs else 0), "all octets containing t")


def check_case(gap):
    model, t, z, rows = field_and_rows()
    t_indices, z_indices = indices(gap)
    roots = [t**(3**i) for i in t_indices[:-1]] + [z**(3**j) for j in z_indices] + [t]
    entries = {p: value for p, _, value in normalized_paths(model, roots, rooted_paths(1, 3), commutator=True)}
    cubes = {p: cube_from_cuts(entries, p, model.zero) for p in rooted_paths(3, 5)}
    missing, width = quotient_dimension(model, cubes, rows)
    if gap == 0:
        # Independent check: evaluate the literal group word on every required
        # path, then eliminate rows in their original order without the minor.
        for p, _, value in normalized_paths(model, roots, rooted_paths(1, 5)):
            if len(p) >= 3:
                check(value == cubes[p], "literal and three-cut cube coefficients")
    dimension = missing
    if gap == 0 or missing:
        dimension, full_width = quotient_dimension(model, cubes)
        check(full_width == width, "same top columns")
    return gap, width, width-missing, dimension


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", action="store_true", help="also test the 15 unordered degree-31 pair gaps")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    cases = range(16) if args.pairs else (0,)
    check_orbits(cases)
    print("z_count gap top_columns saved_rank quotient_dimension", flush=True)
    with ProcessPoolExecutor(args.jobs) as pool:
        for gap, width, rank, dimension in pool.map(check_case, cases):
            print(2 if gap else 1, gap, width, rank, dimension, flush=True)


if __name__ == "__main__":
    main()
