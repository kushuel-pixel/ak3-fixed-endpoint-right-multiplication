"""Prepare the four-plus-four sweep, or verify its record with five direct FLINT reductions."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, islice, permutations, product
from math import comb
from pathlib import Path
from random import Random

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_poly_ctx, nmod_mat

from check_cubic_mixed_triples import F14, F31, Paths, check, compositum
from check_cubic_thirty_three import normalized_paths
from check_cubic_thirty_three_octets import quotient_dimension
from check_cubic_thirty_eight_octets import check_roots, rooted_paths


def cyclic_quartets(n):
    reps = []
    covered = set()
    for tail in combinations(range(1, n), 3):
        p = (0,)+tail
        if p in covered:
            continue
        orbit = {tuple(sorted((i+j) % n for i in p)) for j in range(n)}
        check(p == min(orbit) and len(orbit) == n and orbit.isdisjoint(covered), "cyclic quartet orbit")
        reps.append(p)
        covered.update(orbit)
    check(len(covered) == comb(n, 4) and sum(0 in p for p in covered) == comb(n-1, 3), "quartet coverage")
    return reps


def cases():
    ts, zs = cyclic_quartets(7), cyclic_quartets(31)
    check((len(ts), len(zs)) == (5, 1015), "all four-plus-four representatives")
    return list(product(ts, zs))


def direct_control(sample):
    i, ts, zs, expected = sample
    ordered_t = tuple(2*j for j in ts[1:])+(0,)
    result = check_roots(ordered_t, zs, control=True)
    check(result == expected, "literal group word and original-order reduction")
    return i, ts, zs, result


def verify_record(record, representatives, jobs):
    lines = record.read_text().splitlines()
    check(len(lines) == 1+len(representatives) and
          lines[0] == "t0 t1 t2 t3 z0 z1 z2 z3 top_columns saved_rank quotient_dimension", "complete quartet record")
    samples = []
    for i, ((ts, zs), line) in enumerate(zip(representatives, lines[1:])):
        values = tuple(map(int, line.split()))
        check(values[:8] == tuple(2*j for j in ts)+zs and len(values) == 11, "ordered quartet labels")
        width, rank, dim = values[8:]
        check(0 <= rank <= min(140, width) and 0 <= dim <= width-rank, "rank bounds")
        # The first, last and three interior representatives, one per t shape.
        if i % 1015 == (i//1015)*1014//4:
            samples.append((i, ts, zs, (width, rank, dim)))
    with ProcessPoolExecutor(min(jobs, len(samples))) as pool:
        for i, ts, zs, result in pool.map(direct_control, samples):
            print("direct FLINT control", i, tuple(2*j for j in ts), zs, *result, flush=True)


def commutators(model, roots):
    shift = [(i+1) % 7 for i in range(7)]+[7+(j+2) % 31 for j in range(31)]
    values = {}
    for length in (1, 2, 3):
        for path in permutations(range(38), length):
            if path in values:
                continue
            subpaths = (path[i:i+k] for k in range(1, length+1) for i in range(length+1-k))
            value = next(v for sub, _, v in normalized_paths(model, roots, subpaths, commutator=True)
                         if sub == path)
            p = path
            while p not in values:
                values[p] = value
                p = tuple(shift[i] for i in p)
                value = value**9
            check(p == path and value == values[path], "Frobenius closure of short commutator coefficients")
    return (values[p] for k in range(1, 4) for p in permutations(range(38), k))


def prepare(directory, representatives):
    directory.mkdir(parents=True, exist_ok=True)
    # B = F_3[s] has degree 62, and u has degree 7 over both F_3 and B.
    base_mod = [1]+[0]*9+[2]+[0]*51+[1]
    outer_mod = [2, 0, 1, 0, 0, 0, 0, 1]
    polys = fmpz_mod_poly_ctx(3)
    check(all(polys(p).is_irreducible() for p in (base_mod, outer_mod)), "both tower moduli")
    field, s, u = compositum(base_mod, outer_mod)
    model, polynomials = Paths(field), fq_default_poly_ctx(field)

    def first_root(poly):
        return min((r for r, _ in polynomials(poly).roots()), key=lambda r: tuple(map(int, r.to_list())))

    t, z = first_root(F14), first_root(F31)
    roots = [t**(3**(2*i)) for i in range(7)]+[z**(3**i) for i in range(31)]

    def digits(v):
        a = list(map(int, v.to_list()))
        return a+[0]*(434-len(a))

    basis = [digits(u**i*s**j) for i in range(7) for j in range(62)]
    inverse = np.array(nmod_mat(basis, 3).inv().tolist(), dtype=np.int16)

    def write_elements(name, elements):
        # Convert to seven blocks of 62 ternary digits. Dot products are <= 1736.
        iterator = iter(elements)
        with (directory/name).open("wb") as out:
            while block := list(islice(iterator, 256)):
                values = (np.array([digits(v) for v in block], dtype=np.int16) @ inverse) % 3
                packed = np.zeros((len(block), 7, 64), dtype=np.uint8)
                packed[:, :, :62] = values.reshape(-1, 7, 62)
                out.write(packed.tobytes())

    write_elements("comm.bin", commutators(model, roots))
    rng = Random(4345075)

    def arithmetic():
        for i in range(64):
            a, b = (field([rng.randrange(3) for _ in range(434)]) for _ in range(2))
            if i == 0:
                a, b = field([2]*434), field.zero()
            yield from (a, b, a+b, a-b, a*b, 1/a)
    write_elements("arithmetic.bin", arithmetic())

    with (directory/"cases.txt").open("w") as out:
        for ts, zs in representatives:
            print(*ts[1:], *(7+j for j in zs), 0, file=out)

    # Check the whole selected matrix on the first octet, before computing its rank.
    ts, zs = representatives[0]
    first = [roots[i] for i in ts[1:]]+[roots[7+j] for j in zs]+[roots[0]]
    cubes = {p: v for p, _, v in normalized_paths(model, first, rooted_paths(1, 5))}
    rows = set(map(int, Path(__file__).with_name("cubic_thirty_three_top_rows.txt").read_text().split()))
    matrix = {}
    check(quotient_dimension(model, cubes, rows, top_matrix=matrix) == (0, 140) and
          len(rows) == 140 and set(matrix) == rows, "full FLINT reference minor")
    write_elements("reference.bin", (v for i in sorted(rows) for v in matrix[i]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    targets = parser.add_mutually_exclusive_group(required=True)
    targets.add_argument("--prepare", type=Path, metavar="DIRECTORY")
    targets.add_argument("--verify", type=Path, metavar="RECORD")
    parser.add_argument("--jobs", type=int, default=1, help="parallel direct FLINT controls for --verify")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    representatives = cases()
    if args.verify is not None:
        verify_record(args.verify, representatives, args.jobs)
    else:
        prepare(args.prepare, representatives)
        print("Prepared 5075 orbits, short coefficients, arithmetic controls and the full reference minor.")


if __name__ == "__main__":
    main()
