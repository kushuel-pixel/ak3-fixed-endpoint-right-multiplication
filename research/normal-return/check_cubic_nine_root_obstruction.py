"""Test central powers on paths in the first product-one nine-root orbit."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations, product
from math import prod

import numpy as np

from check_cubic_five_root_family import record_chain
from check_cubic_five_root_gaps import chain_matrices
from check_cubic_four_root_paths import POWER
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import check


def verify_middle_slopes():
    _, model, roots, *_ = prior()
    chosen = roots[:14:2]+roots[-2:]
    rotation = (1, 2, 3, 4, 5, 6, 0, 7, 8)
    check(all(r**9 == chosen[j] for r, j in zip(chosen, rotation)), "square Frobenius fixes this root set")
    # A change on one path of the current length sees only diagonal factors to
    # its left and right. Common diagonal rescaling leaves the middle word fixed.
    for size in range(1, 10):
        for subset in combinations(chosen, size):
            ratio = prod(subset, start=model.one)
            x = model.diag([ratio, model.one])
            y = model.diag([ratio**6, model.one])
            y[0, 1] = model.one
            slope = model.words(x, y)[0][0, 1]
            check((slope == model.zero) == (size == 1), "free edges and unique higher middle entries")


def read_path(path):
    field, model, roots, *_ = prior()
    chosen = roots[:14:2]+roots[-2:]
    vertices, y, a, _, r, e, _ = chain_matrices(model, chosen, path)
    identity = model.diag([model.one]*10)
    cube = a @ a @ a - identity
    power = 3**field.degree()-1
    rp, ep = POWER(r, power), POWER(e, power)
    check(all(matrix[i, j] == identity[i, j] for matrix in (rp, ep)
              for i in range(10) for j in range(i, 10) if (i, j) != (0, 9)), "powers are supported at the top")
    check(y[0, 0] == y[9, 9] and prod(chosen, start=model.one) == model.one, "powers commute with x and y")
    if path == tuple(range(9)):
        x = model.diag([prod(chosen[i:], start=model.one) for i in range(10)])
        numbers = [sum(int(c)*3**i for i, c in enumerate(v.to_list())) for v in
                   (rp[0, 9], ep[0, 9], (rp-ep)[0, 9], (cube @ x - x @ cube)[0, 3])]
        check(numbers == [3990624, 1889371, 2167595, 3892426], "raw path and its noncentral cube")
    entries = [list(map(int, cube[i, j].to_list())) for i in range(10) for j in range(i, 10)]
    return vertices, entries, list(map(int, (rp-ep)[0, 9].to_list()))


def sparse_pivots(rows, width, zero):
    pivots = {}
    for source in sorted(rows, key=len):
        row = source.copy()
        while row:
            k = min(row)
            c = row[k]
            if k not in pivots:
                pivots[k] = {i: v/c for i, v in row.items()}
                break
            for i, v in pivots[k].items():
                entry = row.get(i, zero)-c*v
                if entry == zero:
                    row.pop(i, None)
                else:
                    row[i] = entry
        if len(pivots) == width:
            break
    return pivots


def test_projection(paths, readings):
    field, model, *_ = prior()
    cube, rows = defaultdict(dict), defaultdict(dict)
    residual = []
    for index, (path, (vertices, entries, difference)) in enumerate(zip(paths, readings)):
        matrix = np.empty((10, 10), dtype=object)
        matrix[np.triu_indices(10)] = [field(v) for v in entries]
        record_chain(cube, vertices, path, matrix)
        residual.append(field(difference))
        # On a proper interval [A^3,x]=0 forces the interval of A^3-I to vanish.
        # Its two outer paths specify the ideal row. The full interval has equal
        # x- and y-endpoints and imposes no such row in the fixed quotient.
        for i in range(7):
            for j in range(i+3, 10):
                if (i, j) != (0, 9) and matrix[i, j] != model.zero:
                    rows[path[:i], path[j:]][index] = matrix[i, j]
    check(len(residual) == len(paths), "all paths in the projection")
    pivots = sparse_pivots(rows.values(), len(paths), model.zero)
    for k in sorted(pivots):
        c = residual[k]
        if c != model.zero:
            for i, v in pivots[k].items():
                residual[i] -= c*v
    witness = next(((p, sum(int(c)*3**i for i, c in enumerate(v.to_list())))
                    for p, v in zip(paths, residual) if v != model.zero), None)
    return len(rows), len(pivots), witness


def short_cube(path):
    _, model, roots, *_ = prior()
    chosen = roots[:14:2]+roots[-2:]
    subroots = [chosen[i] for i in path]
    _, _, a, _, _, _, _ = chain_matrices(model, subroots, tuple(range(len(path))))
    return list(map(int, (a @ a @ a)[0, -1].to_list()))


def short_profiles(paths, pool, values):
    field, model, *_ = prior()
    rows, ranks = defaultdict(dict), []
    # Spectator roots rescale x and y by c and c^6. The commutator A has
    # weight zero, so each short ordered subpath can be evaluated just once.
    for length in (3, 4):
        pieces = sorted({p[i:i+length] for p in paths for i in range(10-length)} - values.keys())
        values.update((p, field(v)) for p, v in zip(pieces, pool.map(short_cube, pieces, chunksize=8)))
        for index, p in enumerate(paths):
            for i in range(10-length):
                j = i+length
                v = values[p[i:j]]
                if v != model.zero:
                    rows[p[:i], p[j:]][index] = v
        ranks.append(len(sparse_pivots(rows.values(), len(paths), model.zero)))
    return ranks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--large", action="store_true", help="also check projections with 1680 to 7560 paths")
    args = parser.parse_args()
    verify_middle_slopes()
    blocks = ((0, 1), (2, 3), (4, 5), (6, 7), (8,))
    adjacent = [sum(p, ()) for p in product(*(permutations(block) for block in blocks))]
    with ProcessPoolExecutor(args.jobs) as pool:
        ordered = tuple(range(9))
        first, rotated = pool.map(read_path, (ordered, (1, 2, 3, 4, 5, 6, 0, 7, 8)))
        field = prior()[0]
        check(all(field(v)**9 == field(w) for v, w in zip(first[1]+[first[2]], rotated[1]+[rotated[2]])),
              "all cube entries and the power difference rotate by Frobenius")
        profile = test_projection(adjacent, pool.map(read_path, adjacent, chunksize=4))
        check(profile == (133, 16, None), "sixteen-path projection")
        print("four adjacent swaps:", len(adjacent), "proper ideal rows / rank / residual witness", profile)
        if args.large:
            split = [p+q for p, q in product(permutations(range(4)), permutations(range(4, 9)))]
            projections = [(split, [2529, 2880])]
            for groups, expected in (
                    (((0, 1, 2), (3, 4, 5), (6, 7, 8)), [1545, 1680]),
                    (((0, 1, 2), (3, 4, 5), (6, 7), (8,)), [4505, 5040]),
                    (((0, 1, 2), (3, 4), (5, 6), (7, 8)), [6606, 7560])):
                paths = [p for p in permutations(range(9)) if all(tuple(i for i in p if i in g) == g for g in groups)]
                projections.append((paths, expected))
            values = {}
            for paths, expected in projections:
                ranks = short_profiles(paths, pool, values)
                check(ranks == expected and ranks[-1] == len(paths), "length four exhausts this projection")
                print(len(paths), "paths, ranks using lengths through three and four:", ranks, flush=True)


if __name__ == "__main__":
    main()
