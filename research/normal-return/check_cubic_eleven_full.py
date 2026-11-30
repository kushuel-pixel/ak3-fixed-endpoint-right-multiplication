"""Reconstruct the eleven-root power row and check the relations with all t orders free."""
import argparse
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
from pathlib import Path

import numpy as np

from check_cubic_eleven_power import native_quartic_result, nonsingular_paths, power_coefficients, write_native_inputs
from check_cubic_eleven_projections import paths_with_chains, projection_model
from check_cubic_mixed_triples import check
from check_cubic_nine_root_full import LogField, path_codes


def full_power_row(field, words, *, q_power=1):
    # The ninth power cycles the seven t labels and fixes either quadratic root. Each orbit has
    # exactly one word whose first t label is zero, even if the word starts in q.
    first = words[np.arange(len(words)), np.argmax(words != 7, axis=1)]
    paths = nonsingular_paths(words[first == 0], 191520)
    representatives = path_codes(paths[-1], 8)
    base = power_coefficients(field, paths, q_power=q_power)
    q = words == 7
    keep = ~np.any(q[:, :-2] & q[:, 1:-1] & q[:, 2:], axis=1)
    source = words[keep]
    rotation = first[keep]
    canonical = np.where(source == 7, 7, (source-rotation[:, None]) % 7)
    codes = path_codes(canonical, 8)
    indices = np.searchsorted(representatives, codes)
    check(np.array_equal(representatives[indices], codes), "all nonsingular orbits represented")
    check(np.all(np.bincount(indices) == 7), "each representative has seven lifts")
    weights = np.full(len(words), field.n, dtype="<u4")
    weights[keep] = (base[indices] * 9**rotation.astype(np.int64)) % field.n
    if q_power == 1:
        # The first orbit has an independently evaluated half-order projection.
        earlier = np.argmax(words == 0, axis=1) < np.argmax(words == 1, axis=1)
        check(sha256(weights[earlier].tobytes()).hexdigest() ==
              "ac2218ec312c4cba4d197ae7326dc18b6eae5b0b337656ad724c1ecad4b19e6d",
              "reconstruct the independently evaluated half-order projection")
    else:
        # In the second orbit evaluate every surviving word again without using Frobenius.
        direct = power_coefficients(field, nonsingular_paths(words, 1340640), q_power=q_power)
        check(np.array_equal(weights[keep], direct), "direct powers agree on every nonsingular path")
        print("directly checked nonsingular coefficients:", len(direct), flush=True)
    print("full paths, nonsingular paths, orbits:", len(words), np.count_nonzero(keep), len(base), flush=True)
    return weights


def cubic_rules():
    # Orient each symmetrized triple from its least word to minus the other words.
    rules = {}
    for triple in combinations_with_replacement(range(8), 3):
        if len(set(triple)-{7}) + triple.count(7) == 3:
            rules[triple] = sorted(set(permutations(triple))-{triple})

    def normal(word, start):
        # Reduce over F_3 after using the indicated rule as the first step.
        reduced = {}
        for rhs in rules[word[start:start+3]]:
            pending = [(-1, word[:start]+rhs+word[start+3:])]
            while pending:
                value, term = pending.pop()
                for i in range(len(term)-2):
                    if term[i:i+3] in rules:
                        pending.extend((-value, term[:i]+t+term[i+3:]) for t in rules[term[i:i+3]])
                        break
                else:
                    reduced[term] = (reduced.get(term, 0)+value) % 3
        return {w: v for w, v in reduced.items() if v}

    # Two overlapping sorted triples have a sorted union of length four or five.
    # Disjoint substitutions commute, and every step increases lexicographic order.
    for length in (4, 5):
        for word in combinations_with_replacement(range(8), length):
            if word.count(7) <= 4 and len(set(word)-{7})+word.count(7) == length:
                check(normal(word, 0) == normal(word, length-3), "cubic overlap resolves")
    return rules


def check_cubic_quotient(field, words, weights, *, q_power=1):
    def code(triple):
        a, b, c = triple
        return 64*a+8*b+c

    changes = {code(left): [code(right)-code(left) for right in rhs]
               for left, rhs in cubic_rules().items()}
    codes = path_codes(words, 8).tolist()
    index = {w: i for i, w in enumerate(codes)}
    row = weights.tolist()
    n = field.n
    zech = field.sums[:n].tolist()
    dimension = 0
    for i, w in enumerate(codes):
        for shift in range(24, -1, -3):
            triple = (w >> shift) & 511
            if triple not in changes:
                continue
            if row[i] != n:
                minus = (row[i]+n//2) % n
                for step in changes[triple]:
                    j = index[w+(step << shift)]
                    a = row[j]
                    if a == n:
                        row[j] = minus
                    else:
                        z = zech[(minus-a) % n]
                        row[j] = n if z == n else (a+z) % n
                row[i] = n
            break
        else:
            dimension += 1
    support = len(row)-row.count(n)
    first = next(i for i, a in enumerate(row) if a != n)
    check((dimension, support) == (139104, 139100), "full cubic dimension and support")
    known = {1: 4197068, 3: 4435987}
    check(tuple(words[first]) == (0, 2, 1, 7, 3, 7, 4, 7, 5, 7, 6) and field.exp[row[first]] == known[q_power],
          "first nonzero cubic coordinate")
    print("cubic dimension, nonzero power coordinates:", dimension, support, flush=True)


def check_full_quartics(executable, directory, direction):
    result = native_quartic_result(executable, directory, (1,)*7, direction)
    check(result == (17031, 640, 39068, 0), f"{direction} full quotient and power difference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="destination for the native reducer inputs")
    parser.add_argument("--q-power", type=int, choices=(1, 3), default=1,
                        help="exponent of the repeated quadratic root (default: 1)")
    parser.add_argument("--quartic-reducer", type=Path, metavar="EXECUTABLE",
                        help="also check the full quartic quotient from both ends")
    args = parser.parse_args()
    words = np.asarray(paths_with_chains((1,)*7), dtype=np.int8)
    check(len(words) == 1663200, "all eleven-letter paths")
    # Each interval row is counted once by the path with sorted internal letters.
    adjacent = words[:, :-1] <= words[:, 1:]
    for length, expected in ((3, 3432240), (4, 1039920)):
        intervals = np.lib.stride_tricks.sliding_window_view(adjacent, length-1, axis=1)
        check(np.count_nonzero(np.all(intervals, axis=2)) == expected, "number of full interval rows")
    field = LogField()
    weights = full_power_row(field, words, q_power=args.q_power)
    check_cubic_quotient(field, words, weights, q_power=args.q_power)
    _, coefficient = projection_model(q_power=args.q_power)
    args.directory.mkdir(parents=True, exist_ok=True)
    write_native_inputs(args.directory, words, field, coefficient, weights)
    if args.quartic_reducer:
        for direction in ("forward", "reverse"):
            check_full_quartics(args.quartic_reducer, args.directory, direction)


if __name__ == "__main__":
    main()
