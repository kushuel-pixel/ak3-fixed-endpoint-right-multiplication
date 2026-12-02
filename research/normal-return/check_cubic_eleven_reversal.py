"""Audit reversal on the full third-orbit tables and verify folding on a pilot."""

import argparse
from pathlib import Path

import numpy as np

from check_cubic_eleven_projections import interval_rows
from check_cubic_eleven_split import reduce_row
from check_cubic_eleven_third import field_target, interval_coefficient, paths_for, third_model
from check_cubic_mixed_triples import check
from check_cubic_nine_root_full import LogField
from check_cubic_nine_root_obstruction import sparse_pivots


def audit_tables(directory):
    forward = np.fromfile(directory / "forward.bin", dtype="<u4")
    reverse = np.fromfile(directory / "reverse.bin", dtype="<u4")
    check(len(forward) == 6_652_800 and np.array_equal(forward, reverse), "full power row is reversal symmetric")
    order = 3**14 - 1
    for length, filename in ((4, "quartics.bin"), (5, "quintics.bin")):
        table = np.fromfile(directory / filename, dtype="<u4").reshape((9,) * length)
        reversed_table = table.transpose(tuple(reversed(range(length))))
        signed = np.where(table == order, order, (table + order // 2) % order) if length == 4 else table
        check(np.array_equal(reversed_table, signed), f"length {length} coefficient reversal sign")
        print(length, "nonzero interval coefficients:", np.count_nonzero(table != order), flush=True)


def compare_pilot(directory):
    _, pilot = paths_for((6, 1, 1))
    original = list(map(tuple, pilot.tolist()))
    words = sorted(original + [word[::-1] for word in original])
    index = {word: i for i, word in enumerate(words)}
    check(len(index) == len(words), "pilot and its mirror are disjoint")
    representatives = [index[word if word.index(6) < word.index(7) else word[::-1]] for word in words]
    check(len(set(representatives)) * 2 == len(words), "one column per reversal pair")
    context, model, roots = third_model()
    coefficient = interval_coefficient(model, roots)

    def fold(row):
        image = {}
        for column, scalar in row.items():
            representative = representatives[column]
            value = image.get(representative, model.zero) + scalar
            if value == model.zero:
                image.pop(representative, None)
            else:
                image[representative] = value
        return image

    weights = np.fromfile(directory / "forward.bin", dtype="<u4")
    check(len(weights) == len(original), "expected the 6+1+1 pilot input")
    difference = field_target(context, original, weights, LogField())
    target = {index[word]: value for path, value in difference.items() for word in (path, path[::-1])}
    folded_target = fold(target)
    rows = []
    print("length, new crossing rows, direct dimension/support, folded dimension/support", flush=True)
    for length in (3, 4, 5):
        crossings = 0
        for terms in interval_rows(words, length):
            row = {i: model.one if length == 3 else coefficient(word) for i, word in terms}
            row = {i: value for i, value in row.items() if value != model.zero}
            if row:
                rows.append(row)
                crossings += len({representatives[i] == i for i in row}) == 2
        direct = sparse_pivots(rows, len(words), model.zero)
        folded = sparse_pivots([fold(row) for row in rows], len(words) // 2, model.zero)
        direct_support = len(reduce_row(target, direct, model.zero))
        folded_support = len(reduce_row(folded_target, folded, model.zero))
        check(bool(direct_support) == bool(folded_support), "direct and folded zero decisions")
        print(length, crossings, (len(words) - len(direct), direct_support),
              (len(words) // 2 - len(folded), folded_support), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("full", type=Path, help="third-orbit input with all singleton orders free")
    parser.add_argument("pilot", type=Path, help="third-orbit input generated with --chains 6 1 1")
    args = parser.parse_args()
    audit_tables(args.full)
    compare_pilot(args.pilot)
