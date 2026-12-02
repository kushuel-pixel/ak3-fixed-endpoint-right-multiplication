"""Compare direct and two-stage elimination on the 9,240-path third-orbit pilot."""

import argparse
from pathlib import Path

import numpy as np

from check_cubic_eleven_projections import interval_rows
from check_cubic_eleven_third import field_target, interval_coefficient, paths_for, third_model
from check_cubic_mixed_triples import check
from check_cubic_nine_root_full import LogField
from check_cubic_nine_root_obstruction import sparse_pivots


def reduce_row(source, pivots, zero):
    row = source.copy()
    image = {}
    while row:
        first = min(row)
        scalar = row.pop(first)
        if first not in pivots:
            image[first] = scalar
            continue
        for column, value in pivots[first].items():
            if column == first:
                continue
            result = row.get(column, zero) - scalar * value
            if result == zero:
                row.pop(column, None)
            else:
                row[column] = result
    return image


def compare(directory):
    _, path_array = paths_for((6, 1, 1))
    words = list(map(tuple, path_array.tolist()))
    context, model, roots = third_model()
    weights = np.fromfile(directory / "forward.bin", dtype="<u4")
    check(len(weights) == len(words), "expected the 6+1+1 input")
    difference = field_target(context, words, weights, LogField())
    target = {i: difference[word] for i, word in enumerate(words) if word in difference}
    coefficient = interval_coefficient(model, roots)
    side = [word.index(6) < word.index(7) for word in words]
    inside, crossing = [], []
    print("length, internal rows, crossing rows, half dimensions, added rank, joint dimension, support", flush=True)
    for length in (3, 4, 5):
        for terms in interval_rows(words, length):
            row = {i: model.one if length == 3 else coefficient(word) for i, word in terms}
            row = {i: value for i, value in row.items() if value != model.zero}
            if not row:
                continue
            both = len({side[i] for i in row}) == 2
            labels = terms[0][1]
            check(both == (6 in labels and 7 in labels), "the pilot's crossing-row criterion")
            (crossing if both else inside).append(row)

        width = len(words)
        internal_basis = sparse_pivots(inside, width, model.zero)
        halves = [side.count(s) - sum(side[i] == s for i in internal_basis) for s in (True, False)]
        projected = [reduce_row(row, internal_basis, model.zero) for row in crossing]
        joint_basis = sparse_pivots(projected, sum(halves), model.zero)
        joint = reduce_row(reduce_row(target, internal_basis, model.zero), joint_basis, model.zero)
        joint_dimension = sum(halves) - len(joint_basis)
        direct_basis = sparse_pivots(inside + crossing, width, model.zero)
        check(joint_dimension == width - len(direct_basis), "two-stage and direct dimensions")
        check(joint == reduce_row(target, direct_basis, model.zero), "two-stage and direct residues")
        print(length, len(inside), len(crossing), halves, len(joint_basis), joint_dimension, len(joint), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="third-orbit input generated with --chains 6 1 1")
    compare(parser.parse_args().directory)
