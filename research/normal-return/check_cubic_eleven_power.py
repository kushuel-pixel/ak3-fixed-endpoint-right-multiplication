"""Evaluate the central power difference on chain projections of the eleven-root orbit."""
import argparse
import subprocess
from itertools import product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx

from check_cubic_eleven_projections import (cubic_pivots, interval_rows, paths_with_chains,
                                            projection_model, projection_roots)
from check_cubic_eleven_suffixes import suffix_reduction
from check_cubic_mixed_triples import F14, check
from check_cubic_nine_root_full import LogField, coefficients, path_codes, ternary
from check_cubic_thirty_three import middle_triangle
from check_cubic_thirty_three_octets import add_to


def nonsingular_mask(words, alphabet_size=8):
    repeated = words == alphabet_size - 1
    return ~np.any(repeated[:, :-2] & repeated[:, 1:-1] & repeated[:, 2:], axis=1)


def nonsingular_paths(words, expected, *, alphabet_size=8):
    full = np.array(words, dtype=np.int8)
    full = full[nonsingular_mask(full, alphabet_size)]
    check(len(full) == expected, "paths surviving singleton cubic rows")
    levels = [np.empty((1, 0), dtype=np.int8)] + [None]*10 + [full]
    codes = path_codes(full, alphabet_size)
    for length in range(10, 0, -1):
        # Removing either end generates every contiguous subword.
        codes = np.union1d(codes//alphabet_size, codes % (alphabet_size**length))
        powers = alphabet_size**np.arange(length-1, -1, -1, dtype=np.int64)
        levels[length] = ((codes[:, None]//powers) % alphabet_size).astype(np.int8)
    return levels


def check_full_orbits(field, top, difference):
    # The ninth power fixes q and rotates the other seven labels by one.
    # Rotate the first non-q label to zero to compare within each orbit.
    first = top[np.arange(len(top)), np.argmax(top != 7, axis=1)]
    shift = (-first) % 7
    canonical = np.where(top == 7, 7, (top + shift[:, None]) % 7)
    codes = path_codes(canonical, 8)
    powers = 9**shift.astype(np.int64)
    values = np.where(difference == field.n, field.n, (difference*powers) % field.n)
    order = np.argsort(codes)
    same = np.diff(codes[order]) == 0
    check(np.all(np.diff(values[order])[same] == 0), "power difference on overlapping rotations")
    # There are 266 admissible placements of the four q letters and 7!/7 orders per placement.
    check(len(codes)-np.count_nonzero(same) == 191520, "every nonsingular full-orbit representative")


def power_coefficients(field, paths, *, q_power=1):
    model, roots = projection_roots(q_power=q_power)
    _, difference = coefficients(field, paths, model, roots, include_powers=True, verify_resonant_powers=True)
    # Compare with literal 12 by 12 matrices, including the published handoff example.
    example = (7, 0, 7, 1, 7, 2, 7, 3, 4, 5, 6)
    top = paths[-1]
    indices = np.flatnonzero(np.all(top == example, axis=1))
    check(len(indices) == 1, "known eleven-root path in the projection")
    known = {1: 4310303, 3: 3336051}
    check(field.exp[difference[indices[0]]] == known[q_power], "published raw power difference")
    for index in np.linspace(0, len(top)-1, 9, dtype=int):
        x, y = middle_triangle(model, [roots[i] for i in top[index]])
        middle, _, _, r, e, _ = model.words(x, y)
        check(np.array_equal(middle, model.diag([model.one]*12)), "literal middle relation")
        raw = np.linalg.matrix_power(r, field.n) - np.linalg.matrix_power(e, field.n)
        check(field.exp[difference[index]] == ternary(raw[0, 11]), "literal power difference")
    check(np.all(difference != field.n), "all nonsingular raw coefficients are nonzero")
    return difference


def power_row(field, paths, *, verify_full_orbits=False):
    top = paths[-1]
    difference = power_coefficients(field, paths)
    if verify_full_orbits:
        check_full_orbits(field, top, difference)
    ctx = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14))
    powers = 3**np.arange(14, dtype=np.int32)
    digits = (field.exp[difference, None]//powers) % 3
    return {tuple(word): ctx(d.tolist()) for word, d in zip(top.tolist(), digits)}


def check_cubic_remainder(words, target, model, row_count, expected, first_coordinate):
    rows = interval_rows(words, 3)
    check(len(rows) == row_count, "number of cubic interval rows")
    pivots = cubic_pivots(rows)
    del rows
    row = [target.get(word, model.zero) for word in words]
    for i in sorted(pivots):
        value = row[i]
        if value == model.zero:
            continue
        for j, scale in pivots[i].items():
            if i != j:
                row[j] = row[j]-value if scale == 1 else row[j]+value
        row[i] = model.zero
    nonzero = [i for i, value in enumerate(row) if value != model.zero]
    dimension = len(words)-len(pivots)
    check((dimension, len(nonzero)) == expected, "cubic quotient and target support")
    first = nonzero[0]
    check((words[first], ternary(row[first])) == first_coordinate,
          "first nonzero coefficient in the cubic normal form")
    print("cubic quotient, nonzero target coordinates:", dimension, len(nonzero), flush=True)


def reduce_target(start, model, dims, outgoing, prepend, target, reverse):
    """Accumulate the weighted path row a prefix at a time in its suffix quotient."""
    def visit(state, prefix):
        if not dims[state]:
            return {}
        if not outgoing[state]:
            word = prefix[::-1] if reverse else prefix
            value = target.get(word, model.zero)
            return {} if value == model.zero else {0: value}
        result = {}
        for label, dest in outgoing[state].items():
            suffix = visit(dest, prefix+(label,))
            for j, coefficient in suffix.items():
                for col, value in prepend[state, label][j].items():
                    add_to(result, col, coefficient*value, model.zero)
        return result

    return visit(start, ())


def unit_path(start, outgoing, prepend, model):
    # Each free column is the image of one outgoing letter times a free column
    # in its destination. Follow these columns down to an individual path.
    state, column = start, 0
    word = []
    while outgoing[state]:
        unit = {column: model.one}
        label, column = next((label, j) for label in outgoing[state]
                             for j, row in enumerate(prepend[state, label]) if row == unit)
        word.append(label)
        state = outgoing[state][label]
    check(column == 0, "terminal basis is the empty path")
    return tuple(word)


def check_projection(chains, model, coefficient, target, reverse, q_limit, expected):
    start = (0,)*len(chains)
    ordered = tuple(chain[::-1] for chain in chains) if reverse else chains
    value = (lambda word: coefficient(word[::-1])) if reverse else coefficient
    dims, outgoing, prepend, width = suffix_reduction(ordered, value, model, quintic_max_q=q_limit)
    check((dims[start], width) == expected and len(dims) == prod(len(chain)+1 for chain in chains),
          "suffix quotient, state count and maximum width")
    residue = reduce_target(start, model, dims, outgoing, prepend, target, reverse)
    check(not residue, "power difference vanishes in the quotient")
    if not dims[start]:
        # For 3+1+1+1+1, only the first letter of the ordered triple leaves a
        # nonzero suffix. The relations starting at the root span its 500 columns.
        check([dims[dest] for dest in outgoing[start].values()] == [500, 0, 0, 0, 0, 0],
              "nonzero summand before the last elimination")
    else:
        # In a nonzero quotient one surviving path changes the first coordinate by one.
        path = unit_path(start, outgoing, prepend, model)
        word = path[::-1] if reverse else path
        check(word in target, "unit path survived the q,q,q filter")
        changed = target.copy()
        changed[word] += model.one
        control = reduce_target(start, model, dims, outgoing, prepend, changed, reverse)
        check(control == {0: model.one}, "perturbed target is the first basis vector")
    print("reversed" if reverse else "forward", "quotient dimension, nonzero target coordinates:",
          dims[start], len(residue), flush=True)


def write_native_inputs(directory, words, field, coefficient, weights, *, alphabet_size=8, copies=4):
    # The C++ reducer reads field logarithms and visits leaves in lexicographic order.
    quartics = np.full(alphabet_size**4, field.n, dtype="<u4")
    repeated = alphabet_size - 1
    for i, word in enumerate(product(range(alphabet_size), repeat=4)):
        count = word.count(repeated)
        if count <= copies and len(set(word)-{repeated}) + count == 4:
            quartics[i] = field.log[ternary(coefficient(word))]
    field.sums[:field.n].astype("<u4").tofile(directory / "zech.bin")
    quartics.tofile(directory / "quartics.bin")
    weights.tofile(directory / "forward.bin")
    reversed_codes = path_codes(np.asarray(words, dtype=np.int8)[:, ::-1], alphabet_size)
    weights[np.argsort(reversed_codes)].tofile(directory / "reverse.bin")


def native_quartic_result(executable, directory, sizes, direction):
    run = subprocess.run([str(executable.resolve()), str(directory), direction, *map(str, sizes)],
                         check=True, stdout=subprocess.PIPE, text=True)
    result = tuple(map(int, run.stdout.split()))
    print(direction, "quartic dimension, states, maximum columns, nonzero target coordinates:",
          *result, flush=True)
    return result


def check_native_quartics(executable, words, sizes, field, coefficient, target, expected):
    weights = np.fromiter((field.log[ternary(target[w])] if w in target else field.n for w in words),
                          dtype="<u4", count=len(words))
    with TemporaryDirectory() as temp:
        write_native_inputs(Path(temp), words, field, coefficient, weights)
        for direction in ("forward", "reverse"):
            result = native_quartic_result(executable, temp, sizes, direction)
            dimension, width = expected
            states = 5*prod(size+1 for size in sizes)
            check(result == (dimension, states, width, 0), f"{direction} quartic quotient and power support")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--projection", choices=("2+2+2+1", "3+1+1+1+1", "2+2+1+1+1", "2+1+1+1+1+1"),
                        default="2+2+2+1")
    parser.add_argument("--quartic-reducer", type=Path, metavar="EXECUTABLE",
                        help="use the compiled reduce_cubic_eleven_suffixes for the quartic calculation")
    args = parser.parse_args()
    projection = args.projection
    if projection == "2+1+1+1+1+1":
        count, nonsingular, cubics, quartics = 831600, 670320, 1784160, 555240
        cubic_result = (63383, 63379)
        first = ((0, 2, 1, 7, 3, 7, 4, 7, 5, 7, 6), 4197068)
        quotients = [(None, (3910, 12543))]
    elif projection == "2+2+1+1+1":
        count, nonsingular, cubics, quartics = 415800, 335160, 926100, 295680
        cubic_result = (28893, 28890)
        first = ((0, 2, 1, 7, 3, 7, 4, 7, 5, 7, 6), 4197068)
        quotients = [(None, (756, 3632))]
    elif projection == "3+1+1+1+1":
        count, nonsingular, cubics, quartics = 277200, 223440, 645120, 213080
        cubic_result = (16961, 16957)
        first = ((0, 3, 1, 7, 2, 7, 4, 7, 5, 7, 6), 4494531)
        quotients = [(None, (0, 1886))]
    else:
        count, nonsingular, cubics, quartics = 207900, 167580, 480060, 157080
        cubic_result = (13176, 13175)
        first = ((0, 2, 1, 7, 3, 7, 4, 7, 5, 7, 6), 4197068)
        quotients = [(None, (114, 875)), (2, (77, 567))]
    sizes = tuple(map(int, projection.split("+")))
    chains = []
    offset = 0
    for size in sizes:
        chains.append(tuple(range(offset, offset+size)))
        offset += size
    chains.append((7,)*4)
    words = paths_with_chains(sizes)
    check(len(words) == len(set(words)) == count, "distinct paths in the projection")
    paths = nonsingular_paths(words, nonsingular)
    field = LogField()
    target = power_row(field, paths, verify_full_orbits=projection == "2+1+1+1+1+1")
    print("nonzero raw coefficients:", len(target), flush=True)
    model, coefficient = projection_model()
    check_cubic_remainder(words, target, model, cubics, cubic_result, first)
    # The sorted internal interval identifies exactly one representative of each row.
    ordered = sum(a <= b <= c <= d for path in words
                  for a, b, c, d in zip(path, path[1:], path[2:], path[3:]))
    check(ordered == quartics, "number of quartic interval rows")
    for q_limit, expected in quotients:
        if q_limit is None and args.quartic_reducer:
            check_native_quartics(args.quartic_reducer, words, sizes, field, coefficient, target, expected)
            continue
        for reverse in (False, True):
            check_projection(chains, model, coefficient, target, reverse, q_limit, expected)


if __name__ == "__main__":
    main()
