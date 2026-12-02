"""Evaluate the third eleven-root orbit on a specified chain projection."""

import argparse
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path

from flint import fmpz_mod_poly_ctx, fq_default_ctx
import numpy as np

from check_cubic_eleven_power import nonsingular_mask, nonsingular_paths, reduce_target, write_native_inputs
from check_cubic_eleven_projections import interval_rows
from check_cubic_eleven_suffixes import suffix_reduction
from check_cubic_mixed_triples import F14, Paths, check
from check_cubic_nine_root_full import LogField, coefficients, path_codes, ternary
from check_cubic_nine_root_obstruction import sparse_pivots
from check_cubic_thirty_three import middle_triangle, normalized_paths


# Ordered by their appearances in the handoff path, with t_13 last.
ROOT_LABELS = (2, 4, 6, 14, 8, 15, 10, 12, 13)
EXPECTED_PATH = (8, 0, 8, 1, 8, 2, 3, 4, 5, 6, 7)
EXPECTED_RAW = 1821553


def third_model():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14))
    model, t = Paths(field), field.gen()
    q = field([(1158831 // 3**i) % 3 for i in range(14)])
    roots = [t**(3**i) for i in range(14)] + [q, q**3]
    return field, model, [roots[i] for i in ROOT_LABELS]


def shuffles(chains):
    """Stream the flattened paths in lexicographic order."""
    positions = [0] * len(chains)
    path = []
    end = sum(map(len, chains))

    def visit():
        if len(path) == end:
            yield from path
            return
        for i, chain in enumerate(chains):
            position = positions[i]
            if position < len(chain):
                positions[i] += 1
                path.append(chain[position])
                yield from visit()
                path.pop()
                positions[i] -= 1

    return visit()


def paths_for(sizes):
    check(sum(sizes) == 8 and min(sizes) > 0, "positive chain sizes summing to eight")
    chains = []
    start = 0
    for size in sizes:
        chains.append(tuple(range(start, start + size)))
        start += size
    chains.append((8, 8, 8))
    count = factorial(11) // prod(factorial(n) for n in (*sizes, 3))
    words = np.fromiter(shuffles(chains), dtype=np.int8, count=11*count).reshape(-1, 11)
    check(np.all(np.diff(path_codes(words, 9)) > 0), "distinct lexicographically sorted paths")
    return tuple(chains), words


def interval_coefficient(model, roots):
    @cache
    def entry(word):
        subpaths = (tuple(range(i, i + n)) for n in range(1, len(word) + 1)
                    for i in range(len(word) + 1 - n))
        return list(normalized_paths(model, [roots[i] for i in word], subpaths, commutator=True))[-1][2]

    @cache
    def coefficient(word):
        check(len(word) in (4, 5), "length-four or length-five interval coefficient")
        # A contiguous triple of t_13 is already a cubic monomial relation.
        if any(word[i:i + 3] == (8, 8, 8) for i in range(len(word) - 2)):
            return model.zero
        return sum((entry(word[:i]) * entry(word[i:j]) * entry(word[j:])
                    for i, j in combinations(range(1, len(word)), 2)), model.zero)

    return coefficient


def power_row(field, model, roots, words, batch_size, *, literal_powers=False):
    weight = np.full(len(words), field.n, dtype="<u4")
    for start in range(0, len(words), batch_size):
        chunk = words[start:start + batch_size]
        keep = nonsingular_mask(chunk, 9)
        if not np.any(keep):
            continue
        levels = nonsingular_paths(chunk, np.count_nonzero(keep), alphabet_size=9)
        _, difference = coefficients(field, levels, model, roots, include_powers=True,
                                     verify_resonant_powers=literal_powers, recurrence_only=not literal_powers)
        weight[start + np.flatnonzero(keep)] = difference
    return weight


def check_literal_samples(model, roots, words, weight, field, coefficient):
    (known,) = np.flatnonzero(np.all(words == EXPECTED_PATH, axis=1))
    check(field.exp[weight[known]] == EXPECTED_RAW, "published third-orbit raw difference")
    valid = np.flatnonzero(nonsingular_mask(words, 9))
    intervals = {4: set(), 5: set()}
    indices = valid[np.linspace(0, len(valid) - 1, 5, dtype=int)]
    for index in sorted({int(known), *map(int, indices)}):
        word = tuple(map(int, words[index]))
        x, y = middle_triangle(model, [roots[i] for i in word])
        middle, a, _, r, e, _ = model.words(x, y)
        check(np.array_equal(middle, model.diag([model.one] * 12)), "literal middle relation")
        raw = np.linalg.matrix_power(r, field.n) - np.linalg.matrix_power(e, field.n)
        check(field.exp[weight[index]] == ternary(raw[0, 11]), "literal matrix power difference")
        cube = a @ a @ a
        for length, segments in intervals.items():
            for i in range(12 - length):
                segment = word[i:i + length]
                check(coefficient(segment) == cube[i, i + length], "interval coefficient against the literal matrix")
                segments.add(segment)
    print("literal power rows, distinct quartic and quintic controls:",
          len(set(indices) | {known}), len(intervals[4]), len(intervals[5]), flush=True)


def write_quintics(directory, field, coefficient):
    values = np.full(9**5, field.n, dtype="<u4")
    for i, word in enumerate(product(range(9), repeat=5)):
        count = word.count(8)
        if count <= 3 and len(set(word) - {8}) + count == 5:
            values[i] = field.log[ternary(coefficient(word))]
    values.tofile(directory / "quintics.bin")


def field_target(context, words, weight, field):
    return {tuple(map(int, word)): context([(int(field.exp[w]) // 3**i) % 3 for i in range(14)])
            for word, w in zip(words, weight, strict=True) if w != field.n}


def direct_test(words, coefficient, target, model, lengths):
    rows = []
    for length in lengths:
        for terms in interval_rows(words, length):
            row = {col: model.one if length == 3 else coefficient(word) for col, word in terms}
            rows.append({col: value for col, value in row.items() if value != model.zero})
    pivots = sparse_pivots(rows, len(words), model.zero)
    residue = [target.get(word, model.zero) for word in words]
    for col in sorted(pivots):
        scale = residue[col]
        if scale != model.zero:
            for j, value in pivots[col].items():
                residue[j] -= scale * value
    return len(words) - len(pivots), sum(value != model.zero for value in residue)


def check_python(chains, words, coefficient, target, model):
    cubic = direct_test(words, coefficient, target, model, (3,))
    direct = direct_test(words, coefficient, target, model, (3, 4))
    print("direct cubic: dimension, nonzero coordinates:", *cubic, flush=True)
    print("direct quartic: dimension, nonzero coordinates:", *direct, flush=True)
    start = (0,) * len(chains)
    for reverse in (False, True):
        ordered = tuple(chain[::-1] for chain in chains) if reverse else chains
        value = (lambda word: coefficient(word[::-1])) if reverse else coefficient
        dims, outgoing, prepend, largest = suffix_reduction(ordered, value, model)
        residue = reduce_target(start, model, dims, outgoing, prepend, target, reverse)
        result = dims[start], len(dims), largest, len(residue)
        check((result[0], bool(result[3])) == (direct[0], bool(direct[1])), "suffix and direct result agree")
        print("reverse" if reverse else "forward", "quartic: dimension, states, max columns, support:",
              *result, flush=True)
    return direct


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="destination for reducer inputs")
    parser.add_argument("--chains", nargs="+", type=int, default=(6, 2), metavar="SIZE")
    parser.add_argument("--batch-size", type=int, default=50000)
    parser.add_argument("--literal-powers", action="store_true", help="also evaluate the power words directly")
    parser.add_argument("--python-check", action="store_true", help="also use direct and two-sided Python elimination")
    args = parser.parse_args()
    check(args.batch_size > 0, "positive batch size")
    chains, words = paths_for(args.chains)
    context, model, roots = third_model()
    field = LogField()
    coefficient = interval_coefficient(model, roots)
    weights = power_row(field, model, roots, words, args.batch_size, literal_powers=args.literal_powers)
    print("paths, nonsingular:", len(words), np.count_nonzero(nonsingular_mask(words, 9)), flush=True)
    check_literal_samples(model, roots, words, weights, field, coefficient)
    if args.python_check:
        target = field_target(context, words, weights, field)
        check_python(chains, [tuple(map(int, word)) for word in words], coefficient, target, model)
    args.directory.mkdir(parents=True, exist_ok=True)
    write_native_inputs(args.directory, words, field, coefficient, weights, alphabet_size=9, copies=3)
    write_quintics(args.directory, field, coefficient)


if __name__ == "__main__":
    main()
