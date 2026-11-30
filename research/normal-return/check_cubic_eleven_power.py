"""Evaluate the central power difference on the 2+2+2+1 projection."""
import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx

from check_cubic_eleven_projections import (cubic_pivots, interval_rows, paths_with_chains,
                                            projection_model, projection_roots)
from check_cubic_eleven_suffixes import suffix_reduction
from check_cubic_mixed_triples import F14, check
from check_cubic_nine_root_full import LogField, coefficients, path_codes, ternary
from check_cubic_thirty_three import middle_triangle
from check_cubic_thirty_three_octets import add_to


CHAINS = ((0, 1), (2, 3), (4, 5), (6,), (7,)*4)
START = (0,)*len(CHAINS)


def nonsingular_paths(words):
    full = np.array(words, dtype=np.int8)
    q = full == 7
    keep = ~np.any(q[:, :-2] & q[:, 1:-1] & q[:, 2:], axis=1)
    full = full[keep]
    check(len(full) == 167580, "paths surviving singleton cubic rows")
    levels = [np.empty((1, 0), dtype=np.int8)] + [None]*10 + [full]
    codes = path_codes(full, 8)
    for length in range(10, 0, -1):
        # Removing either end generates every contiguous subword.
        codes = np.union1d(codes//8, codes % (8**length))
        powers = 8**np.arange(length-1, -1, -1, dtype=np.int64)
        levels[length] = ((codes[:, None]//powers) % 8).astype(np.int8)
    return levels


def power_row(field, paths):
    model, roots = projection_roots()
    _, difference = coefficients(field, paths, model, roots, include_powers=True, verify_resonant_powers=True)
    # Compare with literal 12 by 12 matrices, including the published handoff example.
    example = (7, 0, 7, 1, 7, 2, 7, 3, 4, 5, 6)
    top = paths[-1]
    indices = np.flatnonzero(np.all(top == example, axis=1))
    check(len(indices) == 1, "known eleven-root path in the projection")
    check(field.exp[difference[indices[0]]] == 4310303, "published raw power difference")
    for index in np.linspace(0, len(top)-1, 9, dtype=int):
        x, y = middle_triangle(model, [roots[i] for i in top[index]])
        middle, _, _, r, e, _ = model.words(x, y)
        check(np.array_equal(middle, model.diag([model.one]*12)), "literal middle relation")
        raw = np.linalg.matrix_power(r, field.n) - np.linalg.matrix_power(e, field.n)
        check(field.exp[difference[index]] == ternary(raw[0, 11]), "literal power difference")
    check(np.all(difference != field.n), "all nonsingular raw coefficients are nonzero")
    ctx = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14))
    powers = 3**np.arange(14, dtype=np.int32)
    digits = (field.exp[difference, None]//powers) % 3
    return {tuple(word): ctx(d.tolist()) for word, d in zip(top.tolist(), digits)}


def check_cubic_remainder(words, target, model):
    pivots = cubic_pivots(interval_rows(words, 3))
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
    check((len(words)-len(pivots), len(nonzero)) == (13176, 13175), "cubic quotient and target support")
    first = nonzero[0]
    check(words[first] == (0, 2, 1, 7, 3, 7, 4, 7, 5, 7, 6) and ternary(row[first]) == 4197068,
          "first nonzero coefficient in the cubic normal form")
    print("cubic quotient, nonzero target coordinates:", 13176, len(nonzero), flush=True)


def reduce_target(model, dims, outgoing, prepend, target, reverse):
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

    return visit(START, ())


def unit_path(outgoing, prepend, model):
    # Each free column is the image of one outgoing letter times a free column
    # in its destination. Follow these columns down to an individual path.
    state, column = START, 0
    word = []
    while outgoing[state]:
        unit = {column: model.one}
        label, column = next((label, j) for label in outgoing[state]
                             for j, row in enumerate(prepend[state, label]) if row == unit)
        word.append(label)
        state = outgoing[state][label]
    check(column == 0, "terminal basis is the empty path")
    return tuple(word)


def check_projection(model, coefficient, target, reverse, q_limit):
    chains = tuple(chain[::-1] for chain in CHAINS) if reverse else CHAINS
    value = (lambda word: coefficient(word[::-1])) if reverse else coefficient
    dims, outgoing, prepend, width = suffix_reduction(chains, value, model, quintic_max_q=q_limit)
    expected = (114, 875) if q_limit is None else (77, 567)
    check((dims[START], width) == expected and len(dims) == 270, "suffix quotient and maximum width")
    residue = reduce_target(model, dims, outgoing, prepend, target, reverse)
    check(not residue, "power difference vanishes in the quotient")
    # Changing a single surviving coefficient by one must change the first coordinate by one.
    path = unit_path(outgoing, prepend, model)
    word = path[::-1] if reverse else path
    check(word in target, "unit path survived the q,q,q filter")
    changed = target.copy()
    changed[word] += model.one
    control = reduce_target(model, dims, outgoing, prepend, changed, reverse)
    check(control == {0: model.one}, "perturbed target is the first basis vector")
    print("reversed" if reverse else "forward", "quotient dimension, nonzero target coordinates:",
          dims[START], len(residue), flush=True)


def main():
    words = paths_with_chains((2, 2, 2, 1))
    check(len(words) == 207900, "size of the projection")
    paths = nonsingular_paths(words)
    target = power_row(LogField(), paths)
    print("nonzero raw coefficients:", len(target), flush=True)
    model, coefficient = projection_model()
    check_cubic_remainder(words, target, model)
    for q_limit in (None, 2):
        for reverse in (False, True):
            check_projection(model, coefficient, target, reverse, q_limit)


if __name__ == "__main__":
    main()
