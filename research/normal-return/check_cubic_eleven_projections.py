"""Reduce four projections of the eleven-root component with four copies of q."""
from functools import lru_cache
from itertools import combinations
from math import prod

import numpy as np

from check_cubic_four_root_paths import remainder
from check_cubic_mixed_triples import F14, Paths, check
from check_cubic_thirty_three import normalized_paths
from flint import fmpz_mod_poly_ctx, fq_default_ctx


def paths_with_two_chains(first):
    # Within the t letters keep 0,...,first-1 and first,...,6 in their
    # respective orders. Label 7 is the repeated quadratic letter.
    paths = []
    for q_slots in combinations(range(11), 4):
        t_slots = [i for i in range(11) if i not in q_slots]
        for second_slots in combinations(t_slots, 7-first):
            left, right = iter(range(first)), iter(range(first, 7))
            paths.append(tuple(7 if i in q_slots else next(right) if i in second_slots else next(left)
                               for i in range(11)))
    return sorted(paths)


def interval_rows(paths, length):
    groups = {}
    for col, p in enumerate(paths):
        for i in range(12-length):
            w = p[i:i+length]
            key = (p[:i], tuple(sorted(w)), p[i+length:])
            groups.setdefault(key, []).append((col, w))
    return groups.values()


def cubic_forms(paths):
    # All internal orderings have the same nonzero cubic coefficient. Eliminate
    # their sums over F_3, then express every path in the remaining coordinates.
    rows = sorted(interval_rows(paths, 3), key=len)
    pivots = {}
    for group in rows:
        row = {col: 1 for col, _ in group}
        while row:
            i = min(row)
            scale = row[i]
            if i not in pivots:
                pivots[i] = {j: scale*v % 3 for j, v in row.items()}
                break
            for j, v in pivots[i].items():
                value = (row.get(j, 0)-scale*v) % 3
                if value:
                    row[j] = value
                else:
                    row.pop(j, None)
    free = sorted(set(range(len(paths)))-pivots.keys())
    forms = np.zeros((len(paths), len(free)), dtype=np.int16)
    for j, i in enumerate(free):
        forms[i, j] = 1
    for i in sorted(pivots, reverse=True):
        for j, scale in pivots[i].items():
            if j > i:
                forms[i] = (forms[i]-scale*forms[j]) % 3
    for group in rows:
        check(not np.any(forms[[col for col, _ in group]].sum(axis=0) % 3), "every cubic row vanishes")
    return forms


def quartic_rank(paths, forms, coefficient, model):
    width = forms.shape[1]
    if width == 0:
        return 0
    sparse = [[(j, int(row[j])) for j in np.flatnonzero(row)] for row in forms]
    pivots = []
    for group in interval_rows(paths, 4):
        row = [model.zero]*width
        for col, word in group:
            if sparse[col]:
                value = coefficient(word)
                for j, scale in sparse[col]:
                    row[j] += scale*value
        row = remainder(row, pivots, model.zero)
        pivot = next((j for j, v in enumerate(row) if v != model.zero), None)
        if pivot is not None:
            pivots.append((pivot, [v/row[pivot] for v in row]))
            pivots.sort(key=lambda item: item[0])
            if len(pivots) == width:
                break
    return len(pivots)


def main():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14))
    model, t = Paths(field), field.gen()
    q = field([(1158831//3**i) % 3 for i in range(14)])
    roots = [t**(3**i) for i in range(0, 14, 2)]+[q]
    for root in roots:
        x = model.diag([root, model.one])
        y = model.diag([root**6, model.one])
        y[0, 1] = model.one
        check(model.words(x, y)[1][0, 1] != model.zero, "nonzero first-band commutator")
    for length in (3, 4):
        for count in range(length+1):
            for group in combinations(roots[:7], count):
                check(prod(group, start=q**(length-count)) != model.one, "cube forced by x")

    @lru_cache(None)
    def second_edge(a, b):
        paths = ((0,), (1,), (0, 1))
        return list(normalized_paths(model, [roots[a], roots[b]], paths))[-1][1]

    @lru_cache(None)
    def coefficient(word):
        rs = [roots[i] for i in word]
        diag = [prod(rs[i:], start=model.one) for i in range(5)]
        u = model.diag([model.one]*5)
        for i in range(4):
            u[i, i+1] = model.one
        for i in range(3):
            u[i, i+2] = second_edge(*word[i:i+2])
        # (A-I)^3 in degree four uses only first and second bands of A-I.
        a = model.words(model.diag(diag), u @ model.diag([s**6 for s in diag]))[1]
        return (a @ a @ a)[0, 4]

    for first, count, cubic_dim in ((7, 330, 0), (6, 2310, 14), (5, 6930, 132), (4, 11550, 352)):
        paths = paths_with_two_chains(first)
        forms = cubic_forms(paths)
        check(forms.shape == (count, cubic_dim), "cubic quotient dimension")
        rank = quartic_rank(paths, forms, coefficient, model)
        check(rank == cubic_dim, "quartic rows span the remainder")
        print("t chains", first, 7-first, "paths", count,
              "dimensions after cubic and quartic rows", cubic_dim, cubic_dim-rank, flush=True)


if __name__ == "__main__":
    main()
