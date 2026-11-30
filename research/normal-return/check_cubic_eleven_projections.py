"""Reduce projections of the eleven-root component with four copies of q."""
from functools import lru_cache
from itertools import accumulate, combinations, permutations, product
from math import prod

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx

from check_cubic_mixed_triples import F14, Paths, check
from check_cubic_nine_root_obstruction import sparse_pivots
from check_cubic_thirty_three import middle_triangle, normalized_paths
from check_cubic_thirty_three_octets import project_row


def paths_with_chains(lengths):
    # Consecutive t labels retain their order within each stated chain.
    check(sum(lengths) == 7 and min(lengths) >= 0, "partition of the seven t letters")
    cuts = set(accumulate(lengths))
    successors = [i for i in range(1, 7) if i not in cuts]
    orders = [p for p in permutations(range(7)) if all(p.index(i-1) < p.index(i) for i in successors)]
    paths = []
    for q_slots in combinations(range(11), 4):
        t_slots = [i for i in range(11) if i not in q_slots]
        for order in orders:
            word = [7]*11
            for slot, label in zip(t_slots, order):
                word[slot] = label
            paths.append(tuple(word))
    return sorted(paths)


def interval_rows(paths, length):
    groups = {}
    for col, p in enumerate(paths):
        for i in range(len(p)+1-length):
            w = p[i:i+length]
            key = (p[:i], tuple(sorted(w)), p[i+length:])
            groups.setdefault(key, []).append((col, w))
    return groups.values()


def cubic_pivots(rows):
    # All internal orderings have the same nonzero cubic coefficient.
    pivots = {}
    for group in sorted(rows, key=len):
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
    return pivots


def cubic_forms(paths):
    rows = interval_rows(paths, 3)
    pivots = cubic_pivots(rows)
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
    # Only nonzero coordinates of the cubic normal forms contribute.
    sparse = [{j: int(row[j]) for j in np.flatnonzero(row)} for row in forms]
    rows = []
    for group in interval_rows(paths, 4):
        terms = ((col, coefficient(word)) for col, word in group if sparse[col])
        row = project_row(terms, sparse, model.zero)
        if row:
            rows.append(row)
    return len(sparse_pivots(rows, width, model.zero))


def projection_roots():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14))
    model, t = Paths(field), field.gen()
    q = field([(1158831//3**i) % 3 for i in range(14)])
    roots = [t**(3**i) for i in range(0, 14, 2)]+[q]
    return model, roots


def projection_model(*, verify_quintics=False):
    model, roots = projection_roots()
    q = roots[-1]
    check([root**9 for root in roots] == roots[1:7]+[roots[0], q],
          "ninth powers rotate the seven t labels and fix q")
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
    def commutator_entry(word):
        # In the fifth band of (A-I)^3 each factor uses at most three letters.
        subpaths = (tuple(range(i, i+n)) for n in range(1, len(word)+1)
                    for i in range(len(word)+1-n))
        entries = normalized_paths(model, [roots[a] for a in word], subpaths, commutator=True)
        return list(entries)[-1][2]

    @lru_cache(None)
    def coefficient(word):
        if len(word) == 5:
            check(word.count(7) <= 2, "quintic coefficient avoids the singular q,q,q interval")
            check(prod((roots[i] for i in word), start=model.one) != model.one, "quintic forced by x")
            return sum((commutator_entry(word[:i])*commutator_entry(word[i:j])*commutator_entry(word[j:])
                        for i, j in combinations(range(1, 5), 2)), model.zero)
        check(len(word) == 4, "quartic coefficient")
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

    if verify_quintics:
        # Identify every singular middle slope that can enter a path for the
        # target power, including intervals longer than those in the relations.
        singular = []
        checked = 0
        for count in range(8):
            for labels in combinations(range(7), count):
                t_product = prod((roots[i] for i in labels), start=model.one)
                for qs in range(max(0, 2-count), 5):
                    ratio = t_product*q**qs
                    x = model.diag([ratio, model.one])
                    y = model.diag([ratio**6, model.one])
                    y[0, 1] = model.one
                    if model.words(x, y)[0][0, 1] == model.zero:
                        singular.append((labels, qs))
                    checked += 1
        check(checked == 631 and singular == [((), 3)], "only q,q,q has singular slope above length one")
        # A ninth power fixes q and rotates the seven t labels. Start with t_0
        # as the first non-q letter to check one word from every orbit.
        checked = 0
        for word in product(range(8), repeat=5):
            ts = [i for i in word if i != 7]
            if len(ts) < 3 or len(set(ts)) != len(ts) or ts[0] != 0:
                continue
            x, y = middle_triangle(model, [roots[i] for i in word])
            a = model.words(x, y)[1]
            check(coefficient(word) == (a @ a @ a)[0, 5], "quintic coefficient against a literal matrix")
            checked += 1
        check(checked == 1260, "all quintic Frobenius representatives with at most two q's")
        print("quintic matrix controls:", checked, flush=True)
    return model, coefficient


def main():
    model, coefficient = projection_model()
    cases = [((7, 0), 330, 0), ((6, 1), 2310, 14), ((5, 2), 6930, 132),
             ((4, 3), 11550, 352), ((5, 1, 1), 13860, 287), ((4, 2, 1), 34650, 1300),
             ((3, 3, 1), 46200, 2081), ((4, 1, 1, 1), 69300, 2841), ((3, 2, 2), 69300, 3534)]
    for chains, count, cubic_dim in cases:
        paths = paths_with_chains(chains)
        check(len(paths) == len(set(paths)) == count, "distinct paths in the projection")
        forms = cubic_forms(paths)
        check(forms.shape == (count, cubic_dim), "cubic quotient dimension")
        rank = quartic_rank(paths, forms, coefficient, model)
        check(rank == cubic_dim, "quartic rows span the remainder")
        print("t chains", *chains, "paths", count,
              "dimensions after cubic and quartic rows", cubic_dim, cubic_dim-rank, flush=True)


if __name__ == "__main__":
    main()
