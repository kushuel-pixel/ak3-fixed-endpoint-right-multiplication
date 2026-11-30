"""Locate the next product-one orbit and evaluate its first raw path."""
from collections import Counter
from itertools import combinations
from math import comb, prod

import numpy as np
from flint import fmpz, nmod_poly

from check_cubic_four_root_paths import POWER
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import F14, F31, Paths, check, compositum
from check_cubic_nine_root_full import GroupWords, ternary


def middle_slope(words):
    # Laurent coefficients of the linear response of Tv to the normalized y entry.
    linear = [{}, {0: 1}]
    for node, (a, b) in enumerate(words.ops, 2):
        shift = words.weight[a]
        if b is None:
            row = {i-shift: -c for i, c in linear[a].items()}
        else:
            row = Counter(linear[a])
            for i, c in linear[b].items():
                row[i+shift] += c
        linear.append({i: c % 3 for i, c in row.items() if c % 3})
        if node == words.middle:
            break
    row = linear[-1]
    low = min(row)
    poly = nmod_poly([row.get(i, 0) for i in range(low, max(row)+1)], 3)
    check(low == -35 and poly == 2*nmod_poly([2, 1, 1], 3)*nmod_poly(F14, 3)*nmod_poly(F31, 3),
          "all zeros of the middle slope")
    return low, [int(c) for c in poly]


def middle_triangle(model, roots):
    words = GroupWords()
    low, polynomial = middle_slope(words)
    # Store only nodes needed for Tv. Each subpath is normalized to x_end=1.
    ops = words.ops[:words.middle-1]
    size = len(roots)+1
    ratios = {(i, j): prod(roots[i:j], start=model.one) for i in range(size) for j in range(i+1, size)}
    twists = {w: {p: v**w for p, v in ratios.items()} for w in set(words.weight[:len(ops)+2])}
    tables = {}
    u = model.diag([model.one]*size)
    for length in range(1, size):
        for i in range(size-length):
            j = i+length
            ratio = ratios[i, j]
            slope = model.zero
            for digit in reversed(polynomial):
                slope = slope*ratio + digit
            slope *= ratio**low
            check((slope == model.zero) == (length == 1), "slope on this chain")
            values = [model.zero, model.zero]
            biases = []
            for node, (a, b) in enumerate(ops, 2):
                twist = twists[words.weight[a]]
                second = node if b is None else b
                bias = sum((tables[i, k][a]*twist[k, j]*tables[k, j][second] for k in range(i+1, j)), model.zero)
                biases.append(bias)
                values.append(-(values[a]+bias)/twist[i, j] if b is None
                              else values[a]+twist[i, j]*values[b]+bias)
            values[1] = model.one if length == 1 else -values[words.middle]/slope
            u[i, j] = values[1]
            for node, ((a, b), bias) in enumerate(zip(ops, biases), 2):
                twist = twists[words.weight[a]][i, j]
                values[node] = -(values[a]+bias)/twist if b is None else values[a]+twist*values[b]+bias
            check(values[words.middle] == model.zero, "solved normalized middle relation")
            tables[i, j] = values
    diagonal = [prod(roots[i:], start=model.one) for i in range(size)]
    return model.diag(diagonal), u @ model.diag([v**6 for v in diagonal])


def main():
    _, old_model, old, *_ = prior()
    unit_subsets = [p for size in range(1, 17) for p in combinations(range(16), size)
                    if prod((old[i] for i in p), start=old_model.one) == old_model.one]
    check(unit_subsets == [tuple(range(i, 14, 2))+(14, 15) for i in (0, 1)] + [tuple(range(14))],
          "all previously treated product-one sets")
    check(all(r != -old_model.one for r in old), "no singleton of product -1")
    minus_pairs = [p for p in combinations(range(16), 2) if old[p[0]]*old[p[1]] == -old_model.one]
    check(minus_pairs == [(14, 15)], "only the quadratic pair has product -1")
    field, q, z = compositum([2, 1, 1], F31)
    model = Paths(field)
    order31 = 3**31-1
    check(q**4 == -model.one and z**order31 == model.one and
          all(z**(order31//int(p)) != model.one for p, _ in fmpz(order31).factor()), "root orders")
    roots = [z**(3**i) for i in range(31)] + [q, q**3]
    check(sum(3**i for i in range(31)) == order31//2 and z**(order31//2) == -model.one,
          "full degree-31 norm and maximal subset exponent")
    check(prod(roots, start=model.one) == model.one, "product-one orbit")
    x, y = middle_triangle(model, roots)
    middle, a, _, r, e, _ = model.words(x, y)
    identity = model.diag([model.one]*34)
    check(np.array_equal(middle, identity), "direct middle matrix")
    exponent = 4*order31
    rp, ep = POWER(r, exponent), POWER(e, exponent)
    for m in (rp, ep):
        check(all(m[i, j] == identity[i, j] for i in range(34) for j in range(i, 34)
                  if (i, j) != (0, 33)), "both powers supported at the top")
    cube = a @ a @ a
    raw = [ternary(v) for v in (rp[0, 33], ep[0, 33], (rp-ep)[0, 33], (cube @ x-x @ cube)[0, 3])]
    check(raw == [379757897022763615659141855557, 197218707570531661565371006483,
                  187792300510002198183863261425, 119109743217444956187580097252],
          "first raw thirty-three-root path in the q+z power basis")
    print("33-root raw powers, difference and first cube relation:", raw)
    print("octet orbits with fixed quadratic endpoint:", comb(31, 7)//31, "+", comb(31, 6)//31)


if __name__ == "__main__":
    main()
