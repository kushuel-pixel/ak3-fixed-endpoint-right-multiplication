"""Locate product-one sets among the 47 roots and evaluate the first raw 33-root path."""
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


def normalized_paths(model, roots, paths, *, commutator=False):
    """Read Y and either A or A^3 on subpaths supplied in increasing length."""
    words = GroupWords()
    ops = words.ops[:words.middle-1]
    low, polynomial = middle_slope(words)
    weights = [words.weight[a] for a, _ in ops]
    tables, twists, slopes = {}, {}, {}
    for path in paths:
        mask = sum(1 << i for i in path)
        if mask not in twists:
            ratio = prod((roots[i] for i in path), start=model.one)
            factors = {w: ratio**w for w in set(weights)}
            twist = [factors[w] for w in weights]
            linear = [model.zero, model.one]
            for (a, b), f in zip(ops, twist):
                linear.append(-linear[a]/f if b is None else linear[a]+f*linear[b])
            expected = model.zero
            for digit in reversed(polynomial):
                expected = expected*ratio + digit
            check(linear[words.middle] == expected*ratio**low and
                  (linear[words.middle] == model.zero) == (len(path) == 1), "middle slope")
            twists[mask], slopes[mask] = twist, linear
        splits = []
        suffix_mask = mask
        for k in range(1, len(path)):
            suffix_mask ^= 1 << path[k-1]
            splits.append((tables[path[:k]], tables[path[k:]], twists[suffix_mask]))
        values = [model.zero, model.zero]
        for node, ((a, b), twist) in enumerate(zip(ops, twists[mask]), 2):
            second = node if b is None else b
            bias = sum((left[a]*right_twist[node-2]*right[second] for left, right, right_twist in splits),
                       model.zero)
            values.append(-(values[a]+bias)/twist if b is None else values[a]+twist*values[b]+bias)
        slope = slopes[mask]
        edge = model.one if len(path) == 1 else -values[words.middle]/slope[words.middle]
        values = [v+c*edge for v, c in zip(values, slope)]
        check(values[words.middle] == model.zero, "solved normalized middle relation")
        tables[path] = values
        yield path, edge, values[words.commutator if commutator else words.cube]


def middle_triangle(model, roots):
    size = len(roots)+1
    u = model.diag([model.one]*size)
    paths = (tuple(range(i, i+length)) for length in range(1, size) for i in range(size-length))
    for path, edge, _ in normalized_paths(model, roots, paths):
        u[path[0], path[-1]+1] = edge
    diagonal = [prod(roots[i:], start=model.one) for i in range(size)]
    return model.diag(diagonal), u @ model.diag([v**6 for v in diagonal])


def main():
    _, old_model, old, *_ = prior()
    unit_subsets, minus_subsets = [], []
    for size in range(1, 17):
        for p in combinations(range(16), size):
            value = prod((old[i] for i in p), start=old_model.one)
            if value == old_model.one:
                unit_subsets.append(p)
            elif value == -old_model.one:
                minus_subsets.append(p)
    check(unit_subsets == [tuple(range(i, 14, 2))+(14, 15) for i in (0, 1)] + [tuple(range(14))],
          "all previously treated product-one sets")
    check(minus_subsets == [(14, 15), tuple(range(0, 14, 2)), tuple(range(1, 14, 2)), tuple(range(16))],
          "all subsets that give product one together with the full degree-31 orbit")
    print("product-one sizes containing degree-31 roots:", [31+len(p) for p in minus_subsets])
    # In a 38-root set the degree-31 contribution can belong to the old
    # field only for the empty or the full orbit, with signs +1 and -1.
    for parity in (0, 1):
        for size in range(8):
            for p in combinations(range(parity, 14, 2), size):
                value = prod((old[i] for i in p), start=old_model.one)
                check((value in old) == (size == 1) and -value not in old,
                      "old-field slope roots in a 38-root set")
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
