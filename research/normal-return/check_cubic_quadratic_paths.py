"""Check the truncated two-generator algebra for the quadratic roots, using literal triangular matrices."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_mat

from check_cubic_mixed_triples import F14, Paths, check
from check_cubic_nine_root_full import ternary
from check_cubic_thirty_three import middle_triangle


DEGREE = 9
HILBERT = (1, 2, 4, 4, 5, 4, 4, 2, 1, 0)


def coefficients(model, q, words):
    # Set the weight-1 and weight-3 parts of Y-I equal to the two free letters.
    # Solve the other six projections of Tv=1, in increasing word length.
    slopes = {}
    for weight in range(8):
        x = model.diag([q**weight, model.one])
        u = model.diag([model.one]*2)
        u[0, 1] = model.one
        slopes[weight] = model.words(x, u @ np.linalg.matrix_power(x, 6))[0][0, 1]
    check([w for w in slopes if slopes[w] == model.zero] == [1, 3], "two free weights")

    edges = {}
    relations = [{}, {}, {}]
    endpoints = [{}, {}, {}, {}]
    for word in words[1:]:
        n = len(word)
        weight = sum(word) % 8
        diagonal = [q**(sum(word[i:]) % 8) for i in range(n+1)]
        x = model.diag(diagonal)
        x6 = model.diag([s**6 for s in diagonal])
        u = model.diag([model.one]*(n+1))
        for k in range(1, n):
            for i in range(n-k+1):
                u[i, i+k] = edges[word[i:i+k]]
        if weight in (1, 3):
            edge = model.one if n == 1 else model.zero
        else:
            bias = model.words(x, u @ x6)[0][0, n]
            edge = -bias/slopes[weight]
        edges[word] = u[0, n] = edge
        y = u @ x6
        middle, a, _, r, e, _ = model.words(x, y)
        cube = a @ a @ a
        # Each word ends at diagonal value 1, so its top entry is normalized.
        for table, matrix in zip(relations, (middle, cube @ x-x @ cube, cube @ y-y @ cube)):
            table[word] = ternary(matrix[0, n])
        targets = (np.linalg.matrix_power(r, 8), np.linalg.matrix_power(e, 8),
                   np.linalg.matrix_power(y, 4), r-e)
        for table, matrix in zip(endpoints, targets):
            table[word] = ternary(matrix[0, n])
        check(weight in (1, 3) or middle[0, n] == model.zero, "solved middle entry")
    return relations, endpoints


def ranks(words, relations, endpoints, q_times):
    # A conjugation by x scales each word by q^weight. The eight projections of
    # the three relations therefore generate the x-stable two-sided ideal.
    # Generate all left and right monomial multiples before taking ranks.
    by_weight = [[w for w in words if sum(w) % 8 == s] for s in range(8)]
    indices = {w: i for block in by_weight for i, w in enumerate(block)}
    blocks = [[] for _ in range(8)]
    for relation in relations:
        for block in by_weight:
            terms = [(w, relation[w]) for w in block if relation.get(w)]
            if not terms:
                continue
            shortest = min(len(w) for w, _ in terms)
            for outside in words:
                if len(outside)+shortest > DEGREE:
                    break
                weight = (sum(terms[0][0])+sum(outside)) % 8
                for cut in range(len(outside)+1):
                    row = np.zeros(len(by_weight[weight]), dtype=np.uint8)
                    for w, value in terms:
                        if len(outside)+len(w) <= DEGREE:
                            row[indices[outside[:cut]+w+outside[cut:]]] = value
                    blocks[weight].append(row)

    def rank(rows, width):
        if not len(rows) or not width:
            return 0
        # Each K-row and its q multiple give two F_3 rows in the (1,q) basis.
        entries = np.vstack((rows, q_times[rows]))
        digits = np.hstack((entries % 3, entries // 3))
        base_rank = nmod_mat(digits.tolist(), 3).rank()
        check(base_rank % 2 == 0, "rank after restricting scalars")
        return base_rank//2

    codim = [0]*(DEGREE+1)
    for block, generators in zip(by_weight, blocks):
        rows = np.array(generators, dtype=np.uint8)
        final_rank = rank(rows, len(block))
        for degree in range(DEGREE+1):
            width = sum(len(w) <= degree for w in block)
            codim[degree] += width-rank(rows[:, :width], width)
        # All four differences have zero constant term. The ideal need not be
        # homogeneous by length or by the separate letter counts.
        targets = [[p.get(w, 0) for w in block] for p in endpoints]
        check(rank(np.vstack((rows, targets)).astype(np.uint8), len(block)) == final_rank,
              "r^8-I, e^8-I, y^4-I and (r-e)x^-1 belong to the ideal")
    return [codim[0]]+[b-a for a, b in zip(codim, codim[1:])]


def short_mixed_orbits():
    # A degree-31 product in the old field must be +1 or -1. After cyclic
    # ternary carries, their smallest positive digit sums are 62 and 31.
    def digit_sum(n):
        return 0 if n == 0 else n % 3+digit_sum(n//3)

    m = 3**31-1
    check((digit_sum(m), digit_sum(m//2)) == (62, 31), "degree-31 sign lengths")
    order = (3**14-1)//4
    check(gcd(order, 8) == 2 and
          [digit_sum(j*order//2) for j in range(1, 9)] == [7, 14, 7, 14, 21, 14, 21, 28],
          "degree-14 sign lengths and common subgroup")
    # Through length 11 a mixed product must contain 7 or 9 degree-14
    # letters with product -1. Enumerate these multisets independently.
    roots = [3**i for i in range(14)]
    representatives = set()
    for count in (7, 9):
        for ts in combinations_with_replacement(range(14), count):
            if sum(roots[i] for i in ts) % order != order//2:
                continue
            for size in range(2, 12-count):
                for bs in range(size+1):
                    if (size+2*bs) % 8 != 4:
                        continue
                    orbit = [(tuple(sorted((i+k) % 14 for i in ts)), bs if k % 2 == 0 else size-bs)
                             for k in range(14)]
                    representatives.add((size+count, size, min(orbit)))
    counts = Counter((total, size) for total, size, _ in representatives)
    check(counts == {(9, 2): 1, (11, 2): 1, (11, 4): 2}, "all short mixed Frobenius orbits")
    for total, size, (ts, bs) in sorted(representatives):
        print("mixed product one, length", total, "t indices", ts, "q exponents", (1,)*(size-bs)+(3,)*bs)


def check_eleven_intervals(model, single_roots, repeated_root, copies):
    """Test every submultiset of length at least two in this eleven-letter orbit."""
    check(len(single_roots)+copies == 11, "eleven roots with one repeated label")
    for root in (*single_roots, repeated_root):
        x = model.diag([root, model.one])
        y = model.diag([root**6, model.one])
        y[0, 1] = model.one
        check(model.words(x, y)[1][0, 1] != model.zero, "nonzero first-band commutator")
    checked = 0
    for size in range(len(single_roots)+1):
        for chosen in combinations(single_roots, size):
            factor = prod(chosen, start=model.one)
            for count in range(max(0, 2-size), copies+1):
                ratio = factor*repeated_root**count
                check((ratio == model.one) == (size+count == 11), "only the whole orbit has product one")
                x = model.diag([ratio, model.one])
                y = model.diag([ratio**6, model.one])
                y[0, 1] = model.one
                slope = model.words(x, y)[0][0, 1]
                check((slope == model.zero) == (size == 0 and count == 3),
                      "only three copies of the repeated root have singular middle slope")
                checked += 1
    check(checked == {3: 1014, 4: 631}[copies], "all submultisets of length at least two")


def eleven_root_paths():
    # Interleave the repeated letters so the proper intervals of these three
    # paths have nonsingular middle slopes except at the singletons.
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14))
    model, t = Paths(field), field.gen()
    q = field([(1158831//3**i) % 3 for i in range(14)])
    check(q*q+q == model.one and q**4 == -model.one, "quadratic embedding")
    roots = [t**(3**i) for i in range(14)]+[q, q**3]
    paths = {
        (14, 0, 14, 2, 14, 4, 14, 6, 8, 10, 12): (2510207, 4662840, 4310303, 190867),
        (15, 0, 15, 2, 15, 4, 15, 6, 8, 10, 12): (4579450, 1243507, 3336051, 1442070),
        (13, 2, 13, 4, 13, 6, 14, 8, 15, 10, 12): (2436520, 676968, 1821553, 4421622),
    }
    for path, expected in paths.items():
        counts = Counter(path)
        repeated, copies = counts.most_common(1)[0]
        check_eleven_intervals(model, [roots[i] for i in counts if counts[i] == 1], roots[repeated], copies)
        x, y = middle_triangle(model, [roots[i] for i in path])
        middle, a, _, r, e, _ = model.words(x, y)
        identity = model.diag([model.one]*12)
        check(np.array_equal(middle, identity), "direct eleven-root middle relation")
        rp, ep = (np.linalg.matrix_power(v, 3**14-1)-identity for v in (r, e))
        check(all(v[i, j] == model.zero for v in (rp, ep) for i in range(12) for j in range(12)
                  if (i, j) != (0, 11)), "both powers supported at the top")
        cube = a @ a @ a
        result = tuple(map(ternary, (rp[0, 11], ep[0, 11], (rp-ep)[0, 11], (cube @ x-x @ cube)[0, 3])))
        check(result == expected, "raw difference and violated cube relation")
        print("eleven-root path", path, "raw powers, difference and cube relation:", *result)


def main():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)([2, 1, 1]))
    model, q = Paths(field), field.gen()
    check(q**4 == -model.one and q**8 == model.one, "order eight")
    words = [w for k in range(DEGREE+1) for w in product((1, 3), repeat=k)]
    relations, endpoints = coefficients(model, q, words)
    rp, ep, y4, difference = endpoints
    first = [w for w in words if len(w) == 4 and sum(w) % 8 == 0]
    check(len(first) == 6 and all(rp[w] == ep[w] == 0 for w in first),
          "all six first product-one paths")
    check(any(y4.values()) and any(difference.values()), "nonzero raw y^4-I and r-e")
    raw = [sum(rp[w] != ep[w] for w in words if len(w) == k)
           for k in range(1, DEGREE+1)]
    check(raw == [0]*7+[62, 194], "raw differences by length")
    q_times = np.array([ternary(q*field([i % 3, i//3])) for i in range(9)], dtype=np.uint8)
    dimensions = ranks(words, relations, endpoints, q_times)
    check(tuple(dimensions) == HILBERT, "dimensions of the successive powers of the augmentation ideal")
    print("graded dimensions:", *dimensions)
    print("quotient dimension:", sum(dimensions), "degree nine:", dimensions[-1])
    print("raw differences at lengths eight and nine:", *raw[7:])
    print("y^4 = 1, r = e and r^8 = e^8 = 1 after the three relations of Q")
    short_mixed_orbits()
    eleven_root_paths()


if __name__ == "__main__":
    main()
