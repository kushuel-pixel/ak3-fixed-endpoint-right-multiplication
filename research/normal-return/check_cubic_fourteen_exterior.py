"""Project the fourteen-root test to the exterior algebra and evaluate the group words."""
from itertools import combinations, permutations

import numpy as np

from check_cubic_five_root_gaps import chain_matrices
from check_cubic_four_root_paths import POWER
from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import check
from check_cubic_nine_root_full import GroupWords, LogField, ternary


def splits(subsets, size):
    """All ordered two-piece decompositions and their exterior multiplication signs."""
    size_bits = 1 << np.arange(size, dtype=np.int32)
    selectors = (np.arange(1, (1 << size)-1, dtype=np.int32)[:, None] & size_bits) != 0
    bits = np.array([[1 << i for i in s] for s in subsets], dtype=np.int32)
    masks = bits.sum(axis=1, dtype=np.int32)
    left = bits @ selectors.T.astype(np.int32)
    right = masks[:, None] ^ left
    # Each right letter preceding a left letter in the sorted union induces one swap.
    inversions = np.sum(selectors * np.cumsum(~selectors, axis=1), axis=1)
    return masks, left, right, np.where(inversions % 2, LogField.n//2, 0).astype(np.int32)


def sum_rows(field, terms):
    if terms.shape[1] == 0:
        return np.full(terms.shape[0], field.n, np.int32)
    while terms.shape[1] > 1:
        pairs = terms.shape[1]//2
        result = field.add(terms[:, :pairs], terms[:, pairs:2*pairs])
        if terms.shape[1] % 2:
            result[:, 0] = field.add(result[:, 0], terms[:, -1])
        terms = result
    return terms[:, 0]


def verify_projection(field, roots, model):
    n, count = field.n, 1 << len(roots)
    beta = np.zeros(count, dtype=np.int32)
    root_logs = [int(field.log[ternary(t)]) for t in roots]
    for subset in range(1, count):
        bit = subset & -subset
        beta[subset] = (beta[subset ^ bit] + root_logs[bit.bit_length()-1]) % n
    words = GroupWords()
    factors = {w: (beta.astype(np.int64)*w % n).astype(np.int32) for w in set(words.weight)}
    # Derivative in the new coefficient of y with smaller subsets fixed.
    linear = [np.full(count, n, np.int32), np.zeros(count, np.int32)]
    for node, (a, b) in enumerate(words.ops, 2):
        twist = factors[words.weight[a]]
        if b is None:
            value = field.scale(linear[a], (n//2-twist) % n)
        else:
            value = field.add(linear[a], field.scale(linear[b], twist))
        linear.append(value)
        if node == words.middle:
            break
    slopes = linear[words.middle]
    values = np.full((len(words.weight), count), n, np.int32)
    for degree in range(1, len(roots)+1):
        chosen = list(combinations(range(len(roots)), degree))
        masks, left, right, sign = splits(chosen, degree)
        free = degree == 1
        check(np.all(slopes[masks] == n) if free else np.all(slopes[masks] != n), "middle slopes")
        # Every split here has two nonempty parts, both computed in earlier degrees.
        biases = []
        for node, (a, b) in enumerate(words.ops, 2):
            factors_a = factors[words.weight[a]]
            second = node if b is None else b
            term = field.multiply(values[a, left], values[second, right])
            term = field.scale(term, field.wrap(factors_a[right]+sign))
            biases.append(sum_rows(field, term))
        # First read Tv with the new y coefficient zero, then solve and replay.
        for iteration in range(2):
            for node, ((a, b), bias) in enumerate(zip(words.ops, biases), 2):
                twist = factors[words.weight[a]][masks]
                if b is None:
                    value = field.scale(field.add(values[a, masks], bias), (n//2-twist) % n)
                else:
                    value = field.add(field.add(values[a, masks], field.scale(values[b, masks], twist)), bias)
                values[node, masks] = value
            if iteration == 0:
                values[1, masks] = 0 if free else field.scale(values[words.middle, masks], (n//2-slopes[masks]) % n)
        check(np.all(values[words.middle, masks] == n) and np.all(values[words.cube, masks] == n), "relations")
        if degree < len(roots):
            check(np.all(values[[words.r_power, words.e_power]][:, masks] == n), "proper intervals")
        print("verified exterior coefficients at degree", degree, "on", len(masks), "subsets", flush=True)
    # Compare grouped coefficients with individually solved triangles, including signs.
    for subset in ((0, 1), (1, 5, 9), (0, 4, 8, 13)):
        chosen = [roots[i] for i in subset]
        signed = model.zero
        for path in permutations(range(len(chosen))):
            _, y, *_ = chain_matrices(model, chosen, path)
            inversions = sum(i > j for k, i in enumerate(path) for j in path[k+1:])
            signed += -y[0, -1] if inversions % 2 else y[0, -1]
        mask = sum(1 << i for i in subset)
        check(ternary(signed) == field.exp[values[1, mask]], "signed sum of ordinary path coefficients")
    top = [int(field.exp[values[i, -1]]) for i in (words.r_power, words.e_power)]
    check(top == [0, 0], "both central powers are the identity in the exterior quotient")
    print("fourteen-root alternating top coefficients of r^N and e^N:", top)


def verify_shuffle(model, roots):
    """Read one shuffle identity of the degree-fourteen Lie components before quotienting."""
    sums = [model.zero, model.zero]
    last = len(roots)-1
    for cut in range(last+1):
        path = tuple(range(cut))+(last,)+tuple(range(cut, last))
        _, _, _, _, r, e, _ = chain_matrices(model, roots, path)
        for i, word in enumerate((r, e)):
            sums[i] += POWER(word, LogField.n)[0, last+1]
    check(sums == [model.zero, model.zero], "one letter shuffled into a fixed thirteen-letter word")
    print("raw central powers each sum to zero on the fourteen shuffles")


if __name__ == "__main__":
    _, model, roots, *_ = prior()
    verify_projection(LogField(), roots[:14], model)
    verify_shuffle(model, roots[:14])
