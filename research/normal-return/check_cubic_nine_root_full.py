"""Verify the explicit nine-root ideal identity on all 9! ordered paths."""
import argparse
from itertools import permutations
from pathlib import Path

import numpy as np

from check_cubic_mixed_quartets import prior
from check_cubic_mixed_triples import F14, HERE, check
from check_cubic_nine_root_obstruction import read_path


class LogField:
    """Logarithms to base t+2 in F_3[t]/(F14). N represents zero."""
    n = 3**14-1

    def __init__(self):
        n = self.n
        codes = np.arange(n+1, dtype=np.int32)
        # Permutation induced by multiplying an ordinary ternary code by t+2.
        leading = codes//3**13
        previous = 0
        jump = np.zeros_like(codes)
        for j, modulus_digit in enumerate(F14[:-1]):
            digit = (codes//3**j) % 3
            jump += ((previous+2*digit-leading*modulus_digit) % 3) * 3**j
            previous = digit
        self.exp = np.zeros_like(codes)
        self.exp[0] = 1
        width = 1
        while width < n:
            count = min(width, n-width)
            self.exp[width:width+count] = jump[self.exp[:count]]
            jump = jump[jump]
            width *= 2
        self.log = np.full_like(codes, n)
        self.log[self.exp[:n]] = codes[:n]
        check(np.array_equal(self.log[self.exp], codes), "primitive generator and both field encodings")
        values = self.exp[:n]
        zech = self.log[values + np.where(values % 3 == 2, -2, 1)]
        # For a,b nonzero, log(a+b)=log(a)+log(1+g^(log(b)-log(a))).
        self.sums = np.concatenate((zech, zech, zech[:1]))

    def wrap(self, v):
        return np.where(v >= self.n, v-self.n, v)

    def add(self, a, b):
        z = self.sums[(self.n+b)-a]
        return np.where(a == self.n, b, np.where(b == self.n, a,
                        np.where(z == self.n, self.n, self.wrap(a+z))))

    def scale(self, a, unit):
        return np.where(a == self.n, self.n, self.wrap(a+unit))

    def multiply(self, a, b):
        return np.where(b == self.n, self.n, self.scale(a, b))

    def negative(self, a):
        return self.scale(a, self.n//2)


def ternary(value):
    return sum(int(c)*3**i for i, c in enumerate(value.to_list()))


def ordered_paths(labels=9, max_degree=9):
    return [np.empty((1, 0), dtype=np.int8)] + [
        np.array(list(permutations(range(labels), k)), dtype=np.int8) for k in range(1, max_degree+1)]


def path_codes(paths, base=9):
    return paths @ (base**np.arange(paths.shape[1]-1, -1, -1, dtype=np.int64))


class GroupWords:
    """A normalized word is a unit upper triangular coefficient table times x^weight."""
    def __init__(self):
        self.ops = []
        self.weight = [1, 6]  # x and y
        x, y = 0, 1
        xi, yi = self.inverse(x), self.inverse(y)
        self.r = self.product(x, x, self.power(yi, 5), xi, self.power(y, 5))
        self.e = self.product(x, x, yi, xi, y)
        a = self.product(x, self.r, xi, self.inverse(self.r))
        self.commutator = a
        f = self.product(xi, self.power(y, 3), x, self.power(yi, 4))
        self.cube = self.power(a, 3)
        self.middle = self.product(f, self.power(self.r, 6), y, a, a, yi, a)
        self.r_power = self.power(self.r, LogField.n)
        self.e_power = self.power(self.e, LogField.n)

    def times(self, a, b):
        self.ops.append((a, b))
        self.weight.append(self.weight[a]+self.weight[b])
        return len(self.weight)-1

    def inverse(self, a):
        self.ops.append((a, None))
        self.weight.append(-self.weight[a])
        return len(self.weight)-1

    def product(self, a, *others):
        for b in others:
            a = self.times(a, b)
        return a

    def power(self, a, n):
        if n == 1:
            return a
        half = self.power(a, n//2)
        square = self.times(half, half)
        return self.times(square, a) if n % 2 else square


def coefficients(field, paths, model, chosen, *, include_powers, verify_resonant_powers=False,
                 recurrence_only=False):
    """Read the literal group words; solve each new band of y from the middle relation."""
    n = field.n
    max_degree = len(paths)-1
    # Lower bits identify distinct letters. The high digit counts copies of
    # the final letter, which can repeat in the eleven-root calculation.
    bits = 1 << np.arange(len(chosen), dtype=np.int32)
    masks_by_degree = [bits[p].sum(axis=1, dtype=np.int32) for p in paths]
    used = np.unique(np.concatenate(masks_by_degree[1:]))
    beta = np.zeros(int(used[-1])+1, dtype=np.int32)
    slopes = np.full_like(beta, n)
    for s in used:
        repeats, mask = divmod(int(s), int(bits[-1]))
        ratio = chosen[-1]**repeats
        for i, root in enumerate(chosen[:-1]):
            if mask & (1 << i):
                ratio *= root
        beta[s] = field.log[ternary(ratio)]
        x = model.diag([ratio, model.one])
        y = model.diag([ratio**6, model.one])
        y[0, 1] = model.one
        slopes[s] = field.log[ternary(model.words(x, y)[0][0, 1])]
        degree = mask.bit_count() + repeats
        check((slopes[s] == n) == (degree == 1), "middle slope")

    words = GroupWords()
    literal_powers = include_powers and not recurrence_only
    check(not recurrence_only or include_powers and not verify_resonant_powers,
          "recurrence-only mode computes the powers without also evaluating literal powers")
    operations = words.ops if literal_powers else words.ops[:words.middle-1]
    eigenvectors = {}
    if verify_resonant_powers or recurrence_only:
        check(include_powers, "resonant check requires both power words")
        eigenvectors = {(words.r, words.r_power): [None], (words.e, words.e_power): [None]}
    difference = None
    factors = {w: ((beta.astype(np.int64)*w) % n).astype(np.int32) for w in set(words.weight)}
    tables = [[]]
    cubes = [None]
    keys = [path_codes(p, len(chosen)) for p in paths]
    for degree in range(1, max_degree+1):
        p = paths[degree]
        masks = masks_by_degree[degree]
        slices = []
        for k in range(1, degree):
            left = np.searchsorted(keys[k], path_codes(p[:, :k], len(chosen))).astype(np.int32)
            right = np.searchsorted(keys[degree-k], path_codes(p[:, k:], len(chosen))).astype(np.int32)
            suffix = bits[p[:, k:]].sum(axis=1, dtype=np.int32)
            slices.append((k, left, right, suffix))
        zero = np.full(len(p), n, dtype=np.int32)
        data = [zero, zero]
        biases = []

        def evaluate(a, b, bias):
            unit = factors[words.weight[a]][masks]
            if b is None:
                # a * a^{-1} has zero coefficient on every nonempty path.
                return field.scale(field.add(data[a], bias), (n//2-unit) % n)
            return field.add(field.add(data[a], field.scale(data[b], unit)), bias)

        # On a nonempty split pq, the trailing coefficient is acted on by
        # x^weight(a), multiplying it by beta(q)^weight(a). Both factors are
        # already known from shorter paths. Keep their sum for the second pass.
        for node, (a, b) in enumerate(operations, 2):
            bias = zero
            for k, left, right, suffix in slices:
                u = tables[k][a][left]
                v = tables[degree-k][node if b is None else b][right]
                term = field.scale(field.multiply(u, v), factors[words.weight[a]][suffix])
                bias = field.add(bias, term)
            biases.append(bias)
            data.append(evaluate(a, b, bias))
        # Solve Tv=1 from short to long with free edge entries equal to one.
        data[1] = np.zeros_like(zero) if degree == 1 else field.scale(data[words.middle], (n//2-slopes[masks]) % n)
        for node, ((a, b), bias) in enumerate(zip(operations, biases), 2):
            data[node] = evaluate(a, b, bias)
        check(np.all(data[words.middle] == n), "literal middle word at every path")
        tables.append(data)
        cubes.append(data[words.cube])
        if degree <= 2:
            check(np.all(cubes[degree] == n), "the cubic relations start at length three")
        if literal_powers and degree < max_degree:
            check(np.all(data[words.r_power] == n) and np.all(data[words.e_power] == n),
                  "literal Nth powers on every proper interval")
        elif literal_powers:
            difference = field.add(data[words.r_power], field.negative(data[words.e_power]))
        resonant = {}
        for (node, power), vectors in eigenvectors.items():
            # Normalize the final eigenvector entry to one. The suffix ratio is
            # the diagonal factor of M = Ux at the split point.
            defect = data[node]
            for k, left, right, suffix in slices:
                term = field.multiply(tables[k][node][left], vectors[degree-k][right])
                defect = field.add(defect, field.scale(term, beta[suffix]))
            if degree < max_degree:
                gap = field.add(0, field.negative(beta[masks]))  # log(1 - diagonal ratio)
                check(np.all(gap != n), "proper diagonal differs from endpoint")
                vectors.append(field.scale(defect, (-gap) % n))
            else:
                # (M-I)v = defect * e_0 and M e_0 = e_0. Thus the top entry
                # of M^N-I is N * defect, with N = -1 in characteristic three.
                check(np.all(beta[masks] == 0), "coincident endpoints on the full paths")
                resonant[power] = field.negative(defect)
                if literal_powers:
                    check(np.array_equal(resonant[power], data[power]),
                          "literal power agrees with the endpoint eigenvector recurrence")
        if recurrence_only and degree == max_degree:
            difference = field.add(resonant[words.r_power], field.negative(resonant[words.e_power]))
        print("evaluated length", degree, "on", len(p), "paths", flush=True)
    return cubes, difference


def rotations(outer):
    """Rows of 'outer' are ordered labels outside a cube interval."""
    rotation = np.array([1, 2, 3, 4, 5, 6, 0, 7, 8], dtype=np.int8)
    keys = path_codes(outer)
    step = np.searchsorted(keys, path_codes(rotation[outer]))
    orbit = [np.arange(len(outer))]
    for _ in range(6):
        orbit.append(step[orbit[-1]])
    check(np.array_equal(step[orbit[-1]], orbit[0]), "square Frobenius has order dividing seven")
    reps = np.flatnonzero(np.min(orbit, axis=0) == orbit[0])
    return [indices[reps] for indices in orbit]


def membership(field, paths, cubes, difference, archive):
    keys = [path_codes(p) for p in paths]
    total = np.full(len(paths[9]), field.n, dtype=np.int32)
    full = paths[9]
    stored = 0
    for outer_length in range(1, 7):
        interval = 9-outer_length
        orbit = rotations(paths[outer_length])
        encoded = archive[f"outside_{outer_length}"]
        check(encoded.dtype == np.uint32 and encoded.shape == (outer_length+1, len(orbit[0]))
              and np.all(encoded <= field.n),
              "coefficient table shape and ternary range")
        stored += encoded.size
        for left, codes in enumerate(encoded):
            values = np.full(len(paths[outer_length]), field.n, dtype=np.int32)
            initial = field.log[codes]
            conjugates = initial.copy()
            for positions in orbit:
                values[positions] = conjugates
                conjugates = np.where(conjugates == field.n, field.n, (9*conjugates) % field.n)
            check(np.array_equal(values[orbit[0]], initial), "coefficients descend on fixed contexts")
            right = left+interval
            outer = np.column_stack((full[:, :left], full[:, right:]))
            outer_indices = np.searchsorted(keys[outer_length], path_codes(outer))
            inner_indices = np.searchsorted(keys[interval], path_codes(full[:, left:right]))
            total = field.add(total, field.multiply(values[outer_indices], cubes[interval][inner_indices]))
    check(np.array_equal(total, difference), "the proper cube rows reconstruct all 362880 coordinates")
    print("verified", stored, "orbit coefficients; zero remainder on", len(full), "paths")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reduction-input", type=Path, help="export tables for reduce_cubic_nine_paths.cpp")
    args = parser.parse_args()
    field = LogField()
    paths = ordered_paths()
    _, model, roots, *_ = prior()
    cubes, difference = coefficients(field, paths, model, roots[:14:2]+roots[-2:], include_powers=True)
    check(field.exp[difference[0]] == 2167595, "first raw path")
    # The original verifier constructs ordinary triangular matrices using FLINT,
    # without the logarithm table or normalized path multiplication.
    keys = [path_codes(p) for p in paths]
    for path in (tuple(range(9)), (7, 0, 8, 6, 3, 1, 4, 2, 5), tuple(reversed(range(9)))):
        _, entries, target = read_path(path)
        array = np.array([path], dtype=np.int8)
        index = np.searchsorted(keys[9], path_codes(array))[0]
        check(field.exp[difference[index]] == sum(c*3**i for i, c in enumerate(target)), "FLINT power check")
        values = iter(entries)
        for i in range(10):
            for j in range(i, 10):
                coords = next(values)
                if i < j:
                    index = np.searchsorted(keys[j-i], path_codes(array[:, i:j]))[0]
                    check(field.exp[cubes[j-i][index]] == sum(c*3**k for k, c in enumerate(coords)),
                          "FLINT cube check")
    with np.load(HERE / "cubic_nine_root_membership.npz", allow_pickle=False) as archive:
        membership(field, paths, cubes, difference, archive)
    if args.reduction_input:
        directory = args.reduction_input
        directory.mkdir(parents=True, exist_ok=True)
        for name, values in [("zech", field.sums[:field.n]), ("difference", difference)] + [
                (f"cube{k}", cubes[k]) for k in range(3, 9)]:
            values.astype("<u4").tofile(directory / (name+".bin"))


if __name__ == "__main__":
    main()
