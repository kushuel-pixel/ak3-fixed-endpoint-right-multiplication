"""Extend check_cubic_degree31_triples.g to triples using both root sets.

Run with Python 3, numpy and python-flint. All matrix and polynomial arithmetic
is exact. The two earlier data files are certified by the GAP checker.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from typing import NamedTuple

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_mat, nmod_poly


HERE = Path(__file__).resolve().parent
F14 = [1, 0, 2, 0, 0, 1, 2, 1, 2, 0, 0, 2, 0, 2, 1]
F31 = [1, 1, 0, 1, 2, 2, 2, 0, 1, 1, 1, 0, 1, 2, 0, 0,
       1, 0, 2, 1, 0, 0, 0, 2, 0, 0, 0, 2, 1, 2, 2, 1]
PLACES = [(0, 2), (1, 5), (0, 4), (3, 5), (0, 5)]
VARIABLE = nmod_poly([0, 1], 3)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def horner(coeffs, value, zero):
    acc = zero
    for c in reversed(coeffs):
        acc = acc * value + int(c)
    return acc


def compositum(left_modulus=F14, right_modulus=F31):
    """Change from the basis t^i u^j to powers of w = t + u."""
    rows_left, rows_right = len(left_modulus)-1, len(right_modulus)-1
    size = rows_left * rows_right
    p = np.zeros((rows_left, rows_right), dtype=np.int64)
    p[0, 0] = 1
    rows = []
    left, right = np.array(left_modulus[:-1]), np.array(right_modulus[:-1])
    for _ in range(size):
        rows.append(p.flatten().tolist())
        shifted = np.zeros_like(p)
        shifted[1:, :] += p[:-1, :]
        shifted[:, 1:] += p[:, :-1]
        p = (shifted - left[:, None] * p[-1, :] - p[:, -1, None] * right) % 3
    targets = [[int(i == rows_right), int(i == 1), int(p.flat[i])] for i in range(size)]
    t, u, relation = nmod_mat(rows, 3).transpose().solve(nmod_mat(targets, 3)).transpose().tolist()
    polys = fmpz_mod_poly_ctx(3)
    mod = polys([int(-c) % 3 for c in relation] + [1])
    check(mod.is_irreducible(), "the power basis must define a field")
    field = fq_default_ctx(modulus=mod, var="w")
    t, u = field(list(map(int, t))), field(list(map(int, u)))
    check(t + u == field.gen() and
          horner(left_modulus, t, field.zero()) == horner(right_modulus, u, field.zero()) == field.zero(),
          "input roots in the compositum")
    return field, t, u


def orbits(roots):
    frob = [roots.index(x**3) for x in roots]
    mixed = {p for p in combinations(range(47), 3) if p[0] < 16 <= p[2]}
    seen = set()
    for triple in sorted(mixed):
        if triple in seen:
            continue
        orbit = set()
        p = triple
        while p not in orbit:
            orbit.add(p)
            p = tuple(sorted(frob[i] for i in p))
        check(p == triple and not orbit.intersection(seen), "disjoint mixed orbits")
        seen.update(orbit)
        yield triple, len(orbit)
    check(seen == mixed and len(seen) == 11160, "all mixed unordered triples")


class PathAction(NamedTuple):
    betas: list
    source: np.ndarray
    goal: np.ndarray
    from_eigenbasis: np.ndarray
    y: np.ndarray
    d: np.ndarray
    z: np.ndarray
    r: np.ndarray
    e: np.ndarray


class Paths:
    def __init__(self, field):
        self.zero, self.one = field.zero(), field.one()
        self.identity = self.diag([self.one] * 6)

    def diag(self, values):
        a = np.full((len(values), len(values)), self.zero, dtype=object)
        np.fill_diagonal(a, values)
        return a

    def inverse(self, a):
        n = len(a)
        b = self.diag([self.one / a[i, i] for i in range(n)])
        for j in range(n):
            for i in reversed(range(j)):
                b[i, j] = -b[i, i] * sum((a[i, k] * b[k, j] for k in range(i + 1, j + 1)), self.zero)
        return b

    def words(self, x, y):
        power = np.linalg.matrix_power
        xi, yi = self.inverse(x), self.inverse(y)
        r = x @ x @ power(yi, 5) @ xi @ power(y, 5)
        e = x @ x @ yi @ xi @ y
        a = x @ r @ xi @ self.inverse(r)
        f = xi @ power(y, 3) @ x @ power(yi, 4)
        middle = f @ power(r, 6) @ y @ a @ a @ yi @ a
        z = power(xi, 5) @ power(yi, 4) @ power(x, 29)
        d = z @ r @ self.inverse(z) @ self.inverse(e)
        return middle, a, z, r, e, d

    def embed(self, coords):
        v = self.diag([self.zero] * 6)
        for ij, c in zip(PLACES, coords):
            v[ij] = c
        return v

    def conjugation(self, g):
        rows = []
        gi = self.inverse(g)
        for i, j in PLACES:
            img = g[:, i, None] * gi[j, :]
            coords = [img[ij] for ij in PLACES]
            check(np.array_equal(img, self.embed(coords)), "invariant translation space")
            rows.append(coords)
        return np.array(rows, dtype=object)

    def action(self, a, b, c):
        x = self.diag([a*b*c, b*c, c, b*c, b, self.one])
        u = self.identity.copy()
        for ij in [(0, 1), (1, 2), (2, 5), (3, 4), (4, 5)]:
            u[ij] = self.one
        u[0, 3] = -self.one
        x6 = np.linalg.matrix_power(x, 6)
        for places in [PLACES[:4], PLACES[4:]]:
            middle = self.words(x, u @ x6)[0]
            changed = u.copy()
            for ij in places:
                changed[ij] += self.one
            new_middle = self.words(x, changed @ x6)[0]
            for ij in places:
                slope = new_middle[ij] - middle[ij]
                if slope != self.zero:
                    u[ij] -= middle[ij] / slope
                else:
                    check(middle[ij] == self.zero, "unsolvable middle entry")
        y = u @ x6
        middle, comm, z, r, e, d = self.words(x, y)
        check(np.array_equal(middle, self.identity) and
              np.array_equal(comm @ comm @ comm, self.identity), "relations of Q")
        coords = np.array([d[ij] for ij in PLACES], dtype=object)
        check(np.array_equal(d - self.identity, self.embed(coords)), "discrepancy lies in V")
        B, E = self.conjugation(y), self.conjugation(e)
        beta = list(B.diagonal())
        check(beta[4] == (a*b*c)**6, "top eigenvalue")
        change = self.diag([self.one] * 5)
        for i in range(4):
            change[i, 4] = B[i, 4] / (beta[4] - beta[i])
        check(np.array_equal(B @ change, change @ self.diag(beta)), "full eigenbasis for y")
        diff = E - self.diag([self.one] * 5)
        diff_inverse = self.inverse(diff)
        check(np.array_equal(diff @ diff_inverse, self.diag([self.one] * 5)), "unique target")
        target = coords @ diff_inverse
        check(np.array_equal(target @ diff, coords), "conjugacy target")
        source, goal = coords @ change, target @ change
        check(source[4] != self.zero, "active top coordinate")
        return PathAction(beta, source, goal, self.inverse(change), y, d, z, r, e)


def check_ordered_separator(model, action, counts):
    """Spell the old word with full matrices independently of diagonalization."""
    power = np.linalg.matrix_power
    blocks = {n: power(model.inverse(action.d) if n < 0 else action.d, abs(n)) @ action.y
              for n in set(counts)}
    walk = model.identity
    for n in reversed(counts):
        walk = blocks[n] @ walk
    # Consecutive shifts telescope to y^-3067 (prod D^n y) y^-(len-3067).
    yi = model.inverse(action.y)
    word = power(yi, 3067) @ walk @ power(yi, len(counts) - 3067) @ action.z
    left, right = word @ action.r, action.e @ word
    differences = [(i, j) for i in range(6) for j in range(6) if left[i, j] != right[i, j]]
    check(differences == [(0, 5)] and
          (left[0, 5].to_list()[0], right[0, 5].to_list()[0]) == (0, 2),
          "ordered radius-3067 endpoint matrices")


class PowerBasis:
    """Convert between F3[beta] and the ambient w-basis, even for proper subfields."""
    def __init__(self, field, beta):
        self.field = field
        conjugate = beta**3
        degree = 1
        while conjugate != beta:
            conjugate = conjugate**3
            degree += 1
        p = field.one()
        rows = []
        for _ in range(degree):
            rows.append(list(map(int, p.to_list())))
            p *= beta
        self.table = nmod_mat(rows, 3)
        if degree == field.degree():
            self.pivots = list(range(degree))
            square = self.table
        else:
            echelon, rank = self.table.rref()
            check(rank == degree, "power basis rank")
            self.pivots = [next(j for j in range(i, field.degree()) if echelon[i, j]) for i in range(degree)]
            square = nmod_mat([[row[j] for j in self.pivots] for row in rows], 3)
        self.inverse = square.inv()
        self.mod = VARIABLE**degree - self.lift(p)

    def lift(self, value):
        coords = value.to_list()
        row = nmod_mat([[int(coords[j]) for j in self.pivots]], 3) * self.inverse
        check(list(map(int, (row * self.table).tolist()[0])) == coords, "value lies in the required subfield")
        return nmod_poly(list(map(int, row.tolist()[0])), 3)

    def evaluate(self, poly):
        coeffs = list(map(int, (poly % self.mod).coeffs()))
        row = nmod_mat([coeffs + [0] * (self.table.nrows() - len(coeffs))], 3) * self.table
        return self.field(list(map(int, row.tolist()[0])))


def read_counts(name):
    return [-1 if c == "-" else int(c) for c in "".join((HERE / name).read_text().split())]


def main():
    field, t, u = compositum()
    q = horner([(1158831 // 3**i) % 3 for i in range(14)], t, field.zero())
    check(q*q + q == field.one(), "quadratic root")
    roots = [t**(3**i) for i in range(14)] + [q, q**3] + [u**(3**i) for i in range(31)]
    check(len(set(roots)) == 47, "47 distinct roots")
    model = Paths(field)
    check(all(j != k for _, j in PLACES for k, _ in PLACES), "square-zero matrix units")
    old_counts = read_counts("cubic_shift_radius3067.txt")
    old = nmod_poly(old_counts, 3)
    old_mod = nmod_poly(read_counts("cubic_shift_modulus6135.txt"), 3)
    check(old_mod.degree() == len(old_counts) == 6135 and old_mod[0] != 0, "prior data")
    modulus, numerator = old_mod, old
    actions = []
    bases = {}

    def basis(beta):
        if beta not in bases:
            bases[beta] = PowerBasis(field, beta)
        return bases[beta]

    for triple, length in orbits(roots):
        action = model.action(*(roots[i] for i in triple))
        gamma = action.betas[4]
        top = basis(gamma)
        required = action.goal[4] / action.source[4]
        check(top.mod.degree() == length, f"top degree at {triple}")
        if triple == (0, 16, 17):
            check_ordered_separator(model, action, old_counts)
            actual = top.evaluate(old) / gamma**3067
            check((actual.to_list()[0], required.to_list()[0]) == (2, 1), "radius-3067 separator")
        check(modulus.gcd(top.mod) == 1, f"top factor coprime at {triple}")
        correction = (required * gamma**3067 - top.evaluate(numerator)) / top.evaluate(modulus)
        numerator += modulus * top.lift(correction)
        modulus *= top.mod
        actions.append((length, action))

    lengths = Counter(length for length, _ in actions)
    check(lengths == {434: 23, 217: 1, 62: 15, 31: 1}, "mixed orbit degrees")
    check(len(actions) == 40 and modulus.degree() == 17295 and modulus[0] != 0, "combined modulus")
    half = (modulus.degree() - 1) // 2
    representative = numerator * VARIABLE**(half - 3067) % modulus
    radius = max(abs(i-half) for i, c in enumerate(representative) if c != 0)
    centered, rest = divmod(representative, VARIABLE**(half-radius))
    check(rest == 0 and radius == 8646 and centered.degree() == 2*radius, "essential right endpoint")
    check((centered - old * VARIABLE**(radius - 3067)) % old_mod == 0, "prior 211 actions")
    for _, action in actions:
        values = []
        for b, d, h in zip(action.betas, action.source, action.goal):
            space = basis(b)
            check(d * space.evaluate(modulus) == field.zero(), "annihilation in every coordinate")
            value = d * space.evaluate(centered) / b**radius
            check(value == h, "centered word reaches every target coordinate")
            values.append(value)
        zz = (model.identity + model.embed(np.array(values, dtype=object) @ action.from_eigenbasis)) @ action.z
        check(np.array_equal(zz @ action.r, action.e @ zz), "full mixed endpoint matrices")

    signed = [[0, 1, -1][int(centered[i])] for i in range(2 * radius + 1)]
    for residue, bit in enumerate([1, 1, 1, 0]):
        if sum(signed[(residue + radius) % 4::4]) % 2 != bit:
            signed[residue + radius] += 3
    parities = [sum(signed[(r + radius) % 4::4]) % 2 for r in range(4)]
    check(parities == [1, 1, 1, 0] and sum(c != 0 for c in signed) == 11593, "signed lift")
    check(signed == read_counts("cubic_shift_radius8646.txt") and
          list(map(int, modulus.coeffs())) == read_counts("cubic_shift_modulus17295.txt"),
          "CRT reconstruction of both stored coefficient files")
    print("radius 3067 fails: upper-right constant coefficients 0 and 2")
    print("40 mixed orbits on 11160 triples; all 251 actions: degree 17295, minimum radius 8646")
    print("11593 nonzero factors; 180-point parities", parities)


if __name__ == "__main__":
    main()
