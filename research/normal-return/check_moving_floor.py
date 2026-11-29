"""Replay the original two-color rule at small and surviving exponents using exact rational bounds."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, floor

# Ordinary group-word order. Uppercase letters denote inverses.
R = "xxYYYYYXyyyyy"
E = "xxYXy"
F = "XyyyxYYYY"


def times_power(terms, exponent):
    """Multiply a Laurent polynomial in the scale a by a^exponent."""
    return {j + exponent: c for j, c in terms.items()}


def translate(terms, offset):
    return {**terms, 0: terms.get(0, 0) + offset}


def certified_floor(terms, lo, hi):
    lower = upper = Q(0)
    for j, c in terms.items():
        # Each monomial is monotone on a positive interval, including negative j.
        ends = (c * lo**j, c * hi**j)
        lower += min(ends)
        upper += max(ends)
    assert floor(lower) == floor(upper), (terms, lower, upper)
    return floor(lower)


def color_floors(k, lo, hi, word, t):
    floors = []
    for letter in reversed(word):
        if letter == "x":
            floors.append(certified_floor(t, lo, hi))
            t = times_power(t, 1)
        elif letter == "X":
            t = times_power(t, -1)
            floors.append(certified_floor(t, lo, hi))
        elif letter == "y":
            t = translate(times_power(t, k), 1)
        elif letter == "Y":
            t = times_power(translate(t, -1), -k)
        else:
            raise ValueError(letter)
    return floors


def residual(a, k):
    b = a**k
    return (1 - a) * b**6 * (1 + b + b*b) - a * (1 + a) * b**5 + a*a


def check(k, lo, hi, expected):
    assert k in (-1, 1) and 0 < lo < hi < 1
    # Continuity gives a root in this bracket. The floor bounds hold throughout it.
    assert residual(lo, k) > 0 > residual(hi, k)
    center_r = {1 - j*k: 1 for j in range(1, 6)}
    center_e = {1 - k: 1}
    words = (R, E, F + (R if k == 1 else R[::-1].swapcase()))
    starts = (center_r, center_e, {0: Q(21, 10)})
    bits = []
    for word, start, want in zip(words, starts, expected, strict=True):
        floors = color_floors(k, lo, hi, word, start)
        assert floors == want, (k, word, floors, want)
        bits.append(sum(f % 4 == 3 for f in floors) % 2)
    assert bits == [1, 0, 1]
    print(f"k={k:+d}: r flips at R, e preserves at E, u flips at 21/10")


@dataclass(frozen=True)
class Bounds:
    lo: Q
    hi: Q

    @classmethod
    def point(cls, q):
        return cls(Q(q), Q(q))

    def __add__(self, other):
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Bounds(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        ends = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Bounds(min(ends), max(ends))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Bounds(1/other.hi, 1/other.lo)

    def outward(self):
        unit = 2**240
        return Bounds(Q(floor(self.lo * unit), unit), Q(ceil(self.hi * unit), unit))

    def __pow__(self, n):
        if n < 0:
            return Bounds.point(1) / self**(-n)
        result = Bounds.point(1)
        factor = self
        while n:
            if n % 2:
                result = (result * factor).outward()
            n //= 2
            if n:
                factor = (factor * factor).outward()
        return result

    def floor(self):
        assert floor(self.lo) == floor(self.hi), (self.lo, self.hi)
        return floor(self.lo)


def boundary_colors(a, b, expected_r, expected_e, *, positive):
    one = Bounds.point(1)
    s4 = one + b + b**2 + b**3
    s5 = s4 + b**4
    center = a*s5/b**5

    def r_floors(t):
        # Successive inputs to the color rule for x inverse, x, x in r.
        first = (b**5*t+s5)/a
        second = (first-s5)/b**5
        return [first.floor(), second.floor(), (a*second).floor()]

    def odd_flips(floors):
        return sum(j % 4 == 3 for j in floors) % 2

    assert r_floors(center) == expected_r
    # At E=a/b, the three color inputs for e simplify to the following expressions.
    assert [(one+one/a).floor(), (one/(a*b)).floor(), (one/b).floor()] == expected_e
    assert odd_flips(expected_r) == int(positive) and odd_flips(expected_e) == 0
    if not positive:
        # r^k at R applies the same two-point permutation an even number of times.
        assert [((center-s4)/b**4).floor(), center.floor()] == [-1, 0]
        print("k=-183783600: r and e both preserve at their centers; u flips at R")
        return

    def u_floors(t):
        end_r = center + b*(t-center)
        # The iterates of the contraction lie between the initial and final coordinates.
        span = Bounds(min(t.lo, end_r.lo), max(t.hi, end_r.hi))
        assert r_floors(span) == [6, 5, 5]
        # At a root of h the final x inverse in f returns to coordinate t.
        return [((end_r-s4)/b**4).floor(), t.floor()]

    t = Bounds.point(Q(51, 10))
    assert u_floors(t) == [3, 5] and u_floors(b*t+one) == [4, 5]
    print("Every k >= 100: r flips, e preserves; u flips at 51/10 and preserves at y(51/10)")


def bound_residual(a, b):
    one = Bounds.point(1)
    return (one-a)*b**6*(one+b+b**2) - a*(one+a)*b**5 + a**2


def positive_window():
    # MovingAffine.positive_window supplies a root in this rectangle for each k >= 100.
    c, lo, hi = Q("0.9985"), Q("0.8699"), Q("0.8714")
    a, b = Bounds(c, Q(1)), Bounds(lo, hi)
    assert (Bounds.point(c)**100).hi < lo
    assert bound_residual(a, Bounds.point(lo)).lo > 0 > bound_residual(a, Bounds.point(hi)).hi
    boundary_colors(a, b, [7, 7, 7], [2, 1, 1], positive=True)


def negative_boundary():
    k = -183783600
    a = Bounds(Q("0.999999967476408661080394891532478698"),
               Q("0.999999967476408661080394891532478700"))
    left, right = Bounds.point(a.lo), Bounds.point(a.hi)
    assert bound_residual(left, left**k).lo > 0 > bound_residual(right, right**k).hi
    assert k % 2 == 0
    boundary_colors(a, a**k, [48503280262, 0, 0], [2, 0, 0], positive=False)


if __name__ == "__main__":
    check(1, Q("0.8898911"), Q("0.8898913"),
          ([8, 8, 7], [2, 1, 1], [5, 3, 2, -2, 2]))
    check(-1, Q("0.7687570"), Q("0.7687572"),
          ([20, 3, 2], [2, 1, 0], [2, 3, 22, -2, 2]))
    positive_window()
    negative_boundary()
