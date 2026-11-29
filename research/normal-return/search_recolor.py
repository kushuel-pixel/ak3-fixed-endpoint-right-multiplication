"""Solve the color equations on a finite affine line, using only integer bit operations.
Run without arguments to replay the three selected witnesses, or pass k p [a] to search.
"""

import argparse
from math import gcd


def compose(left, right):
    return [(left[t][0], flips ^ left[t][1]) for t, flips in right]


def inverse(row):
    result = list(row)
    for t, (dest, flips) in enumerate(row):
        result[dest] = (t, flips)
    return result


def power(row, n):
    if n < 0:
        return power(inverse(row), -n)
    result = [(t, 0) for t in range(len(row))]
    while n:
        if n % 2:
            result = compose(row, result)
        n //= 2
        if n:
            row = compose(row, row)
    return result


def product(*rows):
    result = rows[0]
    for row in rows[1:]:
        result = compose(result, row)
    return result


def solve(equations):
    pivots = {}
    for row, value in equations:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = (row, value)
                break
            old, bit = pivots[pivot]
            row ^= old
            value ^= bit
        else:
            if value:
                return None
    answer = 0
    for pivot, (row, value) in sorted(pivots.items()):
        if (answer & row).bit_count() % 2 != value:
            answer |= 1 << pivot
    return answer


def search(k, p, a):
    if not (1 < a < p and gcd(a, p) == gcd(a-1, p) == 1):
        return None
    b = pow(a, k, p)
    if ((1-a)*b**6*(1+b+b*b) - a*(1+a)*b**5 + a*a) % p:
        return None
    # Each of the 2p generator edges has its own color bit.
    x = [(a*t % p, 1 << t) for t in range(p)]
    y = [((b*t+1) % p, 1 << (p+t)) for t in range(p)]

    def row(j):
        yj = power(y, j)
        return product(x, x, inverse(yj), inverse(x), yj)

    r, e = row(5), row(1)
    f = product(inverse(x), power(y, 3), x, power(y, -4))
    u = compose(f, power(r, k))
    assert all(t == dest for t, (dest, _) in enumerate(u))
    R = a * sum(pow(b, -i, p) for i in range(1, 6)) % p
    E = a * pow(b, -1, p) % p
    assert [t for t, (s, _) in enumerate(r) if s == t] == [R]
    assert [t for t, (s, _) in enumerate(e) if s == t] == [E]
    equations = [(flips, 0) for _, flips in u] + [(r[R][1] ^ e[E][1], 1)]
    for stationary in [range(p, 2*p), range(p), ()]:
        answer = solve(equations + [(1 << i, 0) for i in stationary])
        if answer is not None:
            break
    if answer is None:
        return None
    assert all((row & answer).bit_count() % 2 == value for row, value in equations)
    return answer % (1 << p), answer >> p, R, E


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", nargs="*", type=int, metavar="INTEGER")
    values = parser.parse_args().parameters
    if len(values) == 0:
        tests = [(183783600, 107, 22), (-183783600, 47, 37), (1, 23, 21)]
    elif len(values) == 2:
        k, p = values
        tests = [(k, p, a) for a in range(2, p)]
    elif len(values) == 3:
        tests = [values]
    else:
        parser.error("supply k p [a], or omit all parameters")
    for k, p, a in tests:
        answer = search(k, p, a)
        if answer is not None:
            x, y, R, E = answer
            print(f"k={k} p={p} a={a} b={pow(a,k,p)} X={x:#x} Y={y:#x} R={R} E={E}")
        elif len(values) != 2:
            raise SystemExit("no separating coloring for this choice")
