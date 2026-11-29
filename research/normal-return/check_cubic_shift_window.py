"""Check the 118-index obstructions and the adjacent simultaneous conjugator.

Coefficients are base-three encodings in F_3[t]/(t^14 - REDUCTION).
The matrix calculations use ordinary multiplication of 3-by-3 matrices.
Run with Python 3. No third-party packages are needed.
"""

from functools import cache

DEGREE = 14
REDUCTION = (2, 0, 1, 0, 0, 2, 1, 2, 1, 0, 0, 1, 0, 1)
SIZE = 3**DEGREE
PERIOD = 2391484
# Each row gives t₁, t₂, c for x = diag(t₁t₂, t₂, 1) and y = U(c)x^6.
PARAMETERS = (
    (1158831, 3, 1627585), (1158831, 27, 1585217), (3, 27, 210797),
    (3, 19683, 1091285), (3, 746594, 1020499), (3, 1321243, 1149361),
    (3, 1665669, 2381525), (3, 2506630, 2665124), (3, 4244288, 1552176),
)
# Separating linear forms on the 9 groups of 14 coordinates, in parameter order.
WITHOUT_FIRST = "111101021022111110022101020212221220001012121021022110011011022121221021002221221220102012212221021220001112220110211110000000"
WITHOUT_LAST = "002202022210221010102012021212002022012211021211111221011120201211200102102102110122120100110210000002211121022101202210000000"
COEFFICIENTS = "10222020210212222111100200110111121012021102122012122000121200100012102202220201201120100021021000210121020012110010002"


def check(ok, label):
    if not ok:
        raise ValueError(label)


@cache
def digits(value):
    return tuple(value // (3**i) % 3 for i in range(DEGREE))


def encode(coefficients):
    result = 0
    for coefficient in reversed(coefficients):
        result = 3 * result + coefficient % 3
    return result


@cache
def add(a, b):
    return encode([x + y for x, y in zip(digits(a), digits(b))])


@cache
def mul(a, b):
    coefficients = [0] * (2 * DEGREE - 1)
    for i, x in enumerate(digits(a)):
        if x:
            for j, y in enumerate(digits(b)):
                coefficients[i+j] += x*y
    for k in reversed(range(DEGREE, len(coefficients))):
        top = coefficients[k] % 3
        for j, c in enumerate(REDUCTION):
            coefficients[k-DEGREE+j] += top*c
    return encode(coefficients[:DEGREE])


def power(value, n, times, identity):
    if n < 0:
        raise ValueError("negative exponent in repeated squaring")
    result = identity
    while n:
        if n % 2:
            result = times(result, value)
        value = times(value, value)
        n //= 2
    return result


@cache
def inverse(a):
    b = power(a, SIZE-2, mul, 1)
    check(mul(a, b) == 1, "coefficient inverse")
    return b


def upper(a, b, c, d, e):
    return ((a, b, c), (0, d, e), (0, 0, 1))


IDENTITY = upper(1, 0, 0, 1, 0)


def compose(a, b):
    return tuple(tuple(add(add(mul(a[i][0], b[0][j]), mul(a[i][1], b[1][j])),
                           mul(a[i][2], b[2][j])) for j in range(3)) for i in range(3))


def invert(matrix):
    (a, b, c), (_, d, e), _ = matrix
    ia, id_ = inverse(a), inverse(d)
    v = mul(2, mul(ia, mul(b, id_)))
    result = upper(ia, v, mul(2, add(mul(ia, c), mul(v, e))), id_, mul(2, mul(id_, e)))
    check(compose(matrix, result) == compose(result, matrix) == IDENTITY, "matrix inverse")
    return result


def matrix_power(matrix, n):
    return power(invert(matrix) if n < 0 else matrix, abs(n), compose, IDENTITY)


def read_word(letters, word):
    result = IDENTITY
    for letter in word:
        result = compose(result, letters[letter])
    return result


def action(t1, t2, c):
    x = upper(mul(t1, t2), 0, 0, t2, 0)
    y = compose(upper(1, 1, c, 1, 1), matrix_power(x, 6))
    words = {"x": x, "y": y, "X": invert(x), "Y": invert(y)}
    for name, word in (
        ("r", "xxYYYYYXyyyyy"), ("e", "xxYXy"), ("a", "xrXR"), ("f", "XyyyxYYYY"),
        ("m", "frrrrrryaaYa"), ("z", "XXXXXYYYY" + "x"*29), ("d", "zrZE"),
    ):
        words[name] = read_word(words, word)
        words[name.upper()] = invert(words[name])
    check(words["m"] == matrix_power(words["a"], 3) == IDENTITY, "defining relations of Q")
    delta = words["d"][0][2]
    check(words["d"] == upper(1, 0, delta, 1, 0), "D is a translation")
    inverse(delta)
    check(power(y[0][0], PERIOD, mul, 1) == 1, "period on translated discrepancies")
    return words


def columns(actions, indices):
    # Conjugating by D_k adds delta * beta^k to the upper right entry,
    # where beta = y[0][0]. Conjugation succeeds iff (e[0][0]-1) P(beta) = 1.
    for k in indices:
        column = []
        for w in actions:
            beta = w["y"][0][0]
            scale = add(w["e"][0][0], 2)
            column.extend(digits(mul(scale, power(beta, k % PERIOD, mul, 1))))
        yield column


def dot(a, b):
    check(len(a) == len(b), "linear-form dimension")
    return sum(x*y for x, y in zip(a, b)) % 3


def boundary_word():
    # The first digit is at k = -59. Add 3 at 0, 2, 3 to obtain parity bits 0111.
    check(len(COEFFICIENTS) == 119, "boundary word length")
    return [(k, (0, 1, -1)[int(c)] + (3 if k in (0, 2, 3) else 0))
            for k, c in zip(range(-59, 60), COEFFICIENTS)]


def parity(factors):
    bits = 0
    for k, n in factors:
        if n % 2:
            bits ^= 1 << (k % 4)
    return bits


def conjugates(w, factors):
    h = IDENTITY
    for k, n in factors:
        if n:
            yk = matrix_power(w["y"], k)
            dk = compose(compose(yk, w["d"]), invert(yk))
            h = compose(h, matrix_power(dk, n))
    z = compose(h, w["z"])
    return compose(z, w["r"]) == compose(w["e"], z)


def main():
    # The modulus divides X^(3^14)-X and is coprime to the two proper
    # Frobenius tests for the prime divisors of 14 (Rabin's criterion).
    t = 3
    check(power(t, 3**14, mul, 1) == t, "Frobenius period")
    for degree in (2, 7):
        inverse(add(power(t, 3**degree, mul, 1), mul(2, t)))
    actions = [action(*parameters) for parameters in PARAMETERS]
    matrix = list(columns(actions, range(-59, 60)))
    target = digits(1) * len(actions)
    for label, encoded_row, interval in (
        ("[-59,58]", WITHOUT_LAST, matrix[:-1]), ("[-58,59]", WITHOUT_FIRST, matrix[1:]),
    ):
        row = list(map(int, encoded_row))
        check(dot(row, target) == 1 and all(dot(row, col) == 0 for col in interval), label)
        print(f"{label}: excluded by a separating row modulo 3")
    factors = boundary_word()
    coefficients = [n for _, n in factors]
    check(all(dot(coefficients, row) == t for row, t in zip(zip(*matrix), target)), "boundary linear equations")
    check(parity(factors) == 7, "180-point test")
    check(all(conjugates(w, factors) for w in actions), "boundary word in nine matrix actions")
    triple = [(120, -1), (-59, 1), (-37, 1)]
    check(parity(triple) == 11 and conjugates(actions[2], triple) and not conjugates(actions[3], triple),
          "three-factor trial")
    print(f"[-59,59]: {sum(n != 0 for _, n in factors)} nonzero factors; 180-point test and 9 matrix actions passed")


if __name__ == "__main__":
    main()
