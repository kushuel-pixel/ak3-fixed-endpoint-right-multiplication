"""Search cyclic lifts of the four-point action for the A³ correction problem.

Example: python3 search_cubic_lift.py xx 2 1 2 --prime 5
Lowercase letters are generators. Uppercase letters are their inverses.
"""
import argparse
from itertools import chain, combinations
from math import isqrt

BASE = {"x": (1, 2, 3, 0), "y": (1, 2, 0, 3)}
R = "xxYYYYYXyyyyy"
E = "xxYXy"
T = "XyyyxYYYY" + R * 6


def inverse(word):
    return word[::-1].swapcase()


A = "x" + R + "X" + inverse(R)


def readings(word):
    """For each starting point, compute its image and the linear shift in eight unknowns."""
    result = []
    for start in range(4):
        point = start
        shift = [0] * 8
        for letter in reversed(word):
            perm = BASE[letter.lower()]
            offset = 0 if letter.lower() == "x" else 4
            if letter.isupper():
                point = perm.index(point)
                shift[offset + point] -= 1
            else:
                shift[offset + point] += 1
                point = perm[point]
        result.append((point, shift))
    return result


def nullspace(rows, p):
    """A basis of the solutions of the homogeneous shift equations over F_p."""
    matrix = [[entry % p for entry in row] for row in rows]
    pivots = []
    for col in range(8):
        rank = len(pivots)
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = pow(matrix[rank][col], -1, p)
        matrix[rank] = [v * scale % p for v in matrix[rank]]
        for i, row in enumerate(matrix):
            if i != rank and row[col]:
                matrix[i] = [(v - row[col] * w) % p for v, w in zip(row, matrix[rank])]
        pivots.append(col)
    basis = []
    for free in range(8):
        if free in pivots:
            continue
        v = [0] * 8
        v[free] = 1
        for i, col in enumerate(pivots):
            v[col] = -matrix[i][free] % p
        basis.append(v)
    return basis


def fixed_shifts(word):
    return [shift for i, (image, shift) in enumerate(readings(word)) if image == i]


def dot(left, right):
    return sum(v * w for v, w in zip(left, right))


def search(g, i, j, l, p):
    v = A * (i % 3) + g + A * (j % 3) + inverse(g) + A * (l % 3)
    equations = []
    for relation in (A * 3, T + v):
        for base, (image, shift) in enumerate(readings(relation)):
            if image != base:
                return None
            equations.append(shift)

    # On this base E has exactly two fixed points. If each of their shift
    # forms is nonzero on the kernel, a basis vector or a sum of two works:
    # when neither individual witness works, each kills the other's form.
    e_forms = fixed_shifts(E)
    assert len(e_forms) == 2
    for r_form in fixed_shifts(R):
        basis = nullspace(equations + [r_form], p)
        sums = ([(x + y) % p for x, y in zip(a, b)] for a, b in combinations(basis, 2))
        for shifts in chain(basis, sums):
            if all(dot(form, shifts) % p for form in e_forms):
                return shifts
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("g", help="conjugator in x, y, X, Y")
    for name in ("i", "j", "l"):
        parser.add_argument(name, type=int)
    parser.add_argument("--prime", type=int, default=5)
    args = parser.parse_args()
    if any(c not in "xyXY" for c in args.g):
        parser.error("use x, y, X or Y in the conjugator")
    p = args.prime
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        parser.error("the sheet modulus must be prime")
    shifts = search(args.g, args.i, args.j, args.l, p)
    if shifts is None:
        print("No lift with the two relations, a fixed point of r and none of e on this base and prime.")
        return
    print(f"x shifts {shifts[:4]}, y shifts {shifts[4:]}")
    for word, name in ((R, "r"), (E, "e")):
        count = p * sum(dot(row, shifts) % p == 0 for row in fixed_shifts(word))
        print(f"{name} fixed points: {count}")


if __name__ == "__main__":
    main()
