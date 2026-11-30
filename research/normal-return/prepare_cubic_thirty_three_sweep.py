"""Prepare exact coefficient tables and independent FLINT controls for the full octet sweep."""
import argparse
from itertools import permutations
from math import comb
from pathlib import Path
from random import Random

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

from check_cubic_mixed_triples import F31, Paths, check
from check_cubic_thirty_three import normalized_paths
from check_cubic_thirty_three_octets import field_model, progression_octets, quotient_dimension, remaining_octets


def encode(value):
    return bytes(map(int, value.to_list())).ljust(64, b"\0")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    directory = parser.parse_args().directory
    directory.mkdir(parents=True, exist_ok=True)
    x = fmpz_mod_poly_ctx(3).gen()
    modulus = x**62-x**10+1
    check(modulus.is_irreducible(), "degree-62 field modulus")
    field = fq_default_ctx(modulus=modulus, var="s")
    polynomials = fq_default_poly_ctx(field)

    def first_root(coefficients):
        return min((v for v, _ in polynomials(coefficients).roots()), key=lambda v: tuple(map(int, v.to_list())))

    q, z = first_root([2, 1, 1]), first_root(F31)
    roots = [z**(3**i) for i in range(31)]+[q, q**3]
    paths = (p for length in range(1, 4) for p in permutations(range(33), length))
    with (directory/"commutator.bin").open("wb") as out:
        for _, _, value in normalized_paths(Paths(field), roots, paths, commutator=True):
            out.write(encode(value))

    # Independent coverage check: the square Frobenius generates every
    # rotation of the 31 degree-31 labels and leaves the quadratic endpoint fixed.
    seen = {6: set(), 7: set()}
    mask = (1 << 31)-1
    for name, cases in (("octets.txt", remaining_octets()), ("progressions.txt", progression_octets())):
        with (directory/name).open("w") as out:
            for case in cases:
                bits = sum(1 << i for i in case)
                check(bits <= mask and bits.bit_count() == len(case), "distinct degree-31 labels")
                key = min(((bits << shift) | (bits >> (31-shift))) & mask for shift in range(31))
                check(key not in seen[len(case)], "duplicate octet orbit across both lists")
                seen[len(case)].add(key)
                print(*case, *([32] if len(case) == 6 else []), 31, file=out)
    for size, keys in seen.items():
        check(31*len(keys) == comb(31, size), "all octet orbits of this type")

    rng = Random(330062)
    with (directory/"arithmetic.bin").open("wb") as out:
        for i in range(128):
            a, b = (field([rng.randrange(3) for _ in range(62)]) for _ in range(2))
            if i == 0:
                a, b = field([2]*62), field([2]*62)
            elif i == 1:
                b = field.zero()
            for value in (a, b, a+b, a-b, a*b, field.one()/a):
                out.write(encode(value))

    # Reference projected rows come from the original q+z power basis, the
    # literal A^3 word, and Python's dictionary-based shorter-suffix reduction.
    model, old_q, old_conjugates = field_model()
    image = q+z
    top_rows = set(map(int, Path(__file__).with_name("cubic_thirty_three_top_rows.txt").read_text().split()))
    cases = [(0, 1, 2, 3, 4, 5, 11), (0, 1, 2, 3, 4, 10)]
    with (directory/"reference.bin").open("wb") as out:
        for indices in cases:
            chosen = [old_conjugates[i] for i in indices]+([old_q**3] if len(indices) == 6 else [])+[old_q]
            sample = (p for k in range(1, 6) for p in permutations(range(8), k) if 7 not in p or p[-1] == 7)
            cubes = {p: c for p, _, c in normalized_paths(model, chosen, sample)}
            matrix = {}
            check(quotient_dimension(model, cubes, top_rows, top_matrix=matrix) == (0, 140) and
                  set(matrix) == top_rows, "all 140 FLINT reference rows")
            conversions = {model.zero: encode(field.zero())}
            for index in sorted(matrix):
                for value in matrix[index]:
                    if value not in conversions:
                        mapped = field.zero()
                        for digit in reversed(value.to_list()):
                            mapped = mapped*image+int(digit)
                        conversions[value] = encode(mapped)
                    out.write(conversions[value])
    print("Prepared the short commutator table, both orbit lists and two reference matrices.")


if __name__ == "__main__":
    main()
