"""Test four degree-14 roots on the 16 subsets with all six pair signs.

Run after check_cubic_mixed_triples.py, using the modulus and boundary word it
certifies. A simultaneous eigenvalue check tests all Laurent multiples of the
modulus, including changes of order and signed multiplicity.
"""
from functools import cache
from itertools import combinations, permutations
from math import prod

import numpy as np
from flint import fmpz_mod_poly_ctx, fq_default_ctx

from check_cubic_mixed_triples import F14, Paths, check, horner, read_counts


def eigenbasis(y, model):
    size = len(y)
    values = y.diagonal()
    basis = model.diag([model.one] * size)
    for j in range(size):
        for i in reversed(range(j)):
            rhs = sum((y[i, k] * basis[k, j] for k in range(i + 1, j + 1)), model.zero)
            if values[j] == values[i]:
                check(rhs == model.zero, "consistent repeated eigenvalue with zero free entry")
            else:
                basis[i, j] = rhs / (values[j] - values[i])
    check(np.array_equal(y @ basis, basis @ model.diag(values)), "diagonalization of y")
    return basis


def complete_middle(model, x, x6, u, higher_bands):
    """Solve successive diagonals of the middle relation with prescribed edges."""
    for band in higher_bands:
        middle = model.words(x, u @ x6)[0]
        changed = u.copy()
        for ij in band:
            changed[ij] += model.one
        changed_middle = model.words(x, changed @ x6)[0]
        for ij in band:
            slope = changed_middle[ij] - middle[ij]
            check(slope != model.zero, "unique upper entry for the middle relation")
            u[ij] -= middle[ij] / slope
    return u @ x6


def main():
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(3)(F14), var="t")
    model = Paths(field)
    zero, one = model.zero, model.one
    roots = [field.gen()**k for k in (1, 3, 9, 27)]
    pairs = list(combinations(range(4), 2))
    subsets = range(16)
    x = model.diag([prod((a for i, a in enumerate(roots) if not s & (1 << i)), start=one) for s in subsets])
    identity = model.diag([one] * 16)
    null = model.diag([zero] * 16)
    x6 = np.linalg.matrix_power(x, 6)
    bands = [[(s, t) for s in subsets for t in subsets if s & t == s and (s ^ t).bit_count() == d]
             for d in range(5)]
    modulus = read_counts("cubic_shift_modulus17295.txt")
    signed = read_counts("cubic_shift_radius8646.txt")

    @cache
    def readings(beta):
        return horner(modulus, beta, zero), horner(signed, beta, zero) / beta**8646

    valid = []
    for mask in range(64):
        u = identity.copy()
        for s, t in bands[1]:
            added = (t ^ s).bit_length() - 1
            flips = sum(1 for bit, (i, j) in enumerate(pairs)
                        if j == added and s & (1 << i) and mask & (1 << bit))
            u[s, t] = (-one)**flips
        y = complete_middle(model, x, x6, u, bands[2:])
        middle, comm, z, r, e, d = model.words(x, y)
        check(np.array_equal(middle, identity), "middle relation for every mask")
        if not np.array_equal(comm @ comm @ comm, identity):
            continue
        valid.append(mask)

        # In the y-eigenbasis split log(D) into eigenspaces for conjugation.
        basis = eigenbasis(y, model)
        inv = model.inverse(basis)
        n = inv @ d @ basis - identity
        check(all(n[s, t] == zero for s in subsets for t in subsets
                  if s & t != s or (s ^ t).bit_count() < 2), "D starts in degree two")
        log = n - (n @ n) * (one / 2)
        check(np.array_equal(identity + log + (log @ log) * (one / 2), identity + n), "log and exp")
        components = {}
        for band in bands[2:]:
            for s, t in band:
                if log[s, t] != zero:
                    beta = y[s, s] / y[t, t]
                    if beta not in components:
                        components[beta] = null.copy()
                    components[beta][s, t] = log[s, t]
        for a, b in combinations(components.values(), 2):
            check(np.array_equal(a @ b, b @ a), f"commuting log components for mask {mask}")
        total = null.copy()
        for beta, component in components.items():
            law, value = readings(beta)
            check(law == zero, f"251-action modulus annihilates every component for mask {mask}")
            total += component * value
        h = basis @ (identity + total + (total @ total) * (one / 2)) @ inv
        word = h @ z
        check(np.array_equal(word @ r, e @ word), f"full four-root endpoints for mask {mask}")

    # Negative edges join elements of the same block of a set partition.
    partitions = []
    for mask in range(64):
        edges = {p for bit, p in enumerate(pairs) if mask & (1 << bit)}
        def linked(i, j):
            return (min(i, j), max(i, j)) in edges
        if all(not (linked(i, j) and linked(j, k)) or linked(i, k)
               for i, j, k in permutations(range(4), 3)):
            partitions.append(mask)
    check(valid == partitions and len(valid) == 15, "admissible masks are exactly the set partitions")
    print("four roots t,t^3,t^9,t^27; 15 of 64 sign choices kill the cube")
    print("all 15 accept every signed shift product satisfying the 251-action congruence")


if __name__ == "__main__":
    main()
