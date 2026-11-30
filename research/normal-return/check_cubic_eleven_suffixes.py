"""Compute the length-3 and length-4 relation quotient by suffixes of chain shuffles."""
import argparse
from collections import defaultdict
from itertools import permutations, product

from check_cubic_eleven_projections import cubic_forms, paths_with_chains, projection_model, quartic_rank
from check_cubic_mixed_triples import check
from check_cubic_thirty_three_octets import add_to, insert, project_row


def prefix_rows(state, next_state, dims, prepend, offset, quartic, model):
    """Rows from relations starting at this state, acting on an arbitrary suffix basis vector."""
    paths = [(state, ())]
    for length in range(1, 5):
        paths = [(dest, path+((src, label),)) for src, path in paths
                 for label, dest in next_state[src].items()]
        if length < 3:
            continue
        groups = defaultdict(list)
        for dest, path in paths:
            if dims[dest]:
                # All length-3 coefficients for this destination are the same nonzero scalar.
                value = model.one if length == 3 else quartic(tuple(label for _, label in path))
                groups[dest].append((path, value))
        for dest, terms in groups.items():
            for basis in range(dims[dest]):
                row = {}
                for path, value in terms:
                    v = {basis: value}
                    for edge in reversed(path[1:]):
                        v = project_row(v.items(), prepend[edge], model.zero)
                    start = offset[path[0][1]]
                    for j, c in v.items():
                        add_to(row, start+j, c, model.zero)
                yield row


def suffix_dimension(chains, quartic, model):
    """Return the top quotient dimension, state count, and largest intermediate column count."""
    alphabet = set()
    for chain in chains:
        check(alphabet.isdisjoint(chain), "each letter belongs to one chain")
        alphabet.update(chain)
    last = tuple(map(len, chains))
    states = sorted(product(*(range(n+1) for n in last)), key=sum, reverse=True)
    next_state = {}
    for state in states:
        # Each chain uses its own labels, including one chain of identical q's.
        next_state[state] = {chain[i]: state[:k]+(i+1,)+state[k+1:]
                             for k, (chain, i) in enumerate(zip(chains, state)) if i < len(chain)}
    dims, prepend = {last: 1}, {}
    largest = 0
    for state in states[1:]:
        # Split on the first edge. Relations with nonempty prefix are already
        # imposed in its destination quotient. Only empty-prefix rows remain.
        width = 0
        offset = {}
        for label, dest in next_state[state].items():
            offset[label] = width
            width += dims[dest]
        largest = max(largest, width)
        pivots = {}
        if width:
            for row in prefix_rows(state, next_state, dims, prepend, offset, quartic, model):
                insert(row, range(width), pivots, model)
                if len(pivots) == width:
                    break

        free = [i for i in range(width) if i not in pivots]
        dims[state] = len(free)
        normal = [{} for _ in range(width)]
        if free:
            for index, i in enumerate(free):
                normal[i] = {index: model.one}
            for i in sorted(pivots, reverse=True):
                normal[i] = project_row(((j, -v) for j, v in pivots[i].items()), normal, model.zero)
        for label, dest in next_state[state].items():
            start = offset[label]
            prepend[state, label] = normal[start:start+dims[dest]]
    return dims[(0,)*len(chains)], len(states), largest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cubic-only", action="store_true",
                        help="check the 138600-path cubic quotient by direct elimination")
    if parser.parse_args().cubic_only:
        paths = paths_with_chains((3, 2, 1, 1))
        forms = cubic_forms(paths)
        check(forms.shape == (138600, 7741), "direct cubic quotient of the larger projection")
        print("3+2+1+1 cubic rank and quotient dimension:", len(paths)-forms.shape[1], forms.shape[1])
        return
    model, quartic = projection_model()
    # A proper interval with a nonzero quotient checks the basis maps against
    # direct elimination, including a repeated letter and a two-letter chain.
    control = ((0, 1), (2,), (7, 7))
    paths = sorted(p for p in set(permutations((0, 1, 2, 7, 7))) if p.index(0) < p.index(1))
    forms = cubic_forms(paths)
    dim = forms.shape[1]-quartic_rank(paths, forms, quartic, model)
    check(dim == 7 and suffix_dimension(control, quartic, model)[0] == dim,
          "nonzero five-letter control against direct elimination")
    print("five-letter control, dimension", dim, flush=True)

    chains = ((0, 1, 2), (3, 4), (5, 6), (7,)*4)
    result = suffix_dimension(chains, quartic, model)
    check(result == (0, 180, 145), "three-plus-two-plus-two suffix quotient")
    print("3+2+2 dimension, states, maximum columns:", *result, flush=True)

    larger = ((0, 1, 2), (3, 4), (5,), (6,), (7,)*4)
    result = suffix_dimension(larger, quartic, model)
    check(result == (0, 240, 559), "three-plus-two-plus-one-plus-one suffix quotient")
    print("3+2+1+1 dimension, states, maximum columns:", *result, flush=True)
    # Read each whole path backwards, preserving the original quartic value.
    reverse_chains = tuple(chain[::-1] for chain in larger)
    reverse = suffix_dimension(reverse_chains, lambda word: quartic(word[::-1]), model)
    check(reverse[:2] == result[:2], "three-plus-two-plus-one-plus-one from the opposite end")
    print("3+2+1+1 reversed dimension, states, maximum columns:", *reverse, flush=True)


if __name__ == "__main__":
    main()
