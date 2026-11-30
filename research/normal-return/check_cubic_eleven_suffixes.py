"""Compute interval relation quotients by suffixes of chain shuffles."""
import argparse
from collections import defaultdict
from itertools import permutations, product

from check_cubic_eleven_projections import (cubic_forms, cubic_pivots, interval_rows, paths_with_chains,
                                            projection_model, quartic_rank)
from check_cubic_mixed_triples import check
from check_cubic_thirty_three_octets import add_to, insert, project_row


def prefix_rows(state, next_state, dims, prepend, offset, coefficient, model, quintic_max_q):
    """Rows from relations starting at this state, acting on an arbitrary suffix basis vector."""
    paths = [(state, ())]
    max_length = 4 if quintic_max_q is None else 5
    for length in range(1, max_length+1):
        paths = [(dest, path+((src, label),)) for src, path in paths
                 for label, dest in next_state[src].items()]
        if length < 3:
            continue
        groups = defaultdict(list)
        for dest, path in paths:
            if dims[dest]:
                # All length-3 coefficients for this destination are the same nonzero scalar.
                if length == 3:
                    value = model.one
                else:
                    word = tuple(label for _, label in path)
                    # This count is the same for all terms having this destination.
                    if length == 5 and word.count(7) > quintic_max_q:
                        continue
                    value = coefficient(word)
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


def suffix_reduction(chains, coefficient, model, quintic_max_q=None):
    """Compute the quotient at each state and the maps that prepend its outgoing letters."""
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
            rows = prefix_rows(state, next_state, dims, prepend, offset, coefficient, model, quintic_max_q)
            for row in sorted(rows, key=len):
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
    return dims, next_state, prepend, largest


def suffix_dimension(chains, coefficient, model, quintic_max_q=None):
    dims, _, _, largest = suffix_reduction(chains, coefficient, model, quintic_max_q)
    return dims[(0,)*len(chains)], len(dims), largest


def check_both_ends(name, chains, coefficient, model, expected, quintic_max_q=None):
    for reverse in (False, True):
        # Reversing each path must preserve its original interval coefficient.
        ordered = tuple(chain[::-1] for chain in chains) if reverse else chains
        value = (lambda word: coefficient(word[::-1])) if reverse else coefficient
        result = suffix_dimension(ordered, value, model, quintic_max_q)
        end = "reversed" if reverse else "forward"
        check(result == expected, f"{name} {end} quotient")
        print(name, end, "dimension, states, maximum columns:", *result, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cubic-only", action="store_true",
                      help="check the cubic quotients of the 138600- and 207900-path projections")
    mode.add_argument("--quintic-max-q", type=int, choices=(0, 2),
                      help="also impose length-5 rows with at most this many q letters on 2+2+2+1")
    args = parser.parse_args()
    if args.cubic_only:
        cases = (((3, 2, 1, 1), 138600, 333900, 112840, 7741),
                 ((2, 2, 2, 1), 207900, 480060, 157080, 13176))
        for sizes, count, cubics, quartics, expected in cases:
            paths = paths_with_chains(sizes)
            check(len(paths) == len(set(paths)) == count, "distinct paths in the cubic projection")
            rows = interval_rows(paths, 3)
            check(len(rows) == cubics, "number of cubic interval rows")
            rank = len(cubic_pivots(rows))
            check(count-rank == expected, "direct cubic quotient dimension")
            # Sorting the interval respects each chain and picks one path in each row.
            ordered = sum(a <= b <= c <= d for path in paths
                          for a, b, c, d in zip(path, path[1:], path[2:], path[3:]))
            check(ordered == quartics, "number of quartic interval rows")
            if sizes == (2, 2, 2, 1):
                q_triples = [group for group in rows if group[0][1] == (7, 7, 7)]
                check(all(len(group) == 1 for group in q_triples), "each q,q,q row kills an individual path")
                killed = {group[0][0] for group in q_triples}
                check((len(killed), count-len(killed)) == (40320, 167580), "paths with and without q,q,q")
                counts = [0]*5
                for path in paths:
                    for a, b, c, d, e in zip(path, path[1:], path[2:], path[3:], path[4:]):
                        if a <= b <= c <= d <= e:
                            counts[(a, b, c, d, e).count(7)] += 1
                check((counts[0], sum(counts[:3]), sum(counts)) == (1575, 24465, 43995),
                      "number of quintic rows by q content")
            print("+".join(map(str, sizes)), "cubic rank and quotient dimension:", rank, count-rank, flush=True)
            del rows
        return
    model, coefficient = projection_model(verify_quintics=args.quintic_max_q is not None)
    pairs = ((0, 1), (2, 3), (4, 5), (6,), (7,)*4)
    if args.quintic_max_q is not None:
        limit = args.quintic_max_q
        expected = (104, 270, 759) if limit == 0 else (77, 270, 567)
        check_both_ends(f"2+2+2+1 length 5, q limit {limit}", pairs, coefficient, model, expected, limit)
        return
    # A proper interval with a nonzero quotient checks the basis maps against
    # direct elimination, including a repeated letter and a two-letter chain.
    control = ((0, 1), (2,), (7, 7))
    paths = sorted(p for p in set(permutations((0, 1, 2, 7, 7))) if p.index(0) < p.index(1))
    forms = cubic_forms(paths)
    dim = forms.shape[1]-quartic_rank(paths, forms, coefficient, model)
    check(dim == 7 and suffix_dimension(control, coefficient, model)[0] == dim,
          "nonzero five-letter control against direct elimination")
    print("five-letter control, dimension", dim, flush=True)

    chains = ((0, 1, 2), (3, 4), (5, 6), (7,)*4)
    result = suffix_dimension(chains, coefficient, model)
    check(result == (0, 180, 145), "three-plus-two-plus-two suffix quotient")
    print("3+2+2 dimension, states, maximum columns:", *result, flush=True)

    larger = ((0, 1, 2), (3, 4), (5,), (6,), (7,)*4)
    for name, chains, expected in (("3+2+1+1", larger, (0, 240, 559)),
                                   ("2+2+2+1", pairs, (114, 270, 875))):
        check_both_ends(name, chains, coefficient, model, expected)


if __name__ == "__main__":
    main()
