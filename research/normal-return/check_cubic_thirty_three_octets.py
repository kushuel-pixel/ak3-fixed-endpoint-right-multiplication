"""Check rooted eight-letter Lie quotients over F_(3^62) using the length 3–5 cubes."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache, partial
from itertools import combinations, islice, permutations, zip_longest
from pathlib import Path

from check_cubic_mixed_triples import F31, Paths, check, compositum
from check_cubic_thirty_three import normalized_paths


def add_to(row, key, term, zero):
    value = row.get(key, zero)+term
    if value == zero:
        row.pop(key, None)
    else:
        row[key] = value


def project_row(terms, before, zero):
    """Take normal forms of the suffix following the first letter of every term."""
    row = {}
    for word, coefficient in terms:
        for key, value in before[word].items():
            add_to(row, key, coefficient*value, zero)
    return row


def insert(row, columns, pivots, model):
    for key in columns:
        coefficient = row.pop(key, None)
        if coefficient is None:
            continue
        if key not in pivots:
            inverse = model.one/coefficient
            pivots[key] = {k: v*inverse for k, v in row.items()}
            return
        for k, v in pivots[key].items():
            add_to(row, k, -coefficient*v, model.zero)


def substitute(row, pivots, zero):
    # Substituted pivot tails already contain only free columns.
    for key in list(row):
        if key in pivots:
            coefficient = row.pop(key)
            for k, v in pivots[key].items():
                add_to(row, k, -coefficient*v, zero)


def remaining_relations(chosen, cubes, before, last):
    """Relations with empty left context; all other rows come from a shorter suffix."""
    if 3 <= len(chosen)+1 <= 5:
        # A cube containing last can reach this endpoint only with empty right context.
        yield ((w, cubes[w]) for w in before)
    for length in range(3, min(5, len(chosen))+1):
        for inner in combinations(chosen, length):
            generator = [(w, cubes[w]) for w in permutations(inner)]
            for suffix in permutations(sorted(set(chosen)-set(inner))):
                yield ((w+suffix+(last,), value) for w, value in generator)


def quotient_dimension(model, cubes, top_rows=None, *, top_matrix=None):
    """Return the codimension of the chosen top rows and the width after reducing all shorter suffixes."""
    last = 7
    forms = {(last,): {(last,): model.one}}
    for length in range(1, 8):
        for chosen in combinations(range(7), length):
            # Nonempty left contexts are accounted for by prefixing a letter
            # to each normal form already computed on the smaller suffix.
            before = {}
            for p in permutations(chosen):
                before[p+(last,)] = {(p[0],)+w: v for w, v in forms[p[1:]+(last,)].items()}
            columns = sorted({key for row in before.values() for key in row})
            pivots = {}
            for i, terms in enumerate(remaining_relations(chosen, cubes, before, last)):
                if length == 7 and top_rows is not None and i not in top_rows:
                    continue
                row = project_row(terms, before, model.zero)
                if length == 7 and top_matrix is not None:
                    top_matrix[i] = [row.get(key, model.zero) for key in columns]
                insert(row, columns, pivots, model)
                if len(pivots) == len(columns):
                    break
            dimension = len(columns)-len(pivots)
            if length == 7:
                return dimension, len(columns)
            if dimension == 0:
                forms.update((p, {}) for p in before)
            else:
                for key in sorted(pivots, reverse=True):
                    substitute(pivots[key], pivots, model.zero)
                for p, row in before.items():
                    substitute(row, pivots, model.zero)
                    forms[p] = row


@lru_cache(maxsize=1)
def field_model():
    field, q, z = compositum([2, 1, 1], F31)
    return Paths(field), q, [z**(3**i) for i in range(31)]


def check_octet(indices, top_rows=None):
    model, q, conjugates = field_model()
    roots = [conjugates[i] for i in indices]
    if len(indices) == 6:
        roots.append(q**3)
    roots.append(q)
    paths = (p for length in range(1, 6) for p in permutations(range(8), length)
             if 7 not in p or p[-1] == 7)
    cubes = {p: value for p, _, value in normalized_paths(model, roots, paths)}
    if top_rows is not None:
        missing, width = quotient_dimension(model, cubes, top_rows)
        if missing == 0:
            return 0, width
        print("degree-31 indices", indices, "selected rows span", width-missing, "of", width,
              "columns, running full reduction", flush=True)
    return quotient_dimension(model, cubes)


def canonical_indices(indices):
    # The lexicographically first translate starts at one of the given labels.
    return min(tuple(sorted((i-j) % 31 for i in indices)) for j in indices)


def progression_octets():
    # Translation of exponents is induced by a power of the square Frobenius;
    # steps d and -d describe translates of the same unordered progression.
    octets = []
    for length in (7, 6):
        unique = set()
        for step in range(1, 16):
            indices = tuple(sorted((i*step) % 31 for i in range(length)))
            unique.add(canonical_indices(indices))
            octets.append(indices)
        check(len(unique) == 15, "distinct arithmetic-progression orbits")
    return octets


def remaining_octets():
    done = {canonical_indices(p) for p in progression_octets()}

    def by_length(length):
        for others in combinations(range(1, 31), length-1):
            indices = (0,)+others
            if indices not in done and canonical_indices(indices) == indices:
                yield indices

    for pair in zip_longest(by_length(7), by_length(6)):
        yield from (indices for indices in pair if indices is not None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--indices", type=int, nargs="+",
                           help="six degree-31 labels with both quadratic roots, or seven with q alone")
    selection.add_argument("--batch", type=int, nargs=2, metavar=("START", "COUNT"),
                           help="a zero-based slice of the 108546 non-progression orbits")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--try-top-minor", action="store_true",
                        help="try the saved 140 rows first, then use the full reduction if needed")
    args = parser.parse_args()
    if args.indices is not None:
        if len(set(args.indices)) != len(args.indices) or len(args.indices) not in (6, 7) or not all(
                0 <= i < 31 for i in args.indices):
            parser.error("use six or seven different indices from 0 to 30")
        octets = [tuple(sorted(args.indices))]
    elif args.batch is not None:
        start, count = args.batch
        if start < 0 or count < 1 or start+count > 108546:
            parser.error("choose a positive count within the 108546 remaining orbits")
        octets = list(islice(remaining_octets(), start, start+count))
        check(len(octets) == count, "orbit batch coverage")
    else:
        octets = progression_octets()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    top_rows = None
    if args.try_top_minor:
        path = Path(__file__).with_name("cubic_thirty_three_top_rows.txt")
        top_rows = frozenset(map(int, path.read_text().split()))
        check(len(top_rows) == 140 and min(top_rows) >= 0, "saved top-row indices")
    with ProcessPoolExecutor(args.jobs) as pool:
        for indices, (dimension, width) in zip(octets, pool.map(partial(check_octet, top_rows=top_rows), octets)):
            print("degree-31 indices", indices, "top columns", width, "rooted Lie dimension", dimension, flush=True)
            if args.indices is None and args.batch is None:
                check(dimension == 0, "arithmetic-progression octet")
    print("checked", len(octets), "orbits")


if __name__ == "__main__":
    main()
