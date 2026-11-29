"""Test a conjugator on three oriented cycles, or find simultaneous witnesses."""
import argparse
from collections import deque
from dataclasses import dataclass

LETTERS = "xyXY"


def canonical(triple):
    """A cycle has three equivalent ways to choose its first point."""
    return min(triple, triple[1:] + triple[:1], triple[2:] + triple[:2])


def reverse(triple):
    return canonical(triple[::-1])


def move(perm, triple):
    return canonical(tuple(perm[p] for p in triple))


@dataclass(frozen=True)
class Row:
    x: tuple
    y: tuple
    source: tuple
    target: tuple

    def generators(self):
        return (self.x, self.y, tuple(map(self.x.index, range(len(self.x)))),
                tuple(map(self.y.index, range(len(self.y)))))


# Rows use d = (i+l) mod 3. Each tuple for x or y gives the image of each point.
ROWS = (
    Row((2, 4, 5, 6, 1, 0, 3), (1, 2, 3, 4, 5, 6, 0), (0, 5, 1), (2, 4, 6)),
    Row((2, 3, 5, 6, 7, 1, 4, 0), (1, 2, 0, 4, 5, 3, 6, 7), (0, 1, 2), (3, 4, 5)),
    Row((1, 3, 4, 5, 0, 2), (1, 2, 0, 4, 5, 3), (0, 2, 1), (3, 4, 5)),
)


def test_word(word):
    for d, row in enumerate(ROWS):
        perms = dict(zip(LETTERS, row.generators()))
        cycle = row.source
        for letter in reversed(word):
            cycle = move(perms[letter], cycle)
        if cycle == row.target:
            result = "j = 1 mod 3"
        elif cycle == reverse(row.target):
            result = "j = 2 mod 3"
        else:
            result = "no inner exponent"
        print(f"d = {d}: {cycle}, {result}")


def orbit(row):
    cycles = [row.source]
    index = {row.source: 0}
    steps = []
    perms = row.generators()
    for cycle in cycles:
        neighbors = []
        for perm in perms:
            other = move(perm, cycle)
            if other not in index:
                index[other] = len(cycles)
                cycles.append(other)
            neighbors.append(index[other])
        steps.append(neighbors)
    return steps, index[row.target], index[reverse(row.target)]


def simultaneous():
    """Breadth-first enumeration of the joint orbit under prepended letters."""
    tables, forward, backward = zip(*(orbit(row) for row in ROWS))
    first = (0, 0, 0)
    queue = deque([first])
    parent = {first: None}
    while queue:
        state = queue.popleft()
        steps = zip(*(table[pos] for table, pos in zip(tables, state)))
        for letter, neighbor in zip(LETTERS, steps):
            if neighbor not in parent:
                parent[neighbor] = (state, letter)
                queue.append(neighbor)
    print("Individual orbit sizes:", *(len(table) for table in tables))
    print("Joint orbit size:", len(parent))
    for j, state in ((1, forward), (2, backward)):
        if state not in parent:
            print(f"j = {j} mod 3: no simultaneous witness")
            continue
        letters = []
        while state != first:
            state, letter = parent[state]
            letters.append(letter)
        print(f"j = {j} mod 3: {''.join(letters)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("word", nargs="?", help="conjugator in x, y, X, Y; capitals denote inverses")
    mode.add_argument("--search", action="store_true", help="enumerate the joint orbit")
    args = parser.parse_args()
    if args.search:
        simultaneous()
    elif any(letter not in LETTERS for letter in args.word):
        parser.error("use only x, y, X, Y")
    else:
        test_word(args.word)


if __name__ == "__main__":
    main()
