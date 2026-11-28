"""Check the necessary planar strip layouts for a four-boundary HNN relation.

A half-edge represents a nonempty interval on a cyclic boundary. Each edge
pairs two intervals in reverse order with opposite stable-letter signs.
Only the Python standard library is needed.
"""
import itertools
import re
from collections import Counter
from functools import lru_cache
from pathlib import Path


def inverse(word):
    return word[::-1].swapcase()


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


def matchings(items):
    if not items:
        yield ()
        return
    i = items[0]
    for k in range(1, len(items)):
        for rest in matchings(items[1:k] + items[k + 1:]):
            yield ((i, items[k]),) + rest


def reduced_maps():
    """All oriented connected spherical maps with four labeled vertices,
    3 to 6 edges, and no face of degree one or two, up to vertex rotations.
    """
    for size in (6, 8, 10, 12):
        pairings = list(matchings(tuple(range(size))))
        for cuts in itertools.combinations(range(1, size), 3):
            ends = (0,) + cuts + (size,)
            degrees = tuple(b - a for a, b in zip(ends, ends[1:]))
            owner = [v for v, n in enumerate(degrees) for _ in range(n)]
            successor = [ends[v] + (i - ends[v] + 1) % degrees[v]
                         for i, v in enumerate(owner)]
            seen = set()
            for edges in pairings:
                if edges in seen:
                    continue
                mate = [0] * size
                for i, j in edges:
                    mate[i], mate[j] = j, i
                face = [successor[j] for j in mate]
                if any(j == i or face[j] == i for i, j in enumerate(face)):
                    continue
                unused = set(range(size))
                faces = 0
                while unused:
                    faces += 1
                    i = next(iter(unused))
                    while i in unused:
                        unused.remove(i)
                        i = face[i]
                if 4 - len(edges) + faces != 2:
                    continue
                reached = {0}
                for _ in range(3):
                    reached |= {owner[mate[i]] for i in range(size) if owner[i] in reached}
                if len(reached) != 4:
                    continue
                for shift in itertools.product(*(range(n) for n in degrees)):
                    rot = [ends[v] + (i - ends[v] + shift[v]) % degrees[v]
                           for i, v in enumerate(owner)]
                    seen.add(tuple(sorted(tuple(sorted((rot[i], rot[j]))) for i, j in edges)))
                yield degrees, edges


def widths(degrees, edges, lengths):
    """Assign each edge a positive width. A loop uses its width twice."""
    owner = [v for v, d in enumerate(degrees) for _ in range(d)]
    ends = [(owner[i], owner[j]) for i, j in edges]
    values = [0] * len(edges)

    def assign(remaining, budget):
        if not remaining:
            if not any(budget):
                yield tuple(values)
            return
        needed = [sum(ends[k].count(v) for k in remaining) for v in range(4)]
        if any(b < n or (n == 0 and b != 0) for b, n in zip(budget, needed)):
            return
        options = []
        for k in remaining:
            low = 1
            high = min(1 + (budget[v] - needed[v]) // ends[k].count(v) for v in ends[k])
            for v in set(ends[k]):
                copies = ends[k].count(v)
                if needed[v] == copies:
                    low = max(low, (budget[v] + copies - 1) // copies)
            if low > high:
                return
            options.append((high - low, k, low, high))
        _, k, low, high = min(options)
        a, b = ends[k]
        for n in range(low, high + 1):
            values[k] = n
            rest = budget.copy()
            rest[a] -= n
            rest[b] -= n
            yield from assign(remaining - {k}, rest)

    yield from assign(set(range(len(edges))), list(lengths))


def check_connected(maps, words):
    lengths = tuple(map(len, words))
    weighted = compatible = 0
    doubled = [s * 2 for s in words]

    @lru_cache(None)
    def matches(a, i, b, j, n):
        return doubled[a][i:i + n] == inverse(doubled[b][j:j + n])

    for degrees, edges in maps:
        owner = [v for v, n in enumerate(degrees) for _ in range(n)]
        for sizes in widths(degrees, edges, lengths):
            weighted += 1
            offsets = [0] * len(owner)
            for (i, j), n in zip(edges, sizes):
                offsets[i] = offsets[j] = n
            used = [0] * 4
            for i, v in enumerate(owner):
                offsets[i], used[v] = used[v], used[v] + offsets[i]
            intervals = [(owner[i], offsets[i], owner[j], offsets[j], n)
                         for (i, j), n in zip(edges, sizes)]
            positions = [0] * 4

            def place(done):
                if len(done) == 4:
                    return 1
                candidates = {}
                for v in set(range(4)) - done:
                    candidates[v] = [e for e in intervals if v in (e[0], e[2])
                                     and {e[0], e[2]} <= done | {v}]
                v = max(candidates, key=lambda x: sum(e[4] for e in candidates[x]))
                total = 0
                for pos in range(lengths[v]):
                    positions[v] = pos
                    if all(matches(a, (i + positions[a]) % lengths[a],
                                   b, (j + positions[b]) % lengths[b], n)
                           for a, i, b, j, n in candidates[v]):
                        total += place(done | {v})
                return total

            compatible += place(set())
    return weighted, compatible


def check_mixed_component(long_word, short_word):
    """Two vertices, unequal lengths, one exceptional face containing the
    other component. A bridge covers the short boundary, a loop the rest.
    Inputs are oriented in opposite heights.
    """
    n = len(short_word)
    difference = len(long_word) - n
    if difference <= 0 or difference % 2:
        raise ValueError("Expected an even positive length difference")
    h = difference // 2
    return sum(a[:n] == inverse(b) and a[n:n + h] == inverse(a[n + h:])
               for a in rotations(long_word) for b in rotations(short_word))


def main():
    source = Path(__file__).with_name("AK3LiftThreeWrites.lean").read_text()
    words = dict(re.findall(r'def (plusSigns|minusSigns|secondSigns) : String := "([xX]+)"', source))
    maps = list(reduced_maps())
    print("Reduced connected maps by number of edges:", dict(sorted(Counter(len(e) for _, e in maps).items())))
    # A labeled three-leaf star, and a bridge plus a loop, must both survive.
    assert check_connected(maps, ("xxX", "X", "X", "x"))[1] > 0
    assert check_mixed_component("xxX", "X") > 0
    for branch in ("plus", "minus"):
        u, v = words[branch + "Signs"], words["secondSigns"]
        assert all(w.count("x") - w.count("X") == 1 for w in (u, v))
        for order, single, triple in (("AAA", u, v), ("BBA", v, u)):
            weighted, compatible = check_connected(maps, (single, inverse(triple), inverse(triple), triple))
            disconnected = check_mixed_component(u, inverse(v))
            print(branch, order, "width assignments", weighted, "connected matches", compatible,
                  "disconnected mixed matches", disconnected)
            if compatible or disconnected:
                raise SystemExit("A sign layout survived; the obstruction does not decide this case.")


if __name__ == "__main__":
    main()
