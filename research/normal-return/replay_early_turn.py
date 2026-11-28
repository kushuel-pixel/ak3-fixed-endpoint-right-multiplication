"""Construct and replay an early branch, one official move at a time up to the short exit."""
import argparse
from collections import deque
import json
from pathlib import Path
import re

from replay_deep_return import (
    SOURCE, affine_action, append_moves, commutator, conjugate_factors, conjugation_moves,
    depth_word, five_point_action, image, inverse, reduce_word, replay_prefix, run_images,
)

OPENING = [12] * 5 + [11]
PERIOD = five_point_action((0, 2, 1, 4, 3), (1, 3, 4, 2, 0))
OTHER = five_point_action((0, 1, 3, 4, 2), (2, 3, 1, 4, 0))


def read_word(word, action):
    identity, letters, multiply, _ = action
    return image(word, identity, letters, multiply)


def spellings(action):
    """Use short representatives when substituting the invisible generator copies."""
    identity, letters, multiply, _ = action
    words = {identity: ""}
    queue = deque([identity])
    while queue:
        a = queue.popleft()
        for c, g in letters.items():
            b = multiply(a, g)
            if b not in words:
                words[b] = words[a] + c
                queue.append(b)
    return words


def prefix_plan(f, r, e, k, depth):
    # The seven literal moves have conjugated r by Y X y^5 (upper case = inverse).
    yield inverse("YXyyyyy")
    for g, sign in conjugate_factors(reduce_word(inverse(r), e, k)):
        yield inverse(g)
        yield sign
        yield g
    yield reduce_word(inverse(k) * 14, reduce_word("x", k, "X") * 3)
    h = commutator(k, reduce_word("y", k, "Y"))
    for g, sign in [("YX", 1), (reduce_word("YX", h), -1)]:
        yield inverse(g)
        yield sign
        yield g
    yield commutator(reduce_word(k * 35), "x")
    adjuster = reverse_adjuster = commutator(r, f)
    for _ in range(depth):
        adjuster = commutator(r, adjuster)
        reverse_adjuster = inverse(commutator(r, reverse_adjuster))
    yield reduce_word(adjuster * (180 * 3**depth))
    yield reduce_word(commutator(reverse_adjuster, reduce_word(f, "x", f, "x")) * 3)


def early_moves(f, r, e, k, depth):
    oriented = k if read_word(k, PERIOD) == read_word(depth_word(r, 0), PERIOD) else inverse(k)
    key = commutator(oriented, f * 3)
    left, right = reduce_word("Y", key, "y"), reduce_word("y", key, "Y")
    copies = {"x": reduce_word(left * 2, right), "y": reduce_word((inverse(key) + inverse(right)) * 2)}
    copies.update({c.upper(): inverse(v) for c, v in list(copies.items())})
    reps = spellings(PERIOD)

    def shadow(word):
        short = reps[read_word(word, PERIOD)]
        return reduce_word(*(copies[c] for c in short))

    # Match the old conjugation in every action killing key, and preserve the new exit image.
    def lift_turn(word):
        return conjugation_moves(reduce_word(word, inverse(shadow(word))))

    before = conjugation_moves(shadow("x"))
    after = conjugation_moves(shadow("yXY"))
    yield from OPENING + [13]
    pending = ""
    for op in prefix_plan(f, r, e, k, depth):
        if isinstance(op, str):
            pending = reduce_word(op, pending)
            continue
        yield from lift_turn(pending)
        pending = ""
        yield from before
        yield 4 if op == 1 else 5
        yield from after
    yield from lift_turn(pending)


def check_period(f, r, moves, old=False):
    """No sampling: a cached transition table checks every intermediate second row."""
    identity, letters, mul, inv = PERIOD
    a, b = read_word(f, PERIOD), read_word(r, PERIOD)
    transitions = {}
    for i, m in enumerate(moves, 1):
        if m not in (4, 5, 10, 11, 12, 13):
            raise ValueError(f"Unexpected first-row operation at step {i}")
        if (b, m) not in transitions:
            t = run_images((a, b), [m], letters, mul, inv)[1]
            transitions[b, m] = (t, t != identity and mul(t, t) == identity)
        b, involution = transitions[b, m]
        if not involution:
            if old:
                power = b
                for d in range(1, 61):
                    if power == identity:
                        return i, m, d
                    power = mul(power, b)
            raise ValueError(f"Period changed at step {i}")
    return b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=0)
    parser.add_argument("--moves-json", type=Path, help="export the literal prefix followed by the fixed suffix")
    args = parser.parse_args()
    if args.depth < 0:
        parser.error("depth must be nonnegative")
    src = SOURCE.read_text()
    words = dict(re.findall(r'def (\w+) : Word := literal "([xXyY]+)"', src))
    f, r, e, a, b = (words[k + "Word"] for k in "freab")
    suffix = list(map(int, re.findall(r"\.m(\d+)", re.search(r"def backwardMoves : List Move := \[([^\]]+)\]", src)[1])))
    k = depth_word(r, args.depth)
    # Compare the two signs at the first write, then test the conjugation branch.
    _, letters, mul, inv = PERIOD
    start = (read_word(f, PERIOD), read_word(r, PERIOD))
    at_six = run_images(start, OPENING, letters, mul, inv)
    plus = run_images(at_six, [4], letters, mul, inv)
    minus = run_images(at_six, [5], letters, mul, inv)
    fork = run_images(at_six, [13], letters, mul, inv)
    if plus != minus or fork != (start[0], read_word(e, PERIOD)):
        raise ValueError("Incorrect comparison of the seventh moves")
    old = check_period(f, r, append_moves(reduce_word(inverse(r), e, k)), old=True)
    moves = list(early_moves(f, r, e, k, args.depth))
    seen = check_period(f, r, moves)
    second = replay_prefix(f, r, moves)
    if seen != read_word(e, PERIOD) or seen != read_word(second, PERIOD):
        raise ValueError("The complete exit permutation disagrees")
    tests = {
        "period": PERIOD, "seven": affine_action(7, -1), "five": affine_action(5, 2),
        "ten": affine_action(5, -1), "probe": five_point_action(), "eleven": affine_action(11, 9),
        "mirror": affine_action(11, -1), "triple": affine_action(5, 3), "other": OTHER,
    }
    results = {}
    for name, action in tests.items():
        _, letters, mul, inv = action
        start = (read_word(f, action), read_word(second, action))
        target = (read_word(a, action), read_word(b, action))
        results[name] = run_images(start, suffix, letters, mul, inv) == target
        if results[name] != (name != "other"):
            raise ValueError(f"Unexpected agreement in {name}")
    if args.moves_json:
        args.moves_json.write_text(json.dumps(moves + suffix, separators=(",", ":")) + "\n")
    print(json.dumps({"depth": args.depth, "old_first_departure": old, "prefix_moves": len(moves),
                      "right_writes_before_exit": sum(m in (4, 5) for m in moves),
                      "every_prefix_period_two": True, "free_exit_equal": second == e,
                      "total_moves": len(moves) + len(suffix), "endpoint_agreement": results}))


if __name__ == "__main__":
    main()
