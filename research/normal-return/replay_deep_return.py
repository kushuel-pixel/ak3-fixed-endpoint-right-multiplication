"""Construct an official AK(3) list and replay its prefix exactly in the free group."""
import argparse
from collections import deque
import json
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[2] / "proof" / "AK3SSevenWords.lean"
SECOND_CONJ = {"x": 10, "X": 11, "y": 12, "Y": 13}


def inverse(word):
    return word[::-1].swapcase()


def push_right(row, c):
    if row and row[-1] == c.swapcase():
        row.pop()
    else:
        row.append(c)


def reduce_word(*words):
    row = []
    for word in words:
        for c in word:
            push_right(row, c)
    return "".join(row)


def commutator(a, b):
    return reduce_word(a, b, inverse(a), inverse(b))


def depth_word(r, depth):
    d = commutator(r, "y" * 12)
    lift_y = reduce_word(d, "X", inverse(d), "x")
    lift_x = reduce_word(r, inverse(lift_y) * 5, "x", lift_y * 5, "X")
    word = lift_y
    for _ in range(depth):
        word = commutator(inverse(lift_x), reduce_word(word * 3))
    return word


def conjugate_factors(word):
    """Record signed conjugates of f while reducing in <x,y | X y^3 x = y^4>.

    A pinch A^m can be replaced by B^m. The difference A^m B^-m is the
    product of A^j (A B^-1) A^-j in descending order j=m-1,...,0.
    The current prefix conjugates every such difference.
    """
    stack = ""
    for c in word:
        if stack.endswith(c.swapcase()):
            stack = stack[:-1]
            continue
        if c in "xX":
            before_y = stack.rstrip("yY")
            if before_y.endswith(c.swapcase()):
                prefix = before_y[:-1]
                run = stack[len(before_y):]
                size, other = (3, 4) if c == "x" else (4, 3)
                count, rem = divmod(len(run), size)
                if rem == 0:
                    letter = run[0]  # an empty run was freely cancelled above
                    left = c.swapcase() + letter * size + c
                    right = letter * other
                    sign = 1 if c == "x" else -1
                    conjugator = "" if c == "x" else "x"
                    if letter == "Y":
                        sign = -sign
                        conjugator = reduce_word(right, conjugator)
                    for j in reversed(range(count)):
                        yield reduce_word(prefix, left * j, conjugator), sign
                    stack = reduce_word(prefix, right * count)
                    continue
        stack += c
    if stack:
        raise ValueError(f"Nonempty HNN remainder of length {len(stack)}")


def append_moves(word):
    """Keep f fixed. In frame g the second row stores g^-1 accumulator g."""
    frame = ""
    for g, sign in conjugate_factors(word):
        change = reduce_word(inverse(g), frame)
        yield from (SECOND_CONJ[c] for c in reversed(change))
        yield 4 if sign == 1 else 5
        frame = g
    yield from (SECOND_CONJ[c] for c in reversed(frame))


def replay_prefix(f, r, moves):
    """Literal moves on the second row; free reduction at both ends of a deque."""
    row = deque(r)
    for m in moves:
        if m in (4, 5):
            for c in f if m == 4 else inverse(f):
                push_right(row, c)
        else:
            c = "xXyY"[m - 10]
            if row and row[0] == c.swapcase():
                row.popleft()
            else:
                row.appendleft(c)
            push_right(row, c.swapcase())
    return "".join(row)


def magnus_mul(a, b):
    result = {}
    for u, i in a.items():
        for v, j in b.items():
            if len(u) + len(v) <= 3:
                result[u + v] = result.get(u + v, 0) + i * j
    return {w: n for w, n in result.items() if n}


def magnus_inv(a):
    # (1+t)^-1 = 1-t+t^2-t^3 in the truncated associative algebra.
    t = {w: -n for w, n in a.items() if w}
    result = {"": 1}
    power = t
    for _ in range(3):
        for w, n in power.items():
            result[w] = result.get(w, 0) + n
        power = magnus_mul(power, t)
    return {w: n for w, n in result.items() if n}


def run_images(pair, moves, letters, multiply, invert):
    a, b = pair
    for m in moves:
        if m == 0:
            a = invert(a)
        elif m == 1:
            b = invert(b)
        elif m in (2, 3):
            a = multiply(a, b if m == 2 else invert(b))
        elif m in (4, 5):
            b = multiply(b, a if m == 4 else invert(a))
        else:
            g = letters["xXyY"[(m - 6) % 4]]
            if m < 10:
                a = multiply(multiply(g, a), invert(g))
            else:
                b = multiply(multiply(g, b), invert(g))
    return a, b


def image(word, identity, letters, multiply):
    value = identity
    for c in word:
        value = multiply(value, letters[c])
    return value


def affine_action(modulus, slope):
    """Affine permutations t ↦ at+b; Y is translation by one."""
    def multiply(a, b):
        return a[0] * b[0] % modulus, (a[1] + a[0] * b[1]) % modulus

    def invert(a):
        reciprocal = pow(a[0], -1, modulus)
        return reciprocal, (-reciprocal * a[1]) % modulus

    letters = {"x": (slope % modulus, 0), "y": (1, 1)}
    for c in "xy":
        letters[c.upper()] = invert(letters[c])
    return (1, 0), letters, multiply, invert


def five_point_action(x=(0, 2, 3, 4, 1), y=(1, 2, 3, 4, 0)):
    identity = tuple(range(5))

    def multiply(a, b):
        return tuple(a[i] for i in b)

    def invert(a):
        return tuple(a.index(i) for i in identity)

    letters = {"x": x, "y": y}
    for c in "xy":
        letters[c.upper()] = invert(letters[c])
    return identity, letters, multiply, invert


def conjugation_moves(word):
    return [SECOND_CONJ[c] for c in reversed(word)]


def replay(depth, output, power, mixed, feedback=False, polygon=False, joint=False):
    polygon = polygon or joint
    feedback = feedback or polygon
    mixed = mixed or feedback
    src = SOURCE.read_text()
    words = dict(re.findall(r'def (\w+) : Word := literal "([xXyY]+)"', src))
    raw = re.search(r"def backwardMoves : List Move := \[([^\]]+)\]", src).group(1)
    suffix = [int(m) for m in re.findall(r"\.m(\d+)", raw)]
    f, r, e, a, b = (words[name] for name in ("fWord", "rWord", "eWord", "aWord", "bWord"))
    k = depth_word(r, depth)
    prefix = list(append_moves(reduce_word(inverse(r), e, k)))
    second = replay_prefix(f, r, prefix)
    if second != reduce_word(e, k) or second == e:
        raise ValueError("Incorrect free-group prefix")
    extra = []
    if power or mixed:
        if mixed:
            g = reduce_word(inverse(k) * 14, reduce_word("x", k, "X") * 3)
        else:
            g = reduce_word((k if power > 0 else inverse(k)) * abs(power))
        extra = conjugation_moves(g)
        second = replay_prefix(f, second, extra)
        if second != reduce_word(g, e, k, inverse(g)):
            raise ValueError("Incorrect conjugation before the fixed suffix")
    if feedback:
        h = commutator(k, reduce_word("y", k, "Y"))
        w = "YX"
        wh = reduce_word(w, h)
        repair = (conjugation_moves(inverse(w)) + [4] + conjugation_moves(inverse(h))
                  + [5] + conjugation_moves(wh))
        actual = replay_prefix(f, second, repair)
        if actual != reduce_word(second, w, f, inverse(w), wh, inverse(f), inverse(wh)):
            raise ValueError("Incorrect two-multiplication repair")
        second = actual
        extra.extend(repair)
    if polygon:
        adjuster = commutator(r, f)
        for _ in range(depth):
            adjuster = commutator(r, adjuster)
        bridge = commutator(reduce_word(k * 35), "x")
        correction = reduce_word(adjuster * (180 * 3**depth))
        frames = [bridge, correction]
        if joint:
            reverse_adjuster = commutator(r, f)
            for _ in range(depth):
                reverse_adjuster = inverse(commutator(r, reverse_adjuster))
            square = reduce_word(f, "x", f, "x")
            frames.append(reduce_word(commutator(reverse_adjuster, square) * 3))
        for frame in frames:
            moves = conjugation_moves(frame)
            actual = replay_prefix(f, second, moves)
            if actual != reduce_word(frame, second, inverse(frame)):
                raise ValueError("Incorrect conjugation in the polygon route")
            second = actual
            extra.extend(moves)
    free_exit_miss = second != e
    # The fixed suffix itself can be replayed in the free group from Q.
    literal_letters = {c: c for c in "xXyY"}
    if run_images((f, e), suffix, literal_letters, reduce_word, inverse) != (a, b):
        raise ValueError("Incorrect fixed suffix")

    mags = {c: {"": 1, c: 1} for c in "xy"}
    for c in "xy":
        mags[c.upper()] = magnus_inv(mags[c])
    results = {}
    for name, identity, letters, mul, inv in [
        ("magnus_degree_3", {"": 1}, mags, magnus_mul, magnus_inv),
        ("dihedral_order_14", *affine_action(7, -1)),
        ("affine_mod_5", *affine_action(5, 2)),
        ("dihedral_order_10", *affine_action(5, -1)),
        ("five_point_probe", *five_point_action()),
        ("affine_mod_11", *affine_action(11, 9)),
        ("reflection_mod_11", *affine_action(11, -1)),
        ("triple_mod_5", *affine_action(5, 3)),
        ("five_point_period", *five_point_action((0, 2, 1, 4, 3), (1, 3, 4, 2, 0))),
    ]:
        actual = run_images(tuple(image(w, identity, letters, mul) for w in (f, second)),
                            suffix, letters, mul, inv)
        target = tuple(image(w, identity, letters, mul) for w in (a, b))
        results[name] = actual == target
    expected = {"dihedral_order_14": power % 7 == 4,
                "affine_mod_5": power % 5 == 2, "dihedral_order_10": power % 5 == 3}
    if mixed:
        expected = dict.fromkeys(expected, True)
    expected["five_point_probe"] = feedback
    expected["affine_mod_11"] = polygon or (not mixed and power % 11 == 8)
    if polygon:
        expected["reflection_mod_11"] = True
        expected["triple_mod_5"] = joint
    if feedback:
        expected["five_point_period"] = False
    if depth >= 3:
        expected["magnus_degree_3"] = True
    for name, value in expected.items():
        if results[name] != value:
            raise ValueError(f"Unexpected endpoint agreement for {name}")
    if output is not None:
        output.write_text(json.dumps(prefix + extra + suffix, separators=(",", ":")) + "\n")
    if joint:
        correction = "joint"
    elif polygon:
        correction = "polygon"
    elif feedback:
        correction = "feedback"
    else:
        correction = "mixed" if mixed else power
    print(json.dumps({"depth": depth, "correction": correction, "prefix_moves": len(prefix), "correction_moves": len(extra),
                      "suffix_moves": len(suffix),
                      "right_multiplications": sum(2 <= m <= 5 for m in prefix + extra + suffix),
                      "total_moves": len(prefix) + len(extra) + len(suffix), "depth_word_length": len(k),
                      "exact_prefix_replay": True, "free_exit_miss": free_exit_miss, "endpoint_agreement": results}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--moves-json", type=Path, help="write the full chronological move list")
    correction = parser.add_mutually_exclusive_group()
    correction.add_argument("--mixed", action="store_true", help="use the two-factor correction")
    correction.add_argument("--feedback", action="store_true",
                            help="follow the mixed conjugation with the two-multiplication repair")
    correction.add_argument("--polygon", action="store_true",
                            help="include both the finite crossing and the integer-line correction")
    correction.add_argument("--joint", action="store_true",
                            help="also correct the multiplication-by-three action on five points")
    correction.add_argument("--power", type=int, default=0, help="conjugate the second row by k to this power before the suffix")
    args = parser.parse_args()
    if args.depth < 0:
        parser.error("--depth must be nonnegative")
    replay(args.depth, args.moves_json, args.power, args.mixed, args.feedback, args.polygon, args.joint)
