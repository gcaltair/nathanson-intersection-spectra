"""Independent checks for toric.holes. Run with python3 test_toric.py."""
from itertools import product, combinations_with_replacement

from toric import holes


def direct(moduli, core, last=None):
    """Literal sumsets, through last or until stabilization in a finite group."""
    if last is None and not all(moduli):
        raise ValueError("Give a finite search horizon for an infinite group")

    def add(a, b):
        return tuple((x + y) % m if m else x + y for x, y, m in zip(a, b, moduli))

    summands = set(core)
    order = 1
    out = {}
    while last is None or order <= last:
        more = {add(a, c) for a in summands for c in core}
        if summands == more:
            break
        if order >= 2:
            found = {x for x in more - summands if all(add(x, c) in more for c in core)}
            if found:
                out[order] = found
        order += 1
        summands = more
    return out


def subsets(coords):
    """Every subset of the grid containing its origin."""
    a, *rest = product(*coords)
    for mask in range(1 << len(rest)):
        yield frozenset([a] + [x for i, x in enumerate(rest) if mask >> i & 1])


def compare(moduli, core, last=None):
    actual = holes(moduli, core)
    through = None if last is None else max(last, max(actual, default=0))
    expect = direct(moduli, core, through)
    if actual != expect:
        raise AssertionError((moduli, core, actual, expect))


def short_reference(moduli, core):
    """Reference implementation of ToricShort.short_holes, without completion.
    Intended only for small short-zero bounds.
    """
    from math import prod

    axes = [i for i, m in enumerate(moduli) if m == 0]
    width = max((max(x[i] for x in core) - min(x[i] for x in core)
                 for i in axes), default=0)
    bound = prod(m for m in moduli if m)
    for _ in axes:
        step = 2 * width + 1
        bound *= step
        width *= step
    zero = (0,) * len(moduli)
    letters = sorted(core - {zero})
    n = len(letters)

    def read(b):
        v = (sum(z[i] * t for t, z in zip(b, letters)) for i in range(len(moduli)))
        return tuple(x % m if m else x for x, m in zip(v, moduli))

    forbidden = []
    seen = {zero}

    def has_divisor(b):
        return any(all(u <= v for u, v in zip(w, b)) for w in forbidden)

    for k in range(1, bound+1):
        novel = set()
        for word in combinations_with_replacement(range(n), k):
            b = tuple(word.count(i) for i in range(n))
            if has_divisor(b):
                continue
            y = read(b)
            if y in seen:
                forbidden.append(b)
            else:
                novel.add(y)
        if not novel:
            break
        seen.update(novel)
    out = {}
    # X_0 is omitted as its presence is already sufficient for shortening.
    options = [{w[i]-1 for w in forbidden if w[i]} for i in range(n)]
    for b in product(*options):
        if sum(b) >= 3 and not has_divisor(b) and all(
                has_divisor(b[:i] + (b[i]+1,) + b[i+1:]) for i in range(n)):
            out.setdefault(sum(b)-1, set()).add(read(b))
    return out


def main():
    n = 0
    for moduli in [(8,), (2, 3), (2, 2, 2), (1, 4)]:
        for c in subsets(map(range, moduli)):
            compare(moduli, c)
            n += 1
    special = frozenset({(0, 0), (1, 0), (19, 0), (7, 1), (9, 1), (18, 1)})
    compare((20, 2), special)
    print("Finite groups, all orders:", n+1)
    n = 0
    for c in subsets([range(9)]):
        compare((0,), c, 9)
        n += 1
    for c in subsets([range(4), range(2)]):
        compare((0, 2), c, 7)
        n += 1
    print("Rank one, through the strip horizon:", n)
    n = 0
    for c in subsets([range(2)]*2):
        compare((0, 0), c, max(2, 20*(len(c)-1)))
        n += 1
    print("Planar unit square, through the coordinate bound:", n)
    n = 0
    for axes in [(range(3),)*2, (range(2),)*3]:
        for c in subsets(axes):
            compare((0,)*len(axes), c, 9)
            n += 1
    print("Rank two and three, through at least 9:", n)
    # Product with a full interval in Z or with a full finite group:
    # hC is a product, so the expected holes can be computed for all h.
    tests = [(0,), (0, 0), (2,), (0, 2)]
    for tail in tests:
        spans = [range(m or 2) for m in tail]
        generated = [range(m or 3) for m in tail]
        c = frozenset(product([0, 1, 4, 5], *spans))
        expected = {2: set(product([3, 7], *generated))}
        actual = holes((0, *tail), c)
        if actual != expected:
            raise AssertionError((tail, actual, expected))
    print("Explicit product families, all orders:", len(tests))
    mixed = [
        ((0, 0), [(0, 0), (2, 0), (0, 3), (4, 1), (0, 2), (1, 3), (-5, -2)]),
        ((0, 0, 6), [(0, 0, 0), (-2, 0, 4), (2, 2, 2), (2, 0, 0), (0, 2, 2)]),
        ((8, 0), [(0, 0), (0, -9), (4, -18), (6, -27), (2, -9)]),
        ((0, 0, 0), [(0, 0, 0), (-1, 1, -2), (-4, 4, -8), (-5, 5, -10)]),
        ((0, 1, 0), [(0, 0, 0), (4, 0, 0), (1, 0, 0), (5, 0, 0)]),
    ]
    for m, c in mixed:
        compare(m, frozenset(c), 12)
    print("Negative, redundant or torsion coordinates, through at least 12:", len(mixed))
    examples = [
        ((0, 0), frozenset(product(range(2), repeat=2))),
        ((0,), frozenset((x,) for x in (0, 1, 4, 5))),
        ((0,), frozenset((x,) for x in (0, 1, 8, 10))),
        ((0, 2), frozenset({(0, 0), (0, 1), (1, 1), (4, 0)})),
        ((7,), frozenset({(0,), (1,), (4,)})),
        ((2, 3), frozenset({(0, 0), (1, 0), (1, 1)})),
        ((20, 2), special),
    ]
    for m, c in examples:
        expected = short_reference(m, c)
        actual = holes(m, c)
        if actual != expected:
            raise AssertionError((m, c, actual, expected))
    print("Independent short-word test, all orders:", len(examples))
    print("PASS toric")


if __name__ == "__main__":
    main()
