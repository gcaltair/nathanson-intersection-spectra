"""Exact holes of a finite core in Z^r times a finite abelian group.

The public entry point is holes(moduli, core). All arithmetic uses integers.
An elimination order on a finite commutative presentation gives the unique
preferred presentation of each sum. Completeness is checked before use.
The file test_toric.py compares the implementation with direct enumeration.
"""

from __future__ import annotations

from collections import deque
from itertools import combinations
from math import gcd
from typing import Iterable

Point = tuple[int, ...]
Word = tuple[int, ...]
Equation = tuple[Word, Word]


def _coordinates(moduli: Point, points: tuple[Point, ...]) -> tuple[Point, tuple[Point, ...]]:
    """Remove constant coordinates and common factors. Translate to nonnegative
    coordinates, preserving equality of sums of the same length.
    """
    mods, cols = [], []
    for m, a in zip(moduli, zip(*points)):
        g = gcd(m, *a)
        if not g or (m and g == m):
            continue
        v = tuple(x // g for x in a)
        if m:
            m //= g
            # Take representatives starting immediately after the largest gap.
            s = sorted(set(v))
            start = max(zip(s, s[1:] + [s[0] + m]), key=lambda uv: uv[1] - uv[0])[1]
            v = tuple((x - start) % m for x in v)
        else:
            low = min(v)
            v = tuple(x - low for x in v)
        # Reflection also preserves all these equalities.
        peak = max(v)
        if 2 * sum(v) > peak * len(v):
            v = tuple(peak - x for x in v)
        mods.append(m)
        cols.append(v)
    return tuple(mods), tuple(zip(*cols)) if cols else ((),) * len(points)


def _unit(n: int, i: int, exponent: int = 1) -> Word:
    return (0,) * i + (exponent,) + (0,) * (n - i - 1)


class _Rule:
    """Replace left by right. The support is the set of letters required."""

    __slots__ = ("left", "right", "required", "delta", "mask")

    def __init__(self, left: Word, right: Word):
        self.left, self.right = left, right
        self.required = tuple((i, t) for i, t in enumerate(left) if t)
        self.delta = tuple((i, b-a) for i, (a, b) in enumerate(zip(left, right)) if a != b)
        self.mask = sum(1 << i for i, _ in self.required)

    def applies(self, w: Word) -> bool:
        for i, t in self.required:
            if w[i] < t:
                return False
        return True


def _normal(w: Word, rules: Iterable[_Rule]) -> Word:
    """Take a whole batch of disjoint copies of an applicable rule."""
    a = list(w)
    while True:
        for r in rules:
            for i, t in r.required:
                if a[i] < t:
                    break
            else:
                k = min(a[i] // t for i, t in r.required)
                for i, d in r.delta:
                    a[i] += k * d
                break
        else:
            return tuple(a)


def _overlap(p: _Rule, q: _Rule) -> Equation:
    """The two one-step reducts of the componentwise maximum."""
    a = list(p.right)
    b = list(q.right)
    for i, t in q.required:
        if t > p.left[i]:
            a[i] += t - p.left[i]
    for i, t in p.required:
        if t > q.left[i]:
            b[i] += t - q.left[i]
    return tuple(a), tuple(b)


def _key(w: Word, k: int) -> tuple:
    # All auxiliaries precede the X block. Within each X degree, the
    # smallest word maximizes the multiplicity of the zero letter.
    return sum(w[:k]), w[:k], sum(w[k:]), -w[k], w[k+1:]


def _cancel(a: Word, b: Word) -> Equation:
    # The presented monoid embeds into an abelian group.
    return tuple(max(0, x-y) for x, y in zip(a, b)), tuple(max(0, y-x) for x, y in zip(a, b))


def _complete(equations: list[Equation], k: int) -> tuple[_Rule, ...]:
    """Commutative binomial completion with an antichain of left sides."""
    todo = deque(equations)
    rules = []
    while todo:
        a, b = todo.popleft()
        a, b = _normal(a, rules), _normal(b, rules)
        if a == b:
            continue
        a, b = _cancel(a, b)
        if _key(a, k) < _key(b, k):
            a, b = b, a
        r = _Rule(a, b)
        keep = []
        for q in rules:
            if r.applies(q.left):
                # Dropping q loses no leading monomial. Reinsert its
                # equation for any consequence not covered by r.
                todo.appendleft((q.left, q.right))
            else:
                keep.append(q)
                if r.mask & q.mask:
                    todo.append(_overlap(r, q))
        rules = [r, *keep]
    return tuple(rules)


def _signature(w: Word, m: Point, points: tuple[Point, ...]) -> Point:
    """Image in N × Z^r × T of an augmented word, in compressed coordinates."""
    k = len(m) + 1
    value = list(w[1:k])
    for n, p in zip(w[k:], points):
        if n:
            for j, c in enumerate(p):
                value[j] += n * c
    return (w[0] + sum(w[k:]), *(x % t if t else x for x, t in zip(value, m)))


def _check(equations: list[Equation], rules: tuple[_Rule, ...], m: Point,
           points: tuple[Point, ...]) -> None:
    """Verify the final presentation independently of queue bookkeeping."""
    k = len(m) + 1
    n = k + len(points)
    for r in rules:
        a, b = r.left, r.right
        if len(a) != n or len(b) != n or min(*a, *b) < 0 or _key(a, k) <= _key(b, k):
            raise ArithmeticError("Invalid rewriting orientation")
        if _signature(a, m, points) != _signature(b, m, points):
            raise ArithmeticError("Rule changes the represented sum or length")
    for a, b in equations:
        if _normal(a, rules) != _normal(b, rules):
            raise ArithmeticError("Initial equation does not join")
    for p, q in combinations(rules, 2):
        if not p.mask & q.mask:
            # Disjoint left sides commute, since both steps fit in the sum.
            continue
        # Recompute from the common multiple without calling _overlap.
        w = tuple(map(max, p.left, q.left))
        a, b = list(w), list(w)
        for i, d in p.delta:
            a[i] += d
        for i, d in q.delta:
            b[i] += d
        if _normal(tuple(a), rules) != _normal(tuple(b), rules):
            raise ArithmeticError("Critical pair does not join")


def _pure_rules(moduli: Point, points: tuple[Point, ...]) -> tuple[_Rule, ...]:
    m, compressed = _coordinates(moduli, points)
    k = 1 + len(m)
    n = k + len(points)
    # Variables are t, coordinate letters, X_0, ..., X_{|C|-1}.
    equations = [((1,) + a + (0,) * len(points), _unit(n, k+i))
                 for i, a in enumerate(compressed)]
    equations.extend((_unit(n, j+1, t), (0,) * n) for j, t in enumerate(m) if t)
    rules = _complete(equations, k)
    _check(equations, rules, m, compressed)
    return tuple(_Rule(r.left[k:], r.right[k:]) for r in rules if not any(r.left[:k]))


def _corners(rules: tuple[_Rule, ...], size: int) -> Iterable[Word]:
    """Enumerate a finite superset of the maximal standard X-words with
    X_0 absent. Descend only through standard prefixes of the product.
    """
    if size < 2:
        return
    relevant = [r for r in rules if not r.left[0]]
    choices = [set() for _ in range(size)]
    degree = [0] * size
    for r in relevant:
        for i, t in r.required:
            choices[i].add(t - 1)
            degree[i] += 1
    if not all(choices[1:]):
        return
    # Expose highly constrained coordinates early. Test each forbidden
    # divisor as soon as its last nonzero coordinate becomes known.
    order = sorted(range(1, size), key=lambda i: (len(choices[i]), -degree[i]))
    priority = {i: j for j, i in enumerate(order)}
    finish = [[] for _ in order]
    for r in relevant:
        finish[max(priority[i] for i, _ in r.required)].append(r)
    stack = [(0, (0,) * size)]
    while stack:
        j, b = stack.pop()
        i = order[j]
        for value in sorted(choices[i], reverse=True):
            v = b[:i] + (value,) + b[i+1:]
            if any(r.applies(v) for r in finish[j]):
                continue
            if j + 1 == len(order):
                yield v
            else:
                stack.append((j + 1, v))


def _candidates(rules: tuple[_Rule, ...], size: int) -> Iterable[Word]:
    """Check every immediate successor, not just its reducibility."""
    for b in _corners(rules, size):
        if sum(b) < 3:
            continue
        for i in range(1, size):
            extended = b[:i] + (b[i]+1,) + b[i+1:]
            if not _normal(extended, rules)[0]:
                break
        else:
            yield b


def holes(moduli: Point, core: frozenset[Point]) -> dict[int, set[Point]]:
    """Return all nonempty sets {x outside hC : x+C subset (h+1)C}, h>=2.

    A modulus 0 means an integer coordinate, a positive m means Z/m.
    The core contains the origin and uses least nonnegative residues.
    All repeated summands are allowed. For example,

    >>> holes((0,), frozenset((i,) for i in [0, 1, 4, 5])) == {2: {(3,), (7,)}}
    True
    """
    if not isinstance(moduli, tuple) or any(type(m) is not int or m < 0 for m in moduli):
        raise ValueError("Expected a tuple of nonnegative integer moduli")
    zero = (0,) * len(moduli)
    if zero not in core:
        raise ValueError("The centered core must contain zero")
    for a in core:
        if not isinstance(a, tuple) or len(a) != len(moduli) or any(
                type(x) is not int or (m and not 0 <= x < m) for x, m in zip(a, moduli)):
            raise ValueError("Invalid dimension, coordinate or residue")
    points = (zero, *sorted(a for a in core if a != zero))
    rules = _pure_rules(moduli, points)
    out: dict[int, set[Point]] = {}
    for b in _candidates(rules, len(points)):
        x = tuple(sum(t * p[i] for t, p in zip(b, points)) for i in range(len(moduli)))
        x = tuple(z % m if m else z for z, m in zip(x, moduli))
        out.setdefault(sum(b) - 1, set()).add(x)
    return dict(sorted(out.items()))
