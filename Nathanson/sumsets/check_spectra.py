#!/usr/bin/env python3
"""Independent finite arithmetic checks for spectra.py.  Uses no packages.

The comparison implementation enumerates all potential required values
in the last successful sumset, all feasible scalar supports and a direct
finite list of sums of generators of total cost at most the cutoff.
It does not use the minimal-support optimization or the fast recurrence.
"""
from __future__ import annotations
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random
import json

from spectra import Model, PRESETS, parse_points, ints, read_args, execute


def require(t, *args):
    if not t:
        raise AssertionError(args)


def subsets(s):
    s = tuple(s)
    for k in range(len(s) + 1):
        yield from combinations(s, k)


def reference(m, n):
    """Brute force on the normalized group. Includes nonminimal supports."""
    core = tuple(sorted(m.C))
    mods = m.moduli
    e = m.e
    zero = (0,) * len(mods)

    def total(t):
        if not t:
            return zero
        return tuple(sum(col) % k if k else sum(col) for k, col in zip(mods, zip(*t)))

    def times(k, x):
        return total([x] * k)

    @lru_cache(maxsize=None)
    def powers(d, u):
        return frozenset(total(t) for t in combinations_with_replacement(u, d))

    ordinary = [powers(h, core) for h in range(n + 1)]
    if e:
        ambient = product(*(range(k) for k in mods))
        E = set(times(e, x) for x in ambient)
        base = set(times(e, x) for x in core)
        branches = [tuple(sorted(base.union(a))) for a in subsets(E - base)]
    else:
        branches = [()]

    @lru_cache(maxsize=None)
    def extra(h, D, markers):
        # Choose multiplicities of each extra marker, then the scalar
        # letters, then fill the remaining slots by ordinary letters.
        result = set()
        count_ranges = [range(h // j + 1) for j, _ in markers]
        for counts in product(*count_ranges):
            left = h - sum(q * j for q, (j, _) in zip(counts, markers))
            if left < 0:
                continue
            offset = total([times(q, x) for q, (_, x) in zip(counts, markers)])
            for k in range(1 + (left // e if D else 0)):
                if k == 0 and not any(counts):
                    continue
                for y in powers(k, D):
                    for z in ordinary[left - k * e]:
                        result.add(total([offset, y, z]))
        return result - ordinary[h]

    def evaluate(Y):
        m0 = max(Y)
        failed = [j for j in range(2, m0) if j not in Y]
        choices = [ordinary[m0] - ordinary[j] for j in failed]
        six = two = any_free = False
        for w in product(*choices):
            markers = tuple(zip(failed, w))
            if any(extra(h, (), markers) for h in Y):
                continue
            any_free = True
            surviving = None
            for D in branches:
                if e and any(times(e, x) not in powers(j, D) for j, x in markers):
                    continue
                surplus = {(h, z) for h in Y for z in extra(h, D, markers)}
                if not surplus:
                    return "111"
                surviving = surplus if surviving is None else surviving & surplus
            require(surviving is not None, "no scalar branch", mods, core, e, Y)
            if not surviving:
                two = True
        return f"{int(six)}{int(two)}{int(any_free)}"

    for prefix in product((0, 1), repeat=n - 1):
        Y = {1} | {i for i, yes in enumerate(prefix, 2) if yes}
        expected = evaluate(Y)
        actual = m.finite_test(frozenset(Y)).row()
        require(expected == actual, mods, core, e, Y, expected, actual)
    return 2 ** (n - 1)


def cli(*args):
    r = execute(read_args(args))
    json.dumps(r)
    return r


def main():
    counts = Counter()
    for example in ("six", "three"):
        data = cli("--example", example)
        require(data["length"] == 5)
        for bits, row in data["rows"].items():
            b = bits[1] == "1"
            c = bits[2] == "1"
            d = bits[3] == "1"
            exp = f"{int(not c or b)}{int(example=='three' or not (c and d) or b)}1"
            require(row == exp, example, bits, row, exp)
            counts["six_point_profiles"] += 1
    require(cli("--example", "six", "--only", "1,3")["two"])
    require(not cli("--example", "six", "--only", "1,3")["six"])
    for ex in ("six", "three", "sparse", "plane"):
        require(cli("--example", ex, "--only", "1")["two"])
        require(cli("--example", ex, "--omit", "")["six"])
        for args in (("--only", "1,999999999"), ("--omit", "1"), ("--omit", "999999999")):
            require(not cli("--example", ex, *args)["maximum"])
            counts["tail_and_legality"] += 1
    require(cli("--integers", "4,4,4")["rows"] == {"1": "111"})
    require(cli("--integers=-3,-1,13,17")["rows"] == cli("--example", "sparse")["rows"])
    # The four-point formula from StripOptimal.lean.
    for p in range(2, 11):
        n = p
        data = cli("--integers", f"0,1,{p},{p+2}", "--prefix", str(n))
        for bits, row in data["rows"].items():
            ok = all(h + 2 <= p <= h + j and (p != 2 * h + 1 or j > h + 1)
                     for h, u in enumerate(bits, 1) for j, v in enumerate(bits, 1)
                     if h < j and u == "0" and v == "1")
            require(row == ("111" if ok else "000"), p, bits, row)
            counts["four_point_formula"] += 1
    for b, r, t in [(1, 1, 0), (1, 2, 2), (2, 1, 1), (3, 0, 1)]:
        for m in range(2, 8):
            points = {i*m+j for i in range(b+1) for j in range(r+i*t+1)}
            a = Model((0,), frozenset((x,) for x in points))
            for bits, result in a.chart(6):
                ok = all(any(h*r+i*t+1 < m <= k*r+i*t+1 for i in range(h*b))
                         for h, u in enumerate(bits, 1) for k, v in enumerate(bits, 1)
                         if h < k and u == "0" and v == "1")
                require(result.row() == ("111" if ok else "000"), (m,b,r,t), bits, result)
                counts["interval_formula"] += 1
    for d in range(1, 8):
        for middle in subsets(range(1, d)):
            core = frozenset((i,) for i in (0, d, *middle))
            a = Model((0,), core)
            counts["direct_integer_prefixes"] += reference(a, 4)
            n = a.horizon("strip")
            require(n == a.horizon("toric"), d, core, n)
            counts["integer_horizons"] += 1
    for m in (4, 5, 6, 8, 9):
        for mids in subsets(range(1, m)):
            if not 1 <= len(mids) <= 3:
                continue
            core = frozenset((i,) for i in (0, *mids))
            for e in (2, 3, 4):
                a = Model((m,), core, e)
                counts["direct_cyclic_prefixes"] += reference(a, 4)
    rng = Random(260404781)
    for moduli, e in [((6, 2), 2), ((4, 4), 2), ((3, 3), 3), ((8, 2), 4)]:
        pool = list(product(*(range(k) for k in moduli)))
        for _ in range(18):
            core = frozenset(rng.sample(pool, 5))
            a = Model(moduli, core, e)
            counts["direct_product_prefixes"] += reference(a, 5)
    # Test a genuinely strict instance by the independent expansion.
    mods, points, e = PRESETS["six"]
    a = Model(ints(mods), parse_points(points), e)
    counts["direct_six"] += reference(a, 5)
    print(json.dumps(dict(sorted(counts.items())), indent=2))
    print("PASS numerical comparisons", sum(counts.values()))


if __name__ == "__main__":
    main()
