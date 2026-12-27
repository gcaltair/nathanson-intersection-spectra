#!/usr/bin/env python3
"""Exact finite arithmetic for Nathanson's Problems 2 and 6 (arXiv v3).

Python 3.10+ with the standard library. Run spectra.py --help for input options.
The Lean proofs cover the mathematical criteria. This CLI is a separate implementation.
A coordinate with modulus 0 denotes the integers.  When e >= 2 an
infinite direct product of groups of order e is understood, with all
listed points zero there. With no such factor, e = 0. If all coordinates
are finite and e = 0 one external integer coordinate is understood.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
from dataclasses import dataclass
from typing import Iterator

Point = tuple[int, ...]
Points = frozenset[Point]


def ints(spec: str) -> tuple[int, ...]:
    return tuple(int(x.strip()) for x in spec.split(",") if x.strip())


def parse_points(spec: str) -> Points:
    return frozenset(ints(x) for x in spec.split(";") if x.strip())


def count_bound(rank: int, diameter: int, size: int, points: int) -> int:
    """CoordinateBound.width. Usually quite far from optimal."""
    b = size
    for _ in range(rank):
        step = 2 * diameter + 1
        b *= step
        diameter *= step
    return max(2, (points - 1) * (b - 1))


def compact(family: set[Points]) -> tuple[Points, ...]:
    """Keep exactly the inclusion-minimal sets."""
    result = []
    for a in sorted(family, key=lambda x: (len(x), sorted(x))):
        if not any(b <= a for b in result):
            result.append(a)
    return tuple(result)


@dataclass(frozen=True)
class Result:
    two: bool
    six: bool
    maximum: bool
    witness: dict | None = None
    attempts: int = 0
    branches: int = 0
    reason: str | None = None

    def row(self) -> str:
        return "".join("1" if b else "0" for b in (self.six, self.two, self.maximum))


class Model:
    """A finite input, normalized by translation and by free coordinate scales."""

    def __init__(self, moduli: tuple[int, ...], core: Points, e: int = 0):
        if not moduli or any(n < 0 for n in moduli):
            raise ValueError("supply one or more nonnegative coordinate moduli")
        if not core or any(len(x) != len(moduli) for x in core):
            raise ValueError("supply a nonempty core with one value per coordinate")
        if e < 0 or e == 1 or (e and 0 in moduli):
            raise ValueError("e must be zero, or at least two with all moduli positive")
        self.moduli, self.e = moduli, e
        self.zero = (0,) * len(moduli)
        core = frozenset(self.add(x, self.zero) for x in core)
        free = [i for i, m in enumerate(moduli) if not m]
        active = [i for i in free if len({x[i] for x in core}) > 1]
        self.active = active
        self.a = min(core, key=lambda x: (x[active[0]], x) if active else x)
        shifted = {self.sub(x, self.a) for x in core}
        self.scale = tuple(
            (math.gcd(*(x[i] for x in shifted)) or 1) if not m else 1
            for i, m in enumerate(moduli)
        )
        self.C = frozenset(tuple(v // g for v, g in zip(x, self.scale)) for x in shifted)
        self.sums = [frozenset([self.zero]), self.C]
        self._E: Points | None = None
        self._power_cache = {}
        self._candidate_cache = {}
        self.base = frozenset(self.mul(e, x) for x in self.C)
        self.record = None

    def add(self, x: Point, y: Point) -> Point:
        return tuple((a + b) % m if m else a + b for a, b, m in zip(x, y, self.moduli))

    def sub(self, x: Point, y: Point) -> Point:
        return tuple((a - b) % m if m else a - b for a, b, m in zip(x, y, self.moduli))

    def mul(self, n: int, x: Point) -> Point:
        return tuple(n * a % m if m else n * a for a, m in zip(x, self.moduli))

    def original(self, n: int, x: Point) -> Point:
        return self.add(self.mul(n, self.a), tuple(g * v for g, v in zip(self.scale, x)))

    @property
    def E(self) -> Points:
        if self._E is None:
            if not self.e:
                self._E = frozenset([self.zero])
            else:
                self._E = frozenset(itertools.product(*(
                    range(0, n, math.gcd(self.e, n)) for n in self.moduli
                )))
        return self._E

    def plus(self, A: Points, B: Points) -> Points:
        return frozenset(self.add(a, b) for a in A for b in B)

    def ensure(self, n: int):
        while len(self.sums) <= n:
            old = self.sums[-1]
            if old == self.sums[-2]:
                self.sums.extend([old] * (n + 1 - len(self.sums)))
                break
            self.sums.append(self.plus(old, self.C))

    def candidates(self, h: int, k: int) -> tuple[Point, ...]:
        """k is the first successful order following a failure h."""
        key = (h, k)
        if key not in self._candidate_cache:
            self.ensure(k)
            target = self.sums[k]
            self._candidate_cache[key] = tuple(sorted(
                x for x in target - self.sums[h]
                if all(self.add(x, y) in target for y in self.sums[k - h])
            ))
        return self._candidate_cache[key]

    def horizon(self, method="auto") -> int:
        size = math.prod(n for n in self.moduli if n)
        rank = len(self.active)
        width = max((max(x[i] for x in self.C) - min(x[i] for x in self.C)
                     for i in self.active), default=0)
        coarse = count_bound(rank, width, size, len(self.C))
        if method == "auto":
            method = "span" if not rank else "strip" if rank == 1 else "toric"
        if method == "span":
            if rank:
                raise ValueError("span stopping requires a finite generated subgroup")
            n = 1
            while True:
                self.ensure(n + 1)
                if self.sums[n] == self.sums[n + 1]:
                    break
                n += 1
            bound = n
        elif method == "toric":
            from toric import holes
            found = holes(self.moduli, self.C)
            n = max(found, default=1) + 1
            bound = n
            if n > coarse:
                raise AssertionError("toric result exceeds the proved coordinate bound")
        else:
            if method == "strip":
                if rank != 1:
                    raise ValueError("strip stopping requires one nonconstant integer coordinate")
                i = self.active[0]
                low = sum(x[i] < width for x in self.C)
                high = sum(x[i] > 0 for x in self.C)
                bound = max(2, width * size + 1 - min(low, high))
            elif method == "coordinate":
                bound = coarse
            else:
                raise ValueError("unknown horizon method")
            n = 2
            for h in range(2, bound):
                if self.candidates(h, h + 1):
                    n = h + 1
        self.record = dict(method=method, horizon=n, before_refinement=bound,
                           coordinate_bound=coarse, rank=rank, width=width)
        return n

    def power(self, D: Points, h: int) -> Points:
        """Scalar supports always include zero."""
        cache = self._power_cache.setdefault(D, [frozenset([self.zero]), D])
        while len(cache) <= h:
            if cache[-1] == cache[-2]:
                return cache[-1]
            cache.append(self.plus(cache[-1], D))
        return cache[h]

    def extensions(self, D: Points, d: int, s: Point) -> Iterator[Points]:
        """Every minimal extension contains at most d new elements."""
        if s in self.power(D, d):
            yield D
            return
        extra = sorted(self.E - D)
        # A representation either uses d new distinct values or at most d−1.
        # In the first case its final value is fixed by the others.
        for r in range(1, min(d - 1, len(extra)) + 1):
            for items in itertools.combinations(extra, r):
                F = D.union(items)
                if s in self.power(F, d):
                    yield F
                if r == d - 1:
                    final = s
                    for a in items:
                        final = self.sub(final, a)
                    if final > items[-1] and final not in D:
                        yield F.union([final])

    def supports(self, w: dict[int, Point]) -> tuple[Points, ...]:
        result = (self.base,)
        for d, x in sorted(w.items()):
            s = self.mul(self.e, x)
            result = compact({F for D in result for F in self.extensions(D, d, s)})
        return result

    def extend(self, rows: list[Points], d: int, points: Points) -> list[Points]:
        """Adjoin points of cost d. Ascending h permits arbitrary repetitions."""
        new = rows.copy()
        for h in range(d, len(new)):
            new[h] = new[h] | self.plus(points, new[h - d])
        return new

    def _choices(self, m: int, success: frozenset[int]):
        self.ensure(m)
        jobs = []
        next_success = m
        for h in range(m - 1, 1, -1):
            if h in success:
                next_success = h
            else:
                values = self.candidates(h, next_success)
                if not values:
                    return
                jobs.append((h, values))
        jobs.sort(key=lambda p: (len(p[1]), p[0]))

        # A failed order can have several witnesses. Retain one. All sums
        # generated by those retained remain compulsory in any realization.
        def visit(n, chosen, rows):
            if n == len(jobs):
                yield chosen, rows
                return
            d, values = jobs[n]
            for x in values:
                new = self.extend(rows, d, frozenset([x]))
                if all(new[i] == self.sums[i] for i in success if i > d):
                    yield from visit(n + 1, {**chosen, d: x}, new)

        yield from visit(0, {}, self.sums[:m + 1])

    def finite_test(self, success: frozenset[int], explain=False) -> Result:
        """Check a finite spectrum exactly, equivalently a prescribed prefix."""
        if 1 not in success or any(h <= 0 for h in success):
            return Result(False, False, False, reason="illegal_orders")
        m = max(success)
        tested = branch_count = 0
        best = None
        has_two = False
        for w, pure in self._choices(m, success):
            tested += 1
            witness = None
            if explain:
                witness = {"normalized": dict(sorted(w.items())),
                           "original": {h: self.original(h, x) for h, x in sorted(w.items())}}
            if not self.e or self.e > m or not w:
                if explain:
                    witness["scalar_step"] = "automatic"
                return Result(True, True, True, witness, tested, branch_count)
            supports = self.supports(w)
            if not supports:
                raise AssertionError("the full scalar image always fits")
            common = None
            defects = []
            for D in supports:
                branch_count += 1
                rows = self.extend(pure, self.e, D)
                bad = {(h, x) for h in success if h >= self.e for x in rows[h] - self.sums[h]}
                if not bad:
                    if explain:
                        witness["single_support"] = sorted(D)
                    return Result(True, True, True, witness, tested, branch_count)
                if explain:
                    defects.append({"support": sorted(D), "extra_at_required_successes": sorted(bad)})
                common = bad if common is None else common & bad
            if explain:
                witness["minimal_supports"] = defects
                witness["common_extras"] = sorted(common)
            if not common:
                if not has_two:
                    best = witness
                has_two = True
            elif best is None:
                best = witness
        return Result(has_two, False, tested > 0, best, tested, branch_count,
                      "no_additive_choice" if not tested else
                      "no_single_clean_support" if has_two else "compulsory_scalar_extras")

    def query(self, n: int, only=None, omit=None, explain=False) -> Result:
        if (only is None) == (omit is None):
            raise ValueError("provide exactly one of only or omit")
        data = frozenset(only if only is not None else omit)
        if any(h <= 0 for h in data):
            raise ValueError("orders must be positive")
        if only is not None:
            after = [h for h in data if h >= n]
            invalid = bool(after) and len(after) != max(after) - n + 1
            success = frozenset(h for h in data if h <= n)
        else:
            invalid = any(h >= n for h in data)
            success = frozenset(range(1, n + 1)) - data
        if invalid:
            return Result(False, False, False, reason="tail_returns")
        return self.finite_test(success, explain)

    def chart(self, n: int):
        for bits in itertools.product("01", repeat=n - 1):
            prefix = "1" + "".join(bits)
            success = frozenset(i + 1 for i, b in enumerate(prefix) if b == "1")
            yield prefix, self.finite_test(success)


SIX = "0,0;1,0;19,0;7,1;9,1;18,1"
PRESETS = {
    "six": ("20,2", SIX, 2),
    "three": ("20,2,3", ";".join(p + ",0" for p in SIX.split(";")), 2),
    "sparse": ("0", "0;1;8;10", 0),
    "intervals": ("0", "0;1;5;6;7", 0),
    "plane": ("0,0", "0,0;1,0;4,0;5,0;0,1;1,1;4,1;5,1", 0)
}


def describe(model: Model, n: int) -> dict:
    return {
        "coordinates": model.moduli, "e": model.e, "shift": model.a,
        "free_scales": model.scale, "normalized_core": sorted(model.C),
        "horizon": model.record, "length": n,
    }


def read_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--example", choices=PRESETS)
    src.add_argument("--integers", help="comma-separated integer set, e.g. 0,1,8,10")
    src.add_argument("--moduli", help="coordinate moduli, with 0 for an integer coordinate")
    parser.add_argument("--points", help="semicolon-separated points x,y;u,v;...")
    parser.add_argument("--e", type=int, help="use the external infinite exponent-e factor")
    parser.add_argument("--method", choices=["auto", "span", "strip", "toric", "coordinate"],
                        default="auto")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--only", help="finite list of successful orders, e.g. 1,3")
    output.add_argument("--omit", help="finite list of failed orders, e.g. 2")
    output.add_argument("--bits", help="test a specified prefix beginning at order 1")
    output.add_argument("--prefix", type=int, help="list all realizable prefixes of this length")
    output.add_argument("--bound", action="store_true", help="return only the horizon")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--explain", action="store_true", help="show one choice and its minimal supports")
    args = parser.parse_args(argv)
    if args.moduli is None and (args.e is not None or args.points is not None):
        parser.error("--e and --points apply only to --moduli")
    if args.moduli is not None and not args.points:
        parser.error("--moduli needs --points")
    if args.bits is not None and (not args.bits or set(args.bits) - {"0", "1"}):
        parser.error("--bits expects a nonempty string of zeros and ones")
    if args.prefix is not None and args.prefix < 1:
        parser.error("--prefix must be positive")
    if args.explain and args.bits is None and args.only is None and args.omit is None:
        parser.error("--explain needs --bits, --only or --omit")
    return args


def get_model(args) -> Model:
    if args.example:
        m, c, e = PRESETS[args.example]
        return Model(ints(m), parse_points(c), e)
    if args.integers is not None:
        return Model((0,), frozenset((i,) for i in ints(args.integers)))
    return Model(ints(args.moduli), parse_points(args.points), args.e or 0)


def execute(args) -> dict:
    m = get_model(args)
    if args.prefix is not None or args.bits is not None:
        n = args.prefix or len(args.bits)
        report = describe(m, n)
        report["scope"] = "prefix"
    else:
        n = m.horizon(args.method)
        report = describe(m, n)
        report["scope"] = "full"
    if args.bound:
        return report
    if args.bits is not None:
        success = frozenset(k + 1 for k, b in enumerate(args.bits) if b == "1")
        result = m.finite_test(success, args.explain)
        report["prefix"] = args.bits
    elif args.only is not None or args.omit is not None:
        only = ints(args.only) if args.only is not None else None
        omit = ints(args.omit) if args.omit is not None else None
        result = m.query(n, only, omit, args.explain)
        report["only" if only is not None else "omit"] = only if only is not None else omit
    else:
        rows = {p: r.row() for p, r in m.chart(n)}
        report["columns"] = ["six", "two", "maximum"]
        report["rows"] = rows
        report["counts"] = [sum(s[i] == "1" for s in rows.values()) for i in range(3)]
        return report
    report.update(result.__dict__)
    return report


def render(r: dict):
    print(f"e = {r['e']}   C = {r['normalized_core']}")
    print(f"shift = {r['shift']}   free scales = {r['free_scales']}")
    if r["scope"] == "full":
        z = r["horizon"]
        print(f"N = {r['length']}   method = {z['method']}")
        print("Every admissible tail has no return to success after a failure from N onwards.")
    else:
        print(f"Prefix through order {r['length']} only. Later orders are unspecified.")
    if "rows" in r:
        print("prefix    P6 P2 max")
        for p, s in r["rows"].items():
            print(f"{p:<9}  {s[0]}  {s[1]}  {s[2]}")
        print("counts    " + "  ".join(map(str, r["counts"])))
    if "two" in r:
        for k, title in (("six", "P6"), ("two", "P2"), ("maximum", "max")):
            print(title, "YES" if r[k] else "NO")
        if r["reason"]:
            print("limitation =", r["reason"])
        if r["witness"] is not None:
            print(json.dumps(r["witness"], ensure_ascii=False, indent=2))


def main(argv=None):
    args = read_args(argv)
    try:
        report = execute(args)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        render(report)


if __name__ == "__main__":
    main()
