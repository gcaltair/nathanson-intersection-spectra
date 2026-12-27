#!/usr/bin/env python3
"""Rebuild every local proof in a new directory. Python 3.9+, standard library."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
VERSION = "4.37.1"
COMMIT = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
PARTS = sorted(p.name for p in BASE.iterdir() if (p / "targets.txt").is_file())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env):
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    out = proc.stdout
    if out.strip():
        print(out.rstrip(), flush=True)
    if proc.returncode != 0:
        raise SystemExit(f"Command failed ({proc.returncode}): {' '.join(cmd)}")
    return out


def resolve(part):
    root = BASE / part
    order, visiting, imports = {}, set(), set()
    def visit(name):
        if name.split('.')[0] in ("Init", "Std", "Lean"):
            return
        if name.startswith("Mathlib."):
            imports.add(name)
            return
        if not re.fullmatch(r"\w+(?:\.\w+)*", name):
            raise ValueError(f"Invalid module {name!r}")
        if name in order:
            return
        if name in visiting:
            raise ValueError(f"Cyclic imports at {name}")
        visiting.add(name)
        file = Path(*name.split('.')).with_suffix(".lean")
        text = (root / file).read_text(encoding="utf-8")
        for dep in re.findall(r"^(?:public )?import +([^\s]+)", text, re.M):
            visit(dep)
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if re.search(r"\b(?:sorry|admit|native_decide|sorryAx|implemented_by|run_tac)\b"
                     r"|^\s*(?:private +)?(?:axiom|unsafe|opaque|extern)\s", code, re.M):
            raise ValueError(f"Review restricted declaration in {file}")
        order[name] = file
        visiting.remove(name)
    for name in (root / "targets.txt").read_text().split():
        visit(name)
    extra = {p.relative_to(root) for p in root.rglob("*.lean")} - set(order.values())
    if extra:
        raise ValueError(f"Unreferenced source files in {part}: {extra}")
    return order, imports


def libraries(path, imports):
    if not imports:
        return []
    p = path.resolve()
    main = p / ".lake/build/lib/lean"
    missing = [m for m in imports if not (main / Path(*m.split('.')).with_suffix('.olean')).is_file()]
    if missing:
        raise SystemExit("Missing mathlib modules. See README.md. First missing: " + sorted(missing)[0])
    if (p / ".git").exists():
        head = subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"], text=True).strip()
        if head != COMMIT:
            raise SystemExit(f"Expected mathlib {COMMIT}, found {head}")
        print("mathlib4", head, flush=True)
    return [main, *sorted((p / ".lake/packages").glob("*/.lake/build/lib/lean"))]


AUDIT = r"""
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods : Array Name := ##MODS##
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut found := 0
  let mut ds := 0
  let mut thms := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if mods.contains m then
      found := found + 1
      let data := env.header.moduleData[i]!
      let mut nt := 0
      for c in data.constants do
        let n := c.name
        if c.isTheorem then nt := nt + 1
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do
          throwError "Unexpected axiom dependencies in {n}, {ax}"
      ds := ds + data.constants.size
      thms := thms + nt
      IO.println s!"{m} {data.constants.size} declarations, {nt} theorem entries"
  unless found == mods.size do throwError "Imported {found} local modules, expected {mods.size}"
  IO.println s!"AUDIT PASS {found} modules, {ds} kernel declarations, {thms} theorem entries."
"""

def check(part, args):
    root = BASE / part
    order, imports = resolve(part)
    libs = libraries(args.mathlib, imports)
    with tempfile.TemporaryDirectory(prefix="proof-check-") as build:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([build, *map(str, libs)])
        env["LEAN_NUM_THREADS"] = "1"
        env["LEAN_ABORT_ON_PANIC"] = "1"
        env.pop("LEAN_SRC_PATH", None)
        version = run(["lean", "--version"], root, env)
        if f"version {VERSION}," not in version:
            raise SystemExit(f"Lean {VERSION} required")
        print(f"Project {part}. Fresh build of {len(order)} modules.", flush=True)
        audited = 0
        for i, (mod, file) in enumerate(order.items(), 1):
            out = Path(build) / file.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            digest = hashlib.sha256((root / file).read_bytes()).hexdigest()
            print(f"[{i}/{len(order)}] {file.as_posix()} sha256={digest}", flush=True)
            log = run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                       "-o", str(out), str(file)], root, env)
            if "sorryAx" in log or "declaration uses 'sorry'" in log or not out.is_file():
                raise SystemExit(f"Proof check failed in {file}")
            for dep in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log):
                other = {a.strip() for a in dep.split(',') if a.strip()} - AXIOMS
                if other:
                    raise SystemExit(f"Nonstandard axioms {other}")
                audited += 1
            audited += log.count("does not depend on any axioms")
            if args.replay:
                print(f"Replaying {mod} with leanchecker-paranoid", flush=True)
                run(["leanchecker-paranoid", "-v", mod], root, env)
        # Inspect every kernel declaration exported by the local modules in
        # this same fresh build, including generated and private theorems.
        if part == "sumsets":
            print("Collecting transitive axiom dependencies from all local modules.", flush=True)
            mods = "#[" + ", ".join("`" + m for m in order) + "]"
            header = "import Lean\n" + "".join(f"import {m}\n" for m in order)
            code = header + AUDIT.replace("##MODS##", mods)
            (Path(build) / "AuditAll.lean").write_text(code, encoding="utf-8")
            out = run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
                       "AuditAll.lean"], build, env)
            if f"AUDIT PASS {len(order)} modules," not in out:
                raise SystemExit("Missing all-module audit report")
        if not audited:
            raise SystemExit("Expected at least one #print axioms report")
        print(f"PASS {part}, {len(order)} modules, {audited} axiom reports", flush=True)


def main():
    pa = argparse.ArgumentParser(description=__doc__)
    pa.add_argument("parts", nargs="*", metavar="PART", help="default all, choices " + ", ".join(PARTS))
    pa.add_argument("--mathlib", type=Path, default=BASE / ".lake/packages/mathlib",
                    help="path to a local mathlib4 checkout with compiled imports")
    pa.add_argument("--imports", action="store_true", help="only print external mathlib modules")
    pa.add_argument("--replay", action="store_true", help="also replay each module using leanchecker-paranoid")
    args = pa.parse_args()
    parts = args.parts or PARTS
    if not set(parts) <= set(PARTS):
        pa.error("Valid parts: " + ", ".join(PARTS))
    if args.imports:
        print(" ".join(sorted(set().union(*(resolve(p)[1] for p in parts)))))
        return
    for part in parts:
        check(part, args)


if __name__ == "__main__":
    main()
