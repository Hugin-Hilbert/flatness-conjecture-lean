#!/usr/bin/env python3
"""Materialize the pinned TS sources for Lean 4.32.0 without vendoring upstream."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import DEVNULL, check_output, run
import hashlib
import os

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
URL = "https://github.com/jbaelaw/tarski-seidenberg-lean-20261011.git"
REV = "994053f73b57405cff423f7efb9406aa71e5b321"
CACHE = ROOT / ".build/qe-source.git"
FILES = ["TS.lean", *[f"TS/{m}.lean" for m in (
    "Cells", "Closure", "Induction", "Main", "Neighbors", "Param",
    "PseudoDiv", "RealPoly", "Semialg", "Step",
)]]
IMPORTS = {
    "RealPoly": [
        "Mathlib.Topology.Algebra.Polynomial",
        "Mathlib.Analysis.Calculus.Deriv.Polynomial",
        "Mathlib.Analysis.Calculus.Deriv.MeanValue",
        "Mathlib.Analysis.Calculus.LocalExtr.Rolle",
        "Mathlib.Analysis.Polynomial.Basic",
        "Mathlib.Data.Sign.Basic",
        "Mathlib.Tactic.Linarith",
    ],
    "PseudoDiv": [
        "Mathlib.Algebra.Polynomial.Derivative",
        "Mathlib.Algebra.Polynomial.EraseLead",
        "Mathlib.Tactic.LinearCombination",
        "Mathlib.Tactic.Ring",
    ],
    "Semialg": [
        "Mathlib.Data.Real.Basic",
        "Mathlib.Data.Sign.Basic",
        "Mathlib.Algebra.Ring.Subring.Basic",
        "Mathlib.Data.Set.Lattice",
        "Mathlib.Data.Fintype.Pi",
    ],
    "Main": [
        "Mathlib.Algebra.MvPolynomial.Equiv",
        "Mathlib.RingTheory.MvPolynomial.Basic",
    ],
}


def cached(repo):
    return repo.is_dir() and run(
        ["git", "-C", repo, "cat-file", "-e", REV + "^{commit}"],
        stderr=DEVNULL,
    ).returncode == 0


def get_source(explicit):
    if explicit is not None:
        if not cached(explicit):
            raise SystemExit(f"Missing TS commit {REV} in {explicit}")
        return explicit
    for repo in (CACHE, ROOT / ".build/tarski"):
        if cached(repo):
            return repo
    CACHE.parent.mkdir(exist_ok=True)
    run(["git", "init", "--bare", "--quiet", CACHE], check=True)
    run(["git", "-C", CACHE, "fetch", "--depth=1", URL, REV], check=True)
    return CACHE


def render(repo, path):
    s = check_output(["git", "-C", repo, "show", REV + ":" + path]).decode()
    s = s.replace("mem_ofPred_eq", "mem_setOf_eq").replace(
        "degree_sub_lt_left", "degree_sub_lt"
    )
    stem = Path(path).stem
    if stem in IMPORTS:
        s = "".join(f"import {name}\n" for name in IMPORTS[stem]) + s.removeprefix(
            "import Mathlib\n"
        )
    return s.encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, help="an existing Git checkout for offline builds")
    args = parser.parse_args()
    hashes = {}
    for line in (HERE / "sources.sha256").read_text().splitlines():
        h, path = line.split()
        hashes[path] = h
    missing = []
    for path in FILES:
        dest = HERE / path
        if not dest.exists():
            missing.append(path)
        elif digest(dest.read_bytes()) != hashes[path]:
            raise SystemExit(f"Local changes detected, leaving {dest} untouched")
    if not missing:
        return
    repo = get_source(args.repo)
    for path in missing:
        data = render(repo, path)
        if digest(data) != hashes[path]:
            raise SystemExit(f"Unexpected hash after adapting {path}")
        dest = HERE / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        tmp = dest.with_suffix(f".tmp-{os.getpid()}")
        tmp.write_bytes(data)
        tmp.replace(dest)
    print(f"Prepared {len(missing)} TS sources at {REV}")


if __name__ == "__main__":
    main()
