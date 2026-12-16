"""Snapshot checks, using only the Python standard library."""

import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify_inputs():
    entries = (ROOT / "verification/SHA256SUMS").read_text(encoding="utf-8").splitlines()
    listed = set()
    for row in entries:
        digest, path = row.split("  ")
        file = ROOT / path
        require(path not in listed, f"duplicate manifest entry {path}")
        listed.add(path)
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f"wrong SHA-256 for {path}")
    actual = {p.relative_to(ROOT).as_posix()
              for p in (ROOT / "verification/small_k").glob("*certificate.json*")}
    require(actual == listed and len(actual) == 3, "expected exactly three certificate inputs")
    print("SHA-256 matched all three certificates")


def verify_named(report):
    expected = re.findall(r"^#print axioms (\S+)$", (LEAN / "Audit.lean").read_text(encoding="utf-8"), re.M)
    require(len(expected) == len(set(expected)) == 70, "expected 70 distinct audit targets")
    actual = {}
    for row in report.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", row)
        require(match, f"unrecognized audit output {row!r}")
        name, ax = match.groups()
        require(name not in actual, f"duplicate target {name}")
        deps = frozenset(ax.split(", ")) if ax else frozenset()
        require(deps <= ALLOWED, f"unapproved dependency for {name} — {deps - ALLOWED}")
        actual[name] = deps
    require(set(actual) == set(expected), f"targets differ — {set(actual) ^ set(expected)}")
    return actual


def verify_library(report):
    rows = report.splitlines()
    require(rows, "missing library audit output")
    summary = re.fullmatch(r"Library audit passed for (\d+) modules, (\d+) declarations, (\d+) theorem entries", rows[-1])
    require(summary, "missing library summary")
    modules = {"GaussianBAI"}
    for p in (LEAN / "GaussianBAI").rglob("*.lean"):
        mod = ".".join(p.relative_to(LEAN).with_suffix("").parts)
        if mod != "GaussianBAI.K4.Replay":
            modules.add(mod)
    expected = {"module " + name for name in modules}
    require(len(rows) - 1 == len(expected) == int(summary[1]), "module count mismatch")
    require(set(rows[:-1]) == expected, f"incorrect import coverage — {set(rows[:-1]) ^ expected}")
    require(int(summary[2]) >= int(summary[3]) >= 70, "invalid declaration totals")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, nargs=2, metavar=("NAMED", "LIBRARY"))
    args = parser.parse_args()
    if args.audit:
        named, library = (f.read_text(encoding="utf-8") for f in args.audit)
        baseline = (ROOT / "audit/AXIOMS.txt").read_text(encoding="utf-8")
        require(verify_named(named) == verify_named(baseline), "axiom sets differ from the recorded snapshot")
        verify_library(library)
        print("All 70 named declarations matched the snapshot. Library coverage matched the source tree.")
    else:
        verify_inputs()


if __name__ == "__main__":
    main()
