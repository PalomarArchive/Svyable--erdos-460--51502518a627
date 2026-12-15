#!/usr/bin/env python3
"""Independent scalar/incident overlap replay; optional exact Lean audit."""
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

def require(test, message):
    if not test:
        raise RuntimeError(message)

def check(n, lo, hi):
    owners = []
    rejected = set()
    for a in range(1, min(hi + 1, n)):
        if gcd(n, n - a) != 1:
            continue
        if any(gcd(n - b, n - a) != 1 for b in owners):
            rejected.add(a)
        else:
            owners.append(a)
    targets = [a for a in range(lo, min(hi + 1, n)) if gcd(n, n - a) == 1]
    rows = [{a for a in targets if b < a and gcd(n-b, n-a) != 1} for b in owners]
    w = lambda items: sum((Fraction(1, a) for a in items), Fraction(0))
    seen, overlap = set(), Fraction(0)
    for row in reversed(rows):
        overlap += w(seen & row)
        seen |= row
    direct = sum((Fraction(max(0, sum(a in row for row in rows) - 1), a)
                  for a in targets), Fraction(0))
    raw = sum(map(w, rows), Fraction(0))
    uncovered = w(set(targets) - seen)
    require(direct == overlap, "wrong duplicate weight")
    require(seen == rejected.intersection(targets), "wrong greedy incidence")
    require(raw == w(seen) + overlap, "wrong decomposition")
    require(uncovered == w(targets) + overlap - raw, "wrong recovery")
    return raw > w(targets) and uncovered > 0

def lean_audit():
    source = Path(__file__).with_name("OwnerOverlap460.lean")
    declarations = (
        "mass_or_add_and", "covered_add_uncovered", "raw_eq_cover_add_overlap",
        "mass_le_of_hit_subset", "accepted_ge_of_overlap_credit",
        "accepted_ge_of_greedy_owner_overlap",
    )
    require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s",
                          source.read_text(), re.M), "proof escape")
    require("version 4.36.0," in subprocess.check_output(["lean", "--version"], text=True),
            "unexpected toolchain")
    with TemporaryDirectory() as tmp:
        shutil.copyfile(source, Path(tmp) / source.name)
        log = subprocess.check_output(
            ["lean", "-DwarningAsError=true", "-o", "OwnerOverlap460.olean", source.name],
            cwd=tmp, text=True)
        for d in declarations:
            prefix = "'Erdos460.OwnerOverlap." + d + "'"
            m = re.search(re.escape(prefix) + r" depends on axioms: \[(.*?)\]", log, re.S)
            if m:
                axioms = {x.strip() for x in m[1].split(",")}
                require(axioms <= {"propext", "Quot.sound", "Classical.choice"}, d)
            else:
                require(prefix + " does not depend on any axioms" in log, d)
        subprocess.run(["leanchecker", "OwnerOverlap460"], cwd=tmp,
                       env={**os.environ, "LEAN_PATH": tmp}, check=True)
        print(log, end="")
        print("Independent leanchecker exit 0")

def main():
    anchors = list(range(2, 501))
    for primes in ([2,3,5], [2,3,5,7], [2,3,5,7,11]):
        anchors.extend(t * prod(primes) for t in range(1, 13))
    total, strict = 0, 0
    for n in anchors:
        for lo, hi in ((1, 0), (1, 5), (4, 16), (11, 32), (19, 64), (37, 120)):
            strict += check(n, lo, hi)
            total += 1
    require(strict > 0, "missing strict overlap-credit control")
    print(f"{total} exact cases; {strict} where raw charge exceeded demand despite accepted mass")
    if sys.argv[1:] == ["--lean"]:
        lean_audit()
    else:
        require(not sys.argv[1:], "usage: check-owner-overlap.py [--lean]")

if __name__ == "__main__":
    main()
