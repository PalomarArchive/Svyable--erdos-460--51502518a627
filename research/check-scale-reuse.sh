#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
export LEAN_PATH="$out"
lean --version | tee "$out/version"
grep -Fq 'version 4.36.0,' "$out/version"
git rev-parse HEAD
modules=(AcquisitionFixedPoint DyadicToll PackedChallenge ScaleReuse MiddleReuse LateCuts LateHall LateExample AmplifiedCuts)
for m in "${modules[@]}"; do
  f="research/$m.lean"
  if grep -nE '\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern|constant)\b' "$f"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$out/research/$m.olean" "$f" | tee -a "$out/log"
done
python3 - "$out/log" "${modules[@]}" <<'PY'
from pathlib import Path
import re, sys
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(sys.argv[1]).read_text())
names = [n for m in sys.argv[2:] for n in re.findall(
    r"^#print axioms (\S+)",Path(f"research/{m}.lean").read_text(),re.M)]
if sorted(names) != sorted(n.split('.')[-1] for n,_ in reports):
    raise SystemExit('missing axiom reports')
for name, ax in reports:
    if ax and set(map(str.strip, ax.split(','))) - {'propext','Classical.choice','choice','Quot.sound'}:
        raise SystemExit((name,ax))
for name in ('middle_split','remote_budget','rough_leakage','local_sandwich','divergence_iff_local',
             'actual_hit','linear_reuse','moving_band','unbounded_middle_reuse'):
    if 'Erdos460.Packed.Reuse.'+name not in dict(reports):
        raise SystemExit(name)
for name in ('inside','outside','joint_band','all_bounds','divergence_iff_escape',
             'hall','weighted_hall','Example.actual_rows','Example.singleton_failure'):
    if 'Erdos460.Packed.Reuse.Cut.'+name not in dict(reports):
        raise SystemExit(name)
print(len(reports),'declarations audited')
PY
for m in "${modules[@]}"; do leanchecker -v "research.$m"; done
python3 -O research/replay_scale_reuse.py
python3 -B -O research/replay_late_cuts.py
python3 -B -O research/replay_amplified_cuts.py
echo SCALE_REUSE_EXIT=0
