#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
cd "$dir/../.."
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
lean --version | tee /dev/stderr | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' >/dev/null
test "$(git hash-object research/AcquisitionFixedPoint.lean)" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp lean-toolchain research/AcquisitionFixedPoint.lean "$dir"/{CommonTail,Valley}.lean "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH="$tmp"
  if grep -nE '\b(sorry|admit|axiom|native_decide)\b' ./*.lean; then exit 1; fi
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > base.log
  for name in CommonTail Valley; do
    lean -DwarningAsError=true -o "$name.olean" "$name.lean" | tee "$name.log"
    leanchecker -v "$name"
  done
  python3 - <<'PY'
from pathlib import Path
import re
names = set("forced row compare_rows tail_split common_tail first center flank total_mono center_weight valley".split())
seen = set()
for mod in ["CommonTail", "Valley"]:
    log = Path(mod+".log").read_text()
    for name, ax in re.findall(r"'Erdos460\.Acquisition\.CommonTail\.(\w+)' depends on axioms: \[([^\]]*)\]", log):
        if name in seen or set(map(str.strip, ax.split(','))) - {"propext","choice","Classical.choice","Quot.sound"}:
            raise SystemExit((name,ax))
        seen.add(name)
if seen != names:
    raise SystemExit(str(names ^ seen))
print("PASS eleven named axiom audits")
PY
)
python3 "$dir/check.py" > "$tmp/regular"
python3 -O "$dir/check.py" > "$tmp/optimized"
diff -u "$tmp/regular" "$tmp/optimized"
cat "$tmp/regular"
