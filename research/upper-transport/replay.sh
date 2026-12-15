#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/Transport.lean" "$tmp/Transport.lean"
(cd "$tmp"
 lean -DwarningAsError=true -o Transport.olean Transport.lean | tee "$tmp/axioms.log"
 LEAN_PATH="$tmp" leanchecker Transport
)
python3 - "$tmp/axioms.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
names={"synchronized_block","scaled_distortion","deep_unit","deep_forced",
       "aligned_band_iff","forward_force","backward_force","disagreement_fringe",
       "aligned_weight_bounds"}
found={}
for name, group in re.findall(r"'Erdos460UpperTransport\.(\w+)' depends on axioms: \[([^\]]*)\]",s):
    if name in found:
        raise SystemExit("duplicate audit "+name)
    found[name]=set(x.strip() for x in group.split(",") if x.strip())
if set(found)!=names or any(v-{"propext","Classical.choice","Quot.sound"} for v in found.values()):
    raise SystemExit("axiom audit failed: "+repr(found))
print("PASS nine named standard-axiom audits")
PY
python3 "$here/check.py" > "$tmp/normal.log"
python3 -O "$here/check.py" > "$tmp/optimized.log"
diff -u "$tmp/normal.log" "$tmp/optimized.log"
cat "$tmp/normal.log"
