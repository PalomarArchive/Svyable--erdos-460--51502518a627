#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
TOOLCHAIN="$(cat ../lean-toolchain)"
test "$TOOLCHAIN" = "leanprover/lean4:v4.36.0"
command -v lean >/dev/null
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
lean +"$TOOLCHAIN" -DwarningAsError=true -o "$TMP/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean > "$TMP/parent.log"
LEAN_PATH="$TMP" lean +"$TOOLCHAIN" -DwarningAsError=true -o "$TMP/BinaryWheel.olean" BinaryWheel.lean | tee "$TMP/audit.log"
python3 - "$TMP/audit.log" <<'PY'
import re, sys
s=open(sys.argv[1]).read()
rows=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
if len(rows)+s.count("does not depend on any axioms") != 12:
    raise SystemExit("Wrong axiom count: "+s)
for row in rows:
    if not {x.strip() for x in row.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("Forbidden axiom: "+row)
PY
python3 binary-wheel/replay.py
python3 -O binary-wheel/replay.py
printf 'BUILD_EXIT_0: BinaryWheel, 12 axiom audits, normal and optimized replay\n'
