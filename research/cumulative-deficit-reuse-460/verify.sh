#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" -DwarningAsError=true research/cumulative-deficit-reuse-460/CumulativeDeficitReuse460.lean > /tmp/cdr460-axioms.txt
cat /tmp/cdr460-axioms.txt
if grep -E "sorryAx|admit" /tmp/cdr460-axioms.txt; then
  echo "FAIL: nonstandard axiom" >&2; exit 1
fi
if grep -nE "\bsorry\b|\badmit\b" research/cumulative-deficit-reuse-460/CumulativeDeficitReuse460.lean; then
  echo "FAIL: admission in source" >&2; exit 1
fi
python3 research/cumulative-deficit-reuse-460/check.py
python3 -O research/cumulative-deficit-reuse-460/check.py > /dev/null
echo "VERIFY OK"
