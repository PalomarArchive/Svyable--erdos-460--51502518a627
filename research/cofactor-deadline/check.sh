#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd ..; lean -j1 -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean) > "$tmp/parent.log"
export LEAN_PATH="$tmp"
for module in DeadlineEnvelope ExactQuestions Controls DeadlineSupport DeadlineMass DeadlinePacking SupportControls MassControls; do
  lean -j1 -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean" | tee "$tmp/$module.log"
done
python3 - "$tmp" <<'PY'
import re
import sys
from pathlib import Path
tmp=Path(sys.argv[1])
expected=set()
seen=set()
for module,namespace in [('DeadlineEnvelope','DeadlineEnvelope'),
                         ('ExactQuestions','ExactQuestions'),
                         ('Controls','DeadlineControls'),
                         ('DeadlineSupport','DeadlineSupport'),
                         ('DeadlineMass','DeadlineMass'),
                         ('DeadlinePacking','DeadlinePacking'),
                         ('SupportControls','SupportControls'),
                         ('MassControls','MassControls')]:
    source=Path(module+'.lean').read_text()
    if re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',source,re.M):
        raise SystemExit('forbidden proof escape: '+module)
    expected.update('Erdos460.'+namespace+'.'+name for name in
                    re.findall(r'^#print axioms (\w+)$',source,re.M))
    audit=(tmp/(module+'.log')).read_text()
    pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    if re.sub(pattern,'',audit).strip():
        raise SystemExit('unexpected audit output: '+module)
    for m in re.finditer(pattern,audit):
        axioms={a.strip() for a in m[2].split(',')} if m[2] else set()
        if not axioms <= {'propext','Classical.choice','Quot.sound'} or m[1] in seen:
            raise SystemExit('invalid audit: '+m[0])
        seen.add(m[1])
if seen!=expected:
    raise SystemExit('missing or extra declarations: '+str(expected^seen))
print(f'PASS: {len(seen)} audited declarations; standard axioms only')
PY
(cd "$tmp"
 for module in DeadlineEnvelope ExactQuestions Controls DeadlineSupport DeadlineMass DeadlinePacking SupportControls MassControls; do
   leanchecker "$module"
 done)
echo "PASS: independent leanchecker replay"
python3 replay.py
python3 -O replay.py
python3 support_replay.py
python3 -O support_replay.py
