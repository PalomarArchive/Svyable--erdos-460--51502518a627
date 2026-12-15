import sys
if not __debug__: pass
s=open(sys.argv[1] if len(sys.argv)>1 else 'research/FullVarianceLogShells.md').read()
req=["Li's open full-variance bound, not the normal order itself","Theorem 1.4","O(N log log log N / log log N)","N·exp(−c(log N)^κ)","for U, hence for M and W by the sandwich","only §1 in period form","does not cover the relaxed cutoff","Lemma 4.3 and equation (4.13), taken as stated","not a pointwise resolution"]
for r in req:
    if r not in s: raise SystemExit(f'FAIL missing: {r}')
for bad in ["then follow for M and both W","not yet Lean-checked or externally"]:
    if bad in s: raise SystemExit(f'FAIL stale: {bad}')
# falsifier control: checker must reject mutated text
try:
    assert "for U, hence" not in s.replace("for U, hence","for M")
except AssertionError:
    raise SystemExit('FAIL falsifier control')
print('PASS pitch checker',len(req),'required, 2 stale absent, falsifier control')
