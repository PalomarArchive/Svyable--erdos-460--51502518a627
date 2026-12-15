import csv, sys
from fractions import Fraction as Q
from itertools import product

def check(ok, msg):
    if not ok: raise AssertionError(msg)

expected = {
    2:(1,0,0,0,0,0,0), 3:(2,0,0,0,0,0,0), 5:(5,0,0,0,0,0,0),
    7:(14,2,0,0,0,0,0), 11:(48,10,0,0,0,0,0),
    13:(173,29,5,5,5,0,0),17:(714,93,35,12,12,0,0),
    19:(3114,328,198,50,49,0,0,149),
    23:(14936,1289,1157,168,167,12,1,659),
    29:(80434,5691,7020,669,669,19,0),
    31:(447839,26562,41890,2645,2645,61,0),
    37:(2724103,137029,268074,12353,12353,135,0),
    41:(17442771,756333,1774498,61400,61400,384,0),
    43:(114379899,4343860,11866066,322544,322544,1088,0),
    47:(784149081,26371097,82393587,1801282,1801282,3149,0),
}
with open(sys.argv[1]) as f:
    rows=list(csv.reader(f))
summaries={int(r[1]):tuple(map(int,r[2:])) for r in rows if r[0]=='SUMMARY'}
check(len(rows)==len(expected)+1,'missing/duplicate/unknown row')
check(summaries==expected,'exact residual scan')
check([r for r in rows if r[0]=='EDGE']==[['EDGE','23','8849','659','673']],'only residual edge')

# Exact slack identity and owner coupling counterexample; rational arithmetic.
def pos(x): return max(x,Q(0))
for f in (Q(0),Q(1,3),Q(2,3)):
    for s in (Q(0),Q(1,3),Q(2,3)):
        for c in (Q(0),Q(1,3),Q(2,3)):
            check(pos(f+s-c)-pos(f-c)==pos(s-pos(c-f)),'slack identity')
# Two disjoint choices with the same owner, each affordable on its own.
# Each edge has two choices, all costs 3/5 and total owner slack 1.
# Every cover pays >= 1/5, but if owners split, minimum is 0.
edges=((0,1),(2,3))
for same,expected_cost in ((True,Q(1,5)),(False,Q(0))):
    vals=[]
    for S in product(*edges):
        loads={}
        for p in S:
            a=0 if same else p//2
            loads[a]=loads.get(a,Q(0))+Q(3,5)
        vals.append(sum(pos(x-1) for x in loads.values()))
    check(min(vals)==expected_cost,'shared owner perturbation')
print('PASS: full residual incidence through 47; slack and owner-coupling controls')
