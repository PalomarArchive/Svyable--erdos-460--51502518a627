import csv,sys
from math import gcd
from fractions import Fraction as Q

def check(ok,msg):
    if not ok: raise AssertionError(msg)

# Fixed-point integer intervals in units 10^-12. Exact counts.
expected={
2:(1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0),
3:(2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0),
5:(5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0),
7:(14,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0),
11:(48,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0),
13:(173,29,5,5,216443154874,216443154879,42702098296,42702098299,42702098296,42702098299,42702098295,42702098301,0,3,0,0,1),
17:(714,93,35,12,313367968269,313367968281,70068526058,70068526062,81082960499,81082960504,90983950596,90983950607,1,4,0,2,2),
19:(3114,328,198,49,487262249000,487262249049,139283768107,139283768129,174646226334,174646226360,213728434593,213728434646,7,22,7,14,2),
23:(14936,1289,1157,167,640865050070,640865050237,216516837093,216516837187,259557166342,259557166446,295690454864,295690455084,29,94,62,50,3),
29:(80434,5691,7020,669,829927449552,829927450221,320381963633,320381964028,376445739696,376445740139,415740064561,415740065489,175,395,231,118,4),
31:(447839,26562,41890,2645,980384203717,980384206362,398601146513,398601148144,490325270905,490325272806,583468161154,583468165032,893,1631,1107,373,4),
37:(2724103,137029,268074,12353,1105628784363,1105628796716,396460888159,396460895904,525251062557,525251071809,574361842373,574361861013,5017,7745,5497,987,5)}
late={19:(23,61,61,107,199),23:(31,37,37,223,347),29:(67,571,571,839,2179),31:(43,167,167,683,769),37:(47,211,587,1151,1433)}
with open(sys.argv[1]) as f: rows=list(csv.reader(f))
check(len(rows)==len(expected)+len(late),'row count')
check(all(r[0] in ('SUMMARY','LATE') for r in rows),'row tags')
check({int(r[1]):tuple(map(int,r[2:])) for r in rows if r[0]=='SUMMARY'}==expected,'summary exact')
check({int(r[1]):tuple(map(int,r[2:])) for r in rows if r[0]=='LATE'}==late,'late exact')
for y,v in expected.items():
    _,_,_,cnt,ml,mh,al,ah,il,ih,el,eh,delay,heavy,lp,multi,k=v
    check(0<=ml<=mh and 0<=al<=ah and 0<=il<=ih and 0<=el<=eh,'intervals')
    check(al<=ih and il<=eh and el<=mh,'monotonic enclosure')
    check(max(delay,heavy,lp,multi,k)<=cnt,'counts')
# Independent gcd replay of a first-repeat failure.
n=9699690; selected=[0]; wanted={61:[],107:[(1,53),(61,23)],199:[(61,23)]}
for a in range(1,200):
    hits=[(b,gcd(n-a,n-b)) for b in selected if gcd(n-a,n-b)>1]
    if a in wanted: check(hits==wanted[a],('private control',a))
    if not hits: selected.append(a)
# Exact algebra controls: delay monotonicity, coupling, boundary.
pos=lambda x:max(x,Q(0))
for T in (Q(0),Q(1),Q(2),Q(10)):
    for ps in ((11,),(11,13),(17,19,23)):
        for r,a in ((1,1),(3,9),(101,303)):
            A=sum(pos(Q(1,p)-T/r) for p in ps)
            I=sum(pos(Q(1,p)-T/a) for p in ps)
            E=pos(sum(Q(1,p) for p in ps)-T/a)
            check(0<=A<=I<=E,'nonnegative decomposition')
            check(A+(I-A)+(E-I)==E,'identity')
            if r==a: check(I==A,'equal-delay boundary')
            if len(ps)==1: check(E==I,'single-owner boundary')
check(pos(Q(1,11)-Q(1,10))==0 and pos(Q(1,13)-Q(1,10))==0,'individual affordability')
check(pos(Q(1,11)+Q(1,13)-Q(1,10))>0,'joint excess')
print('PASS mandatory delay exact ledger, gcd falsifier, decomposition controls')
