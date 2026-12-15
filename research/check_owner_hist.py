#!/usr/bin/env python3
import csv, math, sys
from collections import defaultdict

def check(ok, message):
    if not ok:
        raise SystemExit('FAIL: '+message)

summaries = {}
bins = defaultdict(list)
for row in csv.reader(open(sys.argv[1])):
    if row[0] == 'SUMMARY':
        summaries[int(row[1])] = list(map(int, row[2:11]))
    elif row[0] == 'BIN':
        bins[int(row[1])].append(list(map(int, row[2:])))
for y,s in summaries.items():
    d, count, ml,mh,hl,hh,fl,fh,fc = s
    rows=bins[y]
    check(sum(r[2] for r in rows)==count, f'{y} owner count')
    check(sum(r[3] for r in rows)>=fc, f'{y} mandatory subset')
    for col,target in zip(range(4,10),(hl,hh,fl,fh,ml,mh)):
        check(sum(r[col] for r in rows)==target, f'{y} sum column {col}')
    check(0<=fl<=fh and fl<=hl and fh<=hh and ml<=mh, f'{y} intervals')
    check(all(r[3]==r[0]*r[2] for r in rows), f'{y} bin cardinality')
for y in (2,3,5):
    check(summaries[y][1]==0,f'{y} boundary')
n=30030
selected=[0]
for a in range(1,68):
    hits=[(b,math.gcd(n-a,n-b)) for b in selected if math.gcd(n-a,n-b)>1]
    if a==67:
        check(hits==[(29,19)],'unique blocker 19 at 29')
    if not hits: selected.append(a)
check(29 in selected and 67 not in selected,'positive/falsifier control')
check(summaries[37][6]>summaries[37][3],'forced unit transfer falsifier')
check(summaries[47]==[784149081,26371097,1265889592969595,1265889619340692,1420586413548392,1420586415349674,1420586413548392,1420586415349674,1801282],'47 exact replay')
for y in (13,17,29,31,37,41,43,47):
    check(sum(r[3] for r in bins[y])==summaries[y][-1], f'{y} mandatory equality')
check(sum(max(r[6]-2*r[9],0) for r in bins[47])==861830318435684,'47 exact excess lower bound')
print('PASS exact histogram, mandatory counts and controls')
