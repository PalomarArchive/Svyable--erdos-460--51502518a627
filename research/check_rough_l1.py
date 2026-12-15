#!/usr/bin/env python3
"""Exact checker for RoughL1Reduction.lean (Erdos 460, REDUCTION not solution).

Positive: primorial kill length exactly q-1, T(n) >= 1/q at escape offset.
Falsifier: if q | n the escape fails (offset q killed) -- hypothesis sharp.
Boundary: q^2 >= n excludes escape offset from T; d=1 always rough (m=n-1
may be composite yet offset 1 rough iff no prime <=1 divides it: always).
Survives python3 -O: explicit raises, no bare assert.
"""
from fractions import Fraction
import random, sys

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

def primes_upto(N):
    sieve=[True]*(N+1); sieve[0:2]=[False,False]
    for i in range(2,int(N**0.5)+1):
        if sieve[i]:
            for j in range(i*i,N+1,i): sieve[j]=False
    return [i for i,v in enumerate(sieve) if v]

PRIMES=primes_upto(100000)
def rough(m,d):
    if m==1: return True
    for p in PRIMES:
        if p>d: break
        if m%p==0: return False
    return True
def R(n): return sum(Fraction(1,n-m) for m in range(1,n) if rough(m,n-m))
def T(n): return sum(Fraction(1,n-m) for m in range(1,n) if rough(m,n-m) and (n-m)**2<n)
def kill_length(n):
    d=2
    while d<n and not rough(n-d,d): d+=1
    return d-1  # largest D with 2..D all killed; escape offset = D+1

# Positive: primorials P(Y), q = next prime
for Y in [5,7,11,13]:  # Y>=5 so q<n; R/T exact sums only at feasible n
    ps=[p for p in PRIMES if p<=Y]; n=1
    for p in ps: n*=p
    q=min(p for p in PRIMES if p>Y)
    check(n%q!=0, f"q divides primorial Y={Y}")
    check(kill_length(n)==q-1, f"kill length Y={Y} n={n} q={q} got {kill_length(n)}")
    check(rough(n-q,q), f"escape rough Y={Y}")
    if q*q<n:
        check(T(n)>=Fraction(1,q), f"T>=1/q Y={Y}")
    print(f"primorial Y={Y} n={n} q={q} K={q-1} T={float(T(n)):.6f} R={float(R(n)):.6f} 1/q={1/q:.6f}")

# Positive: multiples of primorial not divisible by q
for mult in [2,3,4]:
    n=30030*mult
    if n%17==0: continue
    check(kill_length(n)==16, f"multiple {mult} kill {kill_length(n)}")
    check(T(n)>=Fraction(1,17), "multiple T>=1/17")
print("primorial multiples: K=16 exact, T>=1/17")
# Larger primorials: kill length only (offsets <= q, no full R/T sum)
for Y in [17,19,23,29,31,37,41,43]:
    n=1
    for p in [x for x in PRIMES if x<=Y]: n*=p
    q=min(x for x in PRIMES if x>Y)
    check(kill_length(n)==q-1, f"large primorial Y={Y}")
    print(f"large primorial Y={Y} q={q} K={q-1} exact (kill only)")

# Falsifier: q | n kills escape offset (hypothesis q∤n sharp)
for n in [30030*17]:
    check(not rough(n-17,17), f"falsifier n={n} offset17 should be killed")
    check(kill_length(n)>=17, "falsifier kill extends")
print("falsifier: q|n => offset q killed, escape hypothesis sharp")

# Boundary: small n, q^2>=n exclusion; offset 1 always rough
for n in range(3,200):
    check(rough(n-1,1), f"offset1 n={n}")
    check(T(n)<=R(n), f"T<=R n={n}")
# n=30: primes<7 divide? 2,3,5 |30, q=7, 49>30 so escape not in T
check(rough(23,7) and 7*7>=30, "boundary escape outside T range")
print("boundary: offset1 rough, T<=R for n<200, q^2>=n exclusion example n=30")

# Random cross-check kill_length vs brute, T<=R exact
rng=random.Random(460)
for _ in range(300):
    n=rng.randrange(10,5000)
    check(T(n)<=R(n), f"random T<=R n={n}")
    k=kill_length(n)
    for d in range(2,k+1): check(not rough(n-d,d), f"kill def n={n} d={d}")
    if k+1<n: check(rough(n-(k+1),k+1), f"escape def n={n}")
print("random: 300 n in [10,5000) exact controls pass")
print("ALL PASS")
