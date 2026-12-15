# Exact minimal period of the finite greedy decision vector

Date: 2026-12-11. Status: written + computational; agent-assisted; not Lean-certified, not a resolution of the FC problem or a registered variant. Novelty unestablished.

## Scan / pinned spec

Erdos 460: https://www.erdosproblems.com/460 and https://www.erdosproblems.com/forum/thread/460. The finite translated rule is pinned in Challenge.lean (Git blob 919ec12a277f34309fce2759a45abf791d7ee6ec); see the periodicity paragraph of research/ProperLimitingLaw.md (blob 246e4418064a3492425a5cda4619d5720f0d8584) and the finite-prefix obstruction in research/PrimeReservationAndLocalObstruction.md (blob 0b0ce72472ef513723f455ac4bd135cc08cf6217). The existing sufficient lcm period is not asserted to be minimal. Both upstream and fork fetches of FormalConjectures/ErdosProblems/460.lean returned 404; exact FC declaration NOT pinned. Recent Palomar JSON https://data.palomar-registry.org/recent.json yielded no matches for Erdos460, Problem 460, greedy_proper, and targeted literature searches for 460 minimal period/primorial yielded no exact theorem; this is a partial duplicate check, not a registry-wide absence or priority certificate.

Ranking (qualitative): full or rough-only divergence has highest value but long closure distance and existing local obstructions; proper-only nondivergence/limiting law already have repo work; finite exact residue compression has modest direct value, low proof effort, a distinct sharpness mechanism, and reusable bridge to exact residue experiments. Select the last as a supporting target, not as a free FC variant.

## Definition and theorem

For b in {false,true}, D a nonnegative integer, n>D, let V_b,D(n) be the ordered vector of selected positive offsets through D, obtained by scanning d=1,...,D. Accept d iff gcd(n-d,n-e)=1 for all previously accepted e, also requiring gcd(n-d,n)=1 if b=true. This is the prefix of the finite Greedy rule; acceptance depends only on earlier offsets.

Define Q_b(D) as the product of all primes <= D when b=true, and <= D-1 when b=false (empty product 1, including D=0). For every positive integer T,

    [for all n>D, V_b,D(n+T)=V_b,D(n)] iff Q_b(D) divides T.

In particular the minimal positive period is the squarefree primorial with the exact convention-dependent boundary. This is a vector statement; it does not assert a minimal period for the scalar sum at a fixed D or for proper-only weights.

## Written proof (backwards skeleton)

Sufficiency: gcd(n-d,n-e)=gcd(n-d,d-e). Coprimality is determined by whether a prime divisor of d-e divides n-d. For positive e<d<=D such primes are <=D-1; with e=0 they are <=D. Thus all compatibility predicates are unchanged by shifts divisible by Q. Induct in increasing d, retaining identical previously selected offsets. Empty scans and Q=1 require no special assumptions.

Necessity: fix a prime p|Q. Choose d=p if b=true and d=p+1 otherwise. CRT chooses n>D with n=d (mod p) and n!=d (mod q) for every other prime q|Q. All these residues exist since each q>=2. At n, d is rejected: for b=true it conflicts with e=0, and for b=false it conflicts with e=1, which is always selected (the first positive offset is coprime to initial n when present). Now n'=n+Q/p. Other prime coordinates are unchanged; n'!=d mod p since Q is squarefree. Hence n'-d is not divisible by any prime in Q, so d is compatible with EVERY possible earlier offset, including zero if applicable, and must be accepted. This pair has identical residues except at p and distinct decision vectors.

If T were a period with p not dividing T, the integer k=Q/p gives a positive shift kT with all non-p residues unchanged and p residue changed. The same n rejects d while n+kT accepts d, contradicting k iterations of period T. Thus p divides T for each p|Q, hence Q divides T by coprimality. This proves minimality without assuming that every prime residue gives a different full vector.

Boundary: b=false, D=2 gives Q=1 and always selects 1,2; b=true, D=2 gives Q=2 (n even rejects 2, n odd accepts 2). For b=false the first parity effect is at D=3. D=0 has empty vector. The CRT perturbation disproves any proposed smaller positive period, not just the specific divisor Q/p. Prime powers in lcm are redundant for coprimality decisions.

## Reproducible tests (Python 3 standard library)

The following code was executed locally. Output: checks 41343. Counts are individual positive periodicity comparisons, per-prime essential-coordinate checks, and the two assertions per explicit perturbation. Same-agent replay, no independent audit.

~~~python
from math import gcd,prod,isqrt
def primes(d):return [p for p in range(2,d+1) if all(p%q for q in range(2,isqrt(p)+1))]
def period(b,D):return prod(primes(D if b else D-1))
def decisions(b,D,n):
 a=[]
 for d in range(1,D+1):
  if (not b or gcd(n-d,n)==1) and all(gcd(n-d,n-e)==1 for e in a):a.append(d)
 return tuple(a)
checks=0
for D in range(0,14):
 for b in [False,True]:
  Q=period(b,D); vals=[decisions(b,D,D+1+r) for r in range(Q)]
  assert all(v==decisions(b,D,D+1+r+Q) for r,v in enumerate(vals));checks+=Q
  for p in primes(D if b else D-1):
   assert any(vals[r]!=vals[(r+Q//p)%Q] for r in range(Q));checks+=1
  for p in primes(D if b else D-1):
   d=p if b else p+1
   a=next(n for n in range(D+1,D+1+Q) if n%p==d%p and all((n-d)%q!=0 for q in primes(d if b else d-1) if q!=p))
   c=a+Q//p
   assert d not in decisions(b,D,a) and d in decisions(b,D,c);checks+=2
print('checks',checks)
~~~

Positive: all residue representatives for D=0..13, both conventions. Falsifier / perturbation pair: every relevant prime has a witness differing only at that coordinate. Boundary: empty scan, first parity effect. Heuristic null: dropping any prime coordinate fails; retaining all prime powers from lcm is unnecessary. Finite replay is not the proof.

## Reflection / next flip

The clone of the periodic truncation plan inherits the finite greedy definition, not the proof status. Reflection removes redundant prime powers while showing that no prime coordinate may be discarded if exact vector recovery is required. For experiments use one representative per primorial residue rather than per factorial/lcm residue. This does not imply that all representatives have different vectors; quotienting further by output equivalence is a separate problem.

Next formal target: define the scan and its period predicate in Mathlib, establish compatibility by prime factors of the gap, prove induction, then use CRT (or the elementary product-modulo construction) and the forced offset 1 to get the perturbation lemma. Audit actual Mathlib declaration names and types with #check before writing proofs. Lean/lake were unavailable locally; no code, exit-0 build, zero-sorry proof or axiom audit is asserted. Do not submit to Palomar or alter FC status. The real open wall is still pointwise growth with D coupled to n, not a fixed-D residue law. The fixed-D finite-prefix obstruction already in this repo remains intact; density or period compression does not imply pointwise divergence.

Ship as own-repo PR only, preserving exact-head CI and human Palomar click gates. No novelty or theorem-priority claim.
