# Root-fibre mass: exact obstruction and primorial cofactor gate

Status: finite Lean certificates + written CRT/Dirichlet no-go + exact replay.
No solution, novelty claim, external submission, issue, or merge.
This isolated branch is stacked on PR #59 at
f618b0715c90a2ab378d4c386081b5e06117c6d4 (itself based on
2dd20eeff17a6455433680dd3c74eb99b758ef57).
Read-only inputs: PR #43 at 72e67ff67ed28a400afadac8103fb898c4b7a89d
and PR #44 at 4f6aea1b7b177bd998f472df5226fff229e75773, as in parent.
Also read main research/ReflectionDescent.md and PR #54 live
2dff1047a5a7987872d93f562b441142213ff20f (MiddleCapacity.md and
MiddleDelay.md), PR #60 at 6d8006aac2ebd9fa5f66478a93662e4528a1de92,
and PR #63 at 41e4ff11c96e1256d3f6d3b41193d89abb3a929d.
#54 already treats repeated blockers and cofactor height of one column;
#63 treats overlap of owner loads. Neither is re-proved here.
Observed main 11102288b8d9ca653de02710142dd96da0c94c44 has no AGENTS.md;
follow the inherited pinned research constraints.

## Spec: forest of first hits

For anchored greedy B(n), positive offsets are strictly below n.
A prime p not dividing n has first positive hit d=n mod p. If p is
acquired at a selected offset a>d, then d is rejected. A witness at d
is a prime q owned at c<d, or at the anchor. Distinct selected marks
are pairwise coprime. ReflectionDescent.md gives strict prime descent
p>q and a>c, hence a forest upon selecting one parent per delayed prime.
An early root q is acquired at its first hit c=n mod q. Do not identify
early roots with rough marks. The forest is not the distinct assigned
witness ledger of Middle.md.

## Certified stronger contraction

Let P(Y)|n, Y>=2, and the first positive hit d<p of delayed p be
anchor-eligible. A positive parent q is >Y; both d and its owner c are
odd. Thus 2q divides d-c. Also r=n mod q <=c and r<q. Consequently

    p > d >= c+2q >= r+2q > 3r,
    p > 2q.

This yields geometric contraction along chains of eligible first hits.
It does not bound the number or mass of children. Anchor-ineligible
first hits cannot be included in the parity argument.
The theorem eligible_parent_contract is checked in Lean; its premises
only require d<p and the actual eligibility and parent hit relation.
No forest-depth estimate is used in a proof of divergence.

## Killed route: uniform direct-child mass, even with actual middle owners

Written theorem. For every integer Y>=2 and real C>0 there is a multiple
n of P(Y), a selected middle offset c>Y, and an early root prime q
with owner c, together with a finite set P of distinct primes p, such
that:

- all p in P have the same positive first hit d>c, which is anchor-eligible;
- the unique possible blocking prime at d is q, owned at c;
- every p in P is actually acquired at some selected a with d<a and
  a^2<n (hence Y<a<sqrt(n));
- sum_{p in P} 1/p > C.

In particular an arbitrary witness tie-breaker at d cannot prevent this
root-fibre mass. This is not a relaxed owner schedule.

Proof. Let c be the least prime >Y and choose a prime q>c. Choose a prime
d>q with d=c mod q and d=1 mod c, by CRT and Dirichlet (both residues
are units). Choose finitely many distinct primes P={p_1,...,p_k}, all
>d, with sum of reciprocals >C, using divergence of reciprocal primes.
For each i, choose distinct prime candidates b_i>max(P), b_i>k+2, with

    b_i=d mod p_i,
    b_i=1 mod p_j for j!=i,
    b_i=1 mod c, q, d.

CRT/Dirichlet applies since all residues are nonzero at the distinct
prime moduli. Choose increasing candidates if needed. Set D=max b_i.
Prescribe residues of n at every prime ell<=D:
    ell=c: 2; ell=q: c; ell=d: 2;
    ell=p_i: d;
    ell=b_i: choose a nonzero residue avoiding every b_j mod b_i
       (possible since b_i>k+2);
    all other ell: 0.
Take a positive CRT lift n>D^2. All primes <=Y divide n; c is its least
omitted prime, so the elementary first-escape argument forces c
(earlier positive offset 1 is selected, and any prime shared with n-1
would divide c-1 and hence n). Its mark has q, and c<q, so q is early.
The prime offset d is anchor-eligible and q divides n-d. Every prime
ell<=d dividing n-d is q: primes outside exceptions have residue zero
and cannot divide the prime d, c and d themselves are avoided, and
all p_i and b_i exceed d. Thus the actual first hit d of every p_i
is rejected uniquely by q.

At candidate b_i the anchor is coprime to the mark because b_i is a
prime with nonzero prescribed residue. Among primes <=b_i dividing
n-b_i the only possible one is p_i. This follows directly from the
residue prescriptions, including the b_j exclusions. If b_i is
selected, p_i is acquired there. Otherwise any earlier blocker must
divide the positive offset difference <b_i, hence is p_i, so p_i
already has an actual owner a<=b_i. No earlier hit below d is possible
because d<p_i. Since d itself is rejected, d<a<=b_i<=D<sqrt(n).
This proves the claim. The finite acceptance/deadline adapter
middle_child_of_candidate is Lean-certified; CRT/Dirichlet and the
unbounded reciprocal-prime selection are written, not formalized.

Scope: n can be enormous compared to P(Y), and n need not be an exact
primorial. The selected children need not have a qualifying assigned
rejection as required in PR #43 Middle.md. There is no upper bound on
the total selected weight here. This kills only the unrestricted
root-fibre mass route on multiples, not the primorial excess lemma or
an all-n proof with a height-sensitive bound.

## Height-sensitive distinction on exact primorials

If P is any list of distinct child primes >d at a common first hit d,
all divide n-d along with the different blocking q. Consequently

    q * product_{p in P} p divides n-d,
    q * s^|P| <= n-d when every child p>=s.

The latter exact cofactor budget is Lean-certified as common_hit_cofactor
(without assuming a global multiplicity-one assignment). Taking logs
gives the written bound for s>=2

    sum_{p in P} 1/p <= log((n-d)/q)/(s log s).

At exact primorials log n=O(Y) by Chebyshev; an eligible rejected first
hit d>1 is >Y, and each child exceeds d. Thus any single eligible
rejected first hit carries O(1/log Y) reciprocal child mass, uniformly.
In contrast to the CRT counterfamily, a single first-hit offset cannot
supply macroscopic reciprocal-prime mass on exact primorials. More
generally for d>=A>=Y+1 it carries O(Y/(A log A)).
A family of eligible first hits carrying >=c log Y distinct child-prime
mass must therefore contain Omega((log Y)^2) distinct first hits
(the same prime cannot have two first hits). This last conditional
necessity concerns forest child mass; the written covering lower bound
of PR #43 is not a lower bound for that child mass.

## Certification and exact replay

RootFibre.lean imports a freshly compiled exact-parent Delay.lean,
not the admitted or written analytic premises. Five new audited
declarations: no_prior_hit, acquisition_by_candidate,
middle_child_of_candidate, eligible_parent_contract,
common_hit_cofactor; standard axioms only.
Initial strict build caught unused binder and incorrect Nat.le field
notation, repaired. No admissions, no full Lake build, no formal
transport to Mathlib Finite.Greedy. See check.log for exact toolchain,
commands, source hashes and output.

Replay creates four actual CRT starts with 3,6,8,20 children and
checks unique blocker, root, candidates and actual acquired owners,
strict middle, and cofactor. Independent direct gcd and residue scans
agree on each entire prefix. For exact primorials 3<=Y<=31 at prime
cutoffs, the replay checks all 617 observed positive-parent edges for
anchor-eligible first hits of delayed primes <=D already acquired
through D, and the cofactor of each (parent,first hit) group. The
largest same-hit group is 2 in this bounded sample. Direct gcd
cross-check through Y=23; at Y=29,31 only residue scanning plus the
independent published PR43 middle-count controls. No extrapolation.
Both normal and optimized Python use explicit exception checks.

    tmp=$(mktemp -d)
    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true -o "$tmp/Delay.olean" research/middle-delay/Delay.lean
    LEAN_PATH="$tmp" lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/root-fibre/RootFibre.lean
    python3 research/root-fibre/replay.py
    python3 -O research/root-fibre/replay.py

## Reduce: exact next obligation

Keep the original quantifiers. Conditional on PR43's written covering
theorem, the exact-primorial lane still needs T(Y)=o(log Y), positive,
and for every sufficiently large Y an actual witness assignment through
D=floor(sqrt(P(Y)-1)) with

    sum_{a selected in the mesoscopic middle}
      max(H_a-T(Y)/a,0) = o(log Y)

with H_a the qualifying distinct assigned prime mass from Middle.md.
The localized owner interval and discarded o(log Y) mass are in PR60
MiddleWindowGate.md. Geometric contraction does not prove that
estimate: root-fibre bounds fail on unrestricted multiples; local
cofactor height on exact primorials is not a bound on the union over
all first hits. Need a height-sensitive simultaneous first-hit /
owner budget, with a bridge from actual qualifying assigned witnesses
to eligible predecessor demands, including anchor-ineligible first hits
and primes acquired early. Do not assert forest coverage of the full
ledger. Positive primorial divergence would still not prove all-n
divergence. No negative bounded sequence has been constructed.
