# Forced-prime core: exact optimum of the mesoscopic excess problem

Status: finite reduction certified in Lean; exact whole-middle diagnostic.
No pointwise divergence, bounded subsequence, or new analytic estimate proved.
Base: PR #60 head 6d8006aac2ebd9fa5f66478a93662e4528a1de92.
Toolchain: Lean 4.36.0. Isolated follow-up; no merge or external submission.

## Scan and claim

Read live #43 head 72e67ff67ed28a400afadac8103fb898c4b7a89d,
research/Middle.md, and #60's pinned MiddleWindowGate.md. Siblings
#54/#59 address delayed predecessors and pool reuse; #52/#55 kill
raw and earliest-owner load; #63 certifies shared-owner overlap credit.
Do not duplicate them. Here the variable is distinct prime activation,
not number or harmonic mass of rejected offsets.

For the exact primorial n=P(Y), D=floor(sqrt(n-1)), write B=B(n).
Use #60's A0=Y^J, A1=exp(Y/J), J=exp(sqrt(log Y)).
For each anchor-eligible rejected d<=D, its witness set W(d) consists
of all primes p dividing n-d with actual earlier selected owner a(p).
The owner is unique, but the witness need not be. The anchor handles
ineligible d separately. All witnesses are <=d by the gap identity.

A use (d,p) is PAID iff A0<a(p)<A1 and
p<=a(p)Y^2 and d<=p^((log_2 log_2 p)^4).
Other uses are FREE for this localized excess objective. This is
exactly the qualifying-use convention in #43, restricted to #60's
owner interval. No rough/proper labels transported across a shift.

Given a witness assignment sigma for every rejection, H_a is the sum
of 1/p over distinct paid primes assigned at owner a, and
E_sigma(T,Y)=sum_a max(H_a-T/a,0). The goal from #60 is some T(Y)>0,
T(Y)=o(log Y), with inf_sigma E_sigma(T,Y)=o(log Y). Assuming #43's
written prefix-cover lower bound and #60 localization, it would
exclude bounded primorial subsequences only. All-input divergence
would still need another argument.

## Exact cover reduction (written application of certified core)

A demand is HARD if its witness row has no free use. Remove all
other demands: choose one free use for each of them without cost.
For a hard demand, its prime row is its full actual witness set.
Call the resulting family C. A prime set S covers C iff every row
contains a member of S.

For any actual assignment, its set of paid primes covers C.
Conversely, for any cover S, choose a free witness on each non-hard
demand and a member of S on each hard demand. Its paid set is a
subset of S. Cost is monotone in the distinct paid set, because
all weights are nonnegative and prime owner is fixed. Thus the
minimum over assignments equals the minimum over covers, not just
one direction. The core formalizes this paid/free projection as
hard_cover_iff; the arithmetic construction of rows from Greedy
and the real-to-finite-scaled adapter are still written.

Let F = {p : [p] occurs as a hard row}. Every cover must contain F.
Equivalently a forced p has at least one qualifying rejection with
p as its sole actual earlier blocking prime. This is stronger than
"sole owner": an owner may have several prime witnesses.
Let R be rows disjoint from F, and U the union of R. Then U∩F=empty,
and F∪U is a cover. More generally only R needs a residual cover.

For an owner a define m_a=sum_{p in F, a(p)=a}1/p and
u_a=sum_{p in U, a(p)=a}1/p. Put c_a=T/a. The exact bound is

  E_F := sum_a (m_a-c_a)_+
  E_F <= min_sigma E_sigma(T,Y)
      <= E_F + sum_a (u_a-(c_a-m_a)_+)_+.

The upper bound is exactly the cost of F∪U. It is sharper than
E_F + sum_p 1/p over U, because unused owner budget is free.
Proof: for disjoint prime sets the two masses add; pointwise
(m+u-c)_+ - (m-c)_+ = (u-(c-m)_+)_+. Sum over owners.
If R empty, the optimum is E_F for every T. If a residual cover
can fit its loads into the unused capacities, the optimum is again
E_F. No uniqueness of assignment or of blocker per general row
is assumed. The core uses natural weights and budgets after common
positive scaling; for any finite rational weights 1/p and rational
T the common-denominator scaling is exact (not a numerical
approximation). One may take integer T(Y) by rounding upward, since
the objective decreases with T. The core cost uses set membership
in lists, so repeated residual rows do not multiply prime weight.
The intended rows partition prime labels by unique owner.

## Exact finite diagnostic: assignment freedom is small here

Run at T=2 on the WHOLE middle Y<a<=D, not the eventual mesoscopic
interval (these small Y are not in the asymptotic scale regime).
For Y>=17 and D<(Y+1)^16 all witnesses p>Y have
(log_2 log_2 p)^4>=16, so their use-scale condition is automatic.
The only free positive-owner uses in this diagnostic are outside
the whole middle or p>aY^2. All remaining qualifications are exact.

Five strict primorials Y=17,19,23,29,31. For four (17,19,29,31) the
forced primes alone cover every hard demand. For 23 there is exactly
one residual row with two options, and one added prime has exactly
zero excess increment at T=2. Hence all five minima are attained
at the forced-core cost; this is an exact optimality certificate,
not a heuristic optimization or extrapolation.

At Y=31, n=200560490130, D=447839: 41890 hard demands, 3767 prime
labels occurring in hard rows, 2645 forced, zero residual rows.
The forced prime mass is in [0.980384203717,0.980384206362].
The exact optimum at T=2 is in [0.583468162152,0.583468164567].
The mass of forced primes with a>2p is in
[0.778709890571,0.778709892472], versus [0.178032415663,0.178032415920]
on owners with >2 forced factors. The two sets can overlap; this is
not an additive decomposition of excess. All arithmetic for the
enclosures uses exact Fractions and termwise floor in units 10^-12.
These finite diagnostics suggest prioritizing delayed forced primes,
but establish neither a trend nor a uniform asymptotic bound.

The verifier independently reconstructs the witness incidence by
prime progressions, checks no shared prime among selected offsets,
checks chronological maximality for every eligible offset, and
checks equality of all blocker rows. For Y=17,19 a direct gcd scan
also checks the selected list. A prime >D cannot block two distinct
offsets in this range. Zero marginal increment is tested exactly,
per owner, not inferred from overlapping numerical intervals.
No unbounded-range search is claimed.

## Concentrate: exact next obligations

A necessary condition for #60's excess lemma is E_F(T,Y)=o(log Y).
A sufficient pair is that plus the residual headroom charge
sum_a (u_a-(T/a-m_a)_+)_+=o(log Y), for the same sublog T.
If the second is proved, the first becomes equivalent to the
original optimized excess criterion. Conversely a positive limsup
of E_F/log Y for every sublog T would kill that criterion, not
prove bounded W. No such asymptotic verdict has been obtained.

More concrete sufficient route for the first obligation:
choose K(Y)->infinity with K^2=o(log Y), let T=K^2, and let nu_a
count distinct forced primes at a. The light part (nu_a<=K and
a<=Kp) costs at most K^2/a, so it suffices to establish

  sum_{p in F: a(p)>Kp OR nu_{a(p)}>K} 1/p = o(log Y).

This uses the existing #43 light-charge inequality, but only on
primes with an actual sole-blocker qualifying hit, a stricter
target than arbitrary activated primes. The next attack must use
this extra chronological condition (the witness cofactor has no
other acquired prime), rather than repeat anchor-blind delay
bounds or raw owner-count arguments. This remains an analytic
obligation, not a theorem. Also the residual headroom must be
controlled; the five finite exact optima do not prove it.
No bounded-middle candidate sequence or all-n lower bound found.

## Certification / replay

Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9).
Initial strict check exposed deprecated if_true/if_false names;
repaired to ite_true/ite_false. Final strict standalone check
passed, 17 named theorem axiom audits, standard foundational
axioms only. Fresh-process leanchecker replay of compiled module
in a separate temporary directory passed. A preliminary invocation
of leanchecker --help from repository root was not a check and
reported missing Erdos460 oleans; no repository-wide build claimed.
Core is Init-only, no Mathlib imports, no sorry or custom axioms.

  lean -DwarningAsError=true research/forced-prime-core/ForcedPrime.lean
  python3 -O research/forced-prime-core/replay.py

For independent kernel replay copy ForcedPrime.lean to a temporary
directory, compile there with lean -DwarningAsError=true -o
ForcedPrime.olean ForcedPrime.lean, then LEAN_PATH=<that directory>
leanchecker ForcedPrime. No full Lake build or certified analytic
prefix-cover proof. No claim of external priority.
