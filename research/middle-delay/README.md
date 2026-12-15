# Middle-band acquisition delay: exact wall and finite certificates

Status: certified finite supporting results, written CRT counterexample
family, exact finite replay. No resolution of Erdős 460, no novelty or
external submission claim. Branch research/middle-delay-anchor-wall-20261211.
Base main 2dd20eeff17a6455433680dd3c74eb99b758ef57.

## Pin, scan, and concentrate

Target: B(n) is the anchored increasing greedy offset set, 0<a<n.
M(Y)=sum 1/a for a in B(P(Y)), Y<a and a^2<P(Y).
Existence of C and arbitrarily large Y with M(Y)<=C refutes full
divergence via the written uniform tail and prefix of PR43. Divergence
of M(Y) alone does not prove divergence for all n. No transfer of
rough/proper labels through the shift.

PR43 original 4615315803303240d40ed0b18f5d8ad61520fbdc;
live checked head 72e67ff67ed28a400afadac8103fb898c4b7a89d.
The Git blob IDs for Escape.md, EscapeCore.lean, escape.py are identical
at these heads (8f4c52f4cb45193f7121576d989e459e7802e307,
633406451f35e5154757faa8df316d03c06f60d7,
663f94349d8c2ea8845dd9cd5ca94a47fa0a8d94). Live head adds Middle.md
and independent verify_middle.cpp, extends Middle.lean.
PR44 live head matches 4f6aea1b7b177bd998f472df5226fff229e75773.
Read bracket_sum_le/odd_bracket_le/all_increment_le_of_brackets: antitone
nonnegative weight hypotheses and profinite covariance scope; no
transfer to pointwise greedy acceptance attempted.

Tests 11-16: by the written uniform sieve, a power block
(Y^j,Y^(j+1)] costs O(log((j+1)/j)+1/(j log Y)). For a growing
batch 1<=j<=J this only yields O(log(J+1)); no constant follows.
For n=P(Y), log n comparable to Y, and tail a>=n^theta costs
O_theta(1), leaving a middle of order O(log Y) by the same bound.
Any fixed J gives a bounded first batch; no growing J is certified
bounded by this argument. For a<=Y^k anchor-eligible a>1 has at most
k-1 prime factors counted with multiplicity, all >Y. In particular
Y<a<=Y^2 contains only prime candidates, with reciprocal sum O(1)
by Mertens. These are written consequences, not new sieve proofs.

PR43 Middle.md's simultaneous-prefix covering lemma is written only:
each witness assignment yields qualifying distinct-prime reciprocal
mass >= c log Y. Transfer remains a sum of excess loads, not a
count of rejected offsets. The sibling branch
research/middle-owner-column-obstruction-20261211 at b97874e
kills raw harmonic per-owner capacity on primorial multiples.
It does not kill the distinct-prime transfer or exact primorial route.
Sibling research/middle-band-460-attack at 9a16bb3 identifies
exceptional delay, multiplicity and short quotients, and the global
CRT compression obstruction. Our distinct contribution is the
anchor-only delay counterfamily and the actual earlier-hit budget.

## The theorem: exact delayed-prime predecessor budget

Suppose P(Y)|n, a selected owner b<n has prime p dividing n-b, and
j is a positive integer with jp<b. The earlier hit a=b-jp cannot
be selected. If gcd(n-a,n)=1, there exists a prime r>Y, r!=p, and
a selected c<a with r dividing both n-a and n-c. This follows from
greedy maximality and pairwise coprimality. For any list J of such
eligible indices with no repetition and max(J)-min(J)<=Y, every
choice of these witnesses r is injective: a repeated r divides
(j-i)p, hence j-i, contradiction. In particular the number of
eligible indices is at most the number of distinct nonanchor
prime labels acquired before b (or the length of a containing pool).
This is certified by delayed_hit_witness, short_index_injective,
short_block_distinct and short_block_budget. It is causal, not just
a raw column bound; it does not assume a rejected offset has one
unique blocker.

For arbitrary index ranges the written extension is that a fixed
r covers at most 1+floor((K-1)/r) indices of any interval of K
indices. A sieve lower bound for anchor-eligible indices is
needed to use this over long delays. In particular the first
owner's progressions alone are not enough to infer eligible
predecessors at every scale.

## Killed route: delay must force many nonanchor predecessors

Written theorem: for every K>=1 and Y0 there exist Y>=Y0,
n divisible by P(Y), and a selected b with Y<b<sqrt(n),
and a prime p|n-b, such that K<b/p<K+1 and all K earlier
positive hits b-jp, 1<=j<=K, are blocked by the anchor alone.
Thus no universal bound on b/p based only on the presence of
earlier nonanchor witness primes can hold on primorial multiples,
even when the delayed owner has just one distinct prime divisor.

Proof: choose distinct primes r_1,...,r_K>K; choose Y at least
their maximum and Y0 (and >=2). Put P=P(Y). By CRT and Dirichlet's
theorem choose a prime p>max(P,K+1) with p=-j mod r_j for
1<=j<=K. Choose the unique b in (Kp,Kp+P] with
b=-p^2 mod P. Then b=Kp+u for 0<u<=P<p, so p does not divide b,
and gcd(b,P)=1. Let s=2+phi(P) and n=b+p^s. Euler's theorem gives
P|n. Since s>=3, take p sufficiently large that p^s>b^2 (possible
in the same progression). Also gcd(n,b)=1. Each prior hit satisfies
b-jp=-p(p+j)=0 mod r_j, hence gcd(n,n-(b-jp))>1. These are all
earlier positive hits of p since Kp<b<(K+1)p. The only prime divisor
of n-b is p; no earlier selected mark can share it. Therefore b
is accepted and has delay ratio >K. The finite inference is Lean
checked by anchor_only_delay_accepts. The CRT/Dirichlet construction
and prime-power facts are written, not Lean-certified. A concrete
K=2 fixture at n=22164361260, b=131, p=53, previous hits 25 and 78
is kernel-checked directly (delay_two_fixture).

Scope: this uses n a multiple of P(Y), not n=P(Y) (indeed p>P).
The CRT/Dirichlet height can be enormous. It does not imply bounded
total selected weight or large qualifying reciprocal-prime mass;
one prime p has mass 1/p. Thus it only kills a universal acquisition
delay argument that ignores anchor-ineligible hits. It does NOT
falsify the exact-primorial excess lemma.

## Second-window check (21-25)

For q>=3 and n divisible by all primes below q, 1<a<min(3q,n)
is accepted iff gcd(n-a,n)=1 and there is no prime r>=q with
a=2r+1 and r|n-1. (No need to assume q itself prime for this
form.) Two anchor-eligible offsets are odd. If b<a collide,
a common prime r>=q divides the even difference, so 2r<=a-b.
If b>1 then b>=q, contradicting a<3q. Thus b=1 and a-b=2r
because a<3q<4r. Offset 1 is always selected. This is certified
by three_q_collision and three_q_acceptance; #43's 2q+1 case
is included. If q is the least omitted prime, every eligible a>1
in this range is prime because q^2>=3q. CRT can independently
prescribe accepted prime offsets in (2q,3q) while all primes
[q,2q) are selected: set n=0 mod primes below q, set n=2 mod
primes r in [q,2q) with 2r+1<3q and n=1 mod the other first-window
primes; set n=1 or 0 mod second-window primes according to desired
acceptance. Choose n>3q in this CRT progression. This does not
prescribe the first-window rough/proper labels at the same time
and does not extend to growing windows. CRT proof written only.
Actual first-owner sets may overlap as in n=10,a=4 (anchor and
owner 1); summing weighted progressions without deduplication
is an upper bound, not equality. No raw per-owner load claim.

## Exact replay, certification, and next gate

Lean 4.36.0 core-only, strict Scan predicate equivalent by its
written definition to increasing anchored greedy. The file uses
its own elementary Prime predicate and proves prime-factor
existence; no formal transport to the Mathlib Finite.lean Greedy
API or #43/#44 analytic results. Eleven audited theorems, axioms
subset of propext/Classical.choice/Quot.sound. Initial attempts
failed on unavailable core tactics and warnings, then repaired.
No admissions or native_decide. Commands:
  lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/middle-delay/Delay.lean
  python3 research/middle-delay/replay.py
  python3 -O research/middle-delay/replay.py
Replay: 5000 even anchors (n<=10000) for 3q theorem, 90 second-window
CRT masks, four explicit delayed-acquisition fixtures K=1..4.
Direct gcd scan checks the first two delay fixtures independently;
the residue-scan verifier checks all four. Only primes <=D can
block a hit in a prefix through D. All checks use explicit
exceptions, including under -O. Not exhaustive outside these bounds.

Remaining exact gate in the primorial lane: find T(Y)>0,
T(Y)=o(log Y), and for every sufficiently large Y an actual
assignment of earlier prime witnesses for each rejection through
D=floor(sqrt(P(Y)-1)) such that
 sum_{a selected, Y<a<=D} max(H_a - T(Y)/a,0)=o(log Y)
uniformly, H_a exactly as in PR43 Middle.md (qualifying distinct
assigned primes). This is sufficient, assuming the written prime
covering lower bound, for primorial divergence only. The short
block theorem controls eligible predecessors, not the global
excess: need anchor-sifted predecessor supply, then simultaneous
prime-pool reuse/height bounds across distinct delayed primes;
the multiplicity and CRT compression gates are also open.
For the negative lane still need a uniform M(Y) bound on an
unbounded sequence of Y (or a different fully priced sequence).
No all-n lower bound, no bounded sequence, no Palomar, no upstream
statement change, no merge.
