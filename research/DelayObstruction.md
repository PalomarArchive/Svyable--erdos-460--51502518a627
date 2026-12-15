# The primorial excess estimate fails through delayed acquisition

**Written theorem.** The logarithmic lower bound below is analytic.
Only the finite reduction in [Delayed.lean](Delayed.lean) is a Lean target.
This settles neither the bounded-subsequence question for M nor Erdős 460.
It supersedes the proposed sufficient estimate at the end of
[Middle.md](Middle.md), based on commit 72e67ff67ed28a400afadac8103fb898c4b7a89d.

## Quantifiers and result

Take an integer Y tending to infinity, n the product of primes through Y,
and D = floor(sqrt(n-1)). Scan offsets 1 through n-1 with initial owner
0. Accept a when n-a is coprime to n and to every earlier accepted mark.
At each rejected d <= D choose **one** prime dividing both n-d and an
earlier owned mark n-a. A prime has only one owner by coprimality. Give a
prime to that owner once, regardless of the number of uses. Let R_a be
the resulting set at a, H_a its reciprocal sum. In all sums over owners
below use only accepted Y < a <= D. Write

    E(T) = sum_a (H_a - T/a)_+ ,   M(Y) = sum_a 1/a .

There exist absolute b,c>0 such that for all sufficiently large Y,
for every assignment and for every 0 <= T <= b log Y,

    c log Y <= E(T) << log Y.                                     (1)

All logs are natural unless marked otherwise. In particular the requested
E(sqrt(log Y)) = o(log Y) is false. Counting all available blocking
primes instead also satisfies (1) by monotonicity and the same upper bound.
The lower bound even survives the two size restrictions in Middle.md.
The theorem is about charges on primorials themselves. No distributional
hypothesis on the endpoints or on the greedy choices is used.

## 1. Localize the simultaneous-prefix argument

We need witnesses in a particular prime range. A global lower bound
without localization would not suffice. Put

    L0 = ceil(Y^(3/4)),  I = (2^L0, D].

For each assignment, distinct middle-owner witnesses in I have
reciprocal sum >= c0 log Y, for an absolute c0>0.

Here is the adaptation of the prefix covering lemma in Middle.md.
Start L=L0 and take K=floor(L (log L)^4). While 2^K<=D, apply that
lemma and set L=K. In each block take the primes assigned up to 2^K
in their classes n mod p. Every rejected d<=2^k, L<=k<=K, has
an assigned p<=d since p divides d-a. Hence the number of exceptions
is at most the number of selected offsets through 2^k, which is
O(2^k/k) uniformly by the interval sieve in Escape.md. Thus the
lemma gives reciprocal mass >> log(K/L) in (2^L,2^K] per block.
The ranges are disjoint. The final L* satisfies

    Y/(log Y)^4 << L* << Y

by Chebyshev's bounds log n comparable to Y and the stopping rule.
Consequently log(L*/L0) >= (1/4) log Y - O(log log Y).
No p in I divides n. Owners 2 through Y are absent, and the primes
owned by 1 have total weight <= log(n)/(2^L0 log 2). This proves
the localized claim. The upper bound in (1) follows by Mertens through D.

Optional size restrictions: every prime counted in its block has a use
d<=2^K<=p^((log_2 log_2 p)^4), where log_2 denotes log base 2.
Discarding p>aY^2 costs at most
log(n) M(Y)/(Y^2 log Y) = o(1) since the distinct primes divide n-a,
and M(Y)=O(log Y) by Escape.md. We may keep just those qualifying
witnesses in I for the lower bound.

## 2. A cofactor window necessary for early ownership

If p in I is owned at a positive offset a, then m=n-a is divisible
by p and coprime to n. Consequently

    floor(n/p) - floor(a/p) = m/p  and  gcd(m/p,n)=1.

Let W(J) consist of p in I for which gcd(floor(n/p)-j,n)=1 for
some integer 0<=j<=J. Every owner a<=Jp qualifies. This implication
uses only the anchor. A cofactor passing the anchor can still be rejected
by another mark. We never use the converse.

**Key estimate.** Uniformly for integers 0<=J<=log Y,

    sum_{p in W(J)} 1/p <= C (J+1).                              (2)

The saving compared with log Y comes from the small-prime divisors of
the anchor. The following proof uses an unconditional exponential-sum
estimate over primes. Its range is why we restarted the prefix lemma
well above exp(Y^(2/3)).

### Distribution of the floor quotient in small moduli

Let P be dyadic with 2^L0 <= P < D. We may include the entire block
P<p<=2P in upper bounds. For every integer 1<=r<=Y^2 and residue j,

    #{P<p<=2P : floor(n/p) = j mod r}
      = N(P)/r + O(P Y^(-12)),                                  (3)

where N(P) counts the primes in this block. Indeed the condition is
that the fractional part of n/(rp) lies in the half-open interval
[j0/r,(j0+1)/r), where j0 is the least nonnegative residue of j.
Use the [Erdős–Turán discrepancy inequality](https://etheses.whiterose.ac.uk/id/eprint/17431/1/Thesis.pdf#page=37) at H=ceil(Y^16), so the
error is bounded by a constant times

    N(P)/H + sum_{1<=h<=H} |sum_{P<p<=2P} e(hn/(rp))|/h,

where e(t)=exp(2 pi i t). Apply [Yuta Suzuki, arXiv:1811.02556v2,
Lemma 7, p.14](https://arxiv.org/pdf/1811.02556v2#page=14)
with Q=hn/r, P'=2P and A=24. The bound is

    << (P (log Q)^(-A) + P^(3/2) Q^(-1/2)) (log Q)^5.

Here log Q is comparable to Y uniformly, and
log P >= (log 2) Y^(3/4) dominates
B(A) (log Q)^(2/3) (log log Q)^(1/3) for all sufficiently large Y.
Also P/Q <= Y^2/sqrt(n). Thus even after the harmonic sum over h
the error is O(P Y^(-12)). These estimates concern a fixed n and
primes inside the block. They do not average over n.

### Upper sieve for a fixed j

All prime divisors through Y divide n. Sift the cofactor floor(n/p)-j
by them. For squarefree d<=Y take the Selberg weights of Escape.md:

    G = sum_{d<=Y, squarefree} 1/phi(d),
    y_d = mu(d)/(phi(d) G),
    lambda_d = d sum_{d|m, m<=Y squarefree} mu(m/d) y_m.

Then lambda_1=1 and |lambda_d|<=d. The square of the divisor sum
of lambda on the cofactor majorizes its coprimality indicator.
On expansion the moduli [d,e] are <=Y^2, so (3) applies with the
same j. The quadratic form with entries 1/[d,e] is 1/G by inversion
and gcd(d,e)=sum_{l|d,l|e} phi(l). The squarefree harmonic sum
gives G >> log Y. The count passing for this j is therefore

    <= N(P)/G + O(P Y^(-12) (sum |lambda_d|)^2)
    << N(P)/log Y + P Y^(-8).

Divide by P, sum over O(Y) dyadic blocks and take the union over j.
The sum of N(P)/P is O(log Y) by Mertens or Chebyshev. This proves
(2). Neither independence among the j nor cancellation of errors
between blocks is required.

## 3. Excess is forced even without multiple ownership

Restrict each fibre R_a to I for now. If it contains any p outside
W(J), then a>Jp. For J>=2T this gives T/a <= 1/(2p) <= H_a/2.
So either the entire fibre lies inside W(J), or its whole charge
is at most twice its excess. The owner is unique. Summing yields

    c0 log Y <= sum_a H_a <= C(J+1) + 2 E(T).

Here and in this step E(T) may be computed with the restricted fibres,
and enlarging them only increases it. Set J=ceil(2T). Choosing
b <= min(1/4,c0/(8C)) gives (1) for large Y, with c=c0/4 for example.
For the specific threshold sqrt(log Y), the early term is O(sqrt(log Y)).

Equivalently even the sum over individual primes of (1/p - T/a)_+
is >> log Y: each missed prime individually retains at least half
its weight. This lower bound does not rely on finding many primes at
a single owner. It does not assert that the primes have distinct owners.

## 4. Consequences and limits

This eliminates the proposed small-excess sufficient condition, even
with an optimized assignment. It does **not** imply that M is bounded,
or that M cannot grow at least like sqrt(log Y). A lower bound on
excess is compatible with either behavior. Nor does it estimate the
mass of rejections having only one possible witness. Those forced
primes alone need not cover all rejected offsets.

A further exact obstruction follows by the same argument: for any
fixed assignment the total weight of witnesses in I with a<=Jp is
O(J+1). For T=o(log Y), the sum over middle owners of
min(H_a,T/a), restricted to I, is o(log Y). To see this take
J=ceil(sqrt((T+1) log Y)). The all-early fibres cost O(J+1).
Each remaining fibre contributes <= (T/J) H_a using one missed
prime. Sum by the O(log Y) upper bound. Thus almost the entire
localized charge is excess at such thresholds.

The remaining direct target is a lower bound on selected offsets,
or a bounded subsequence, using information beyond this capped charge.
The near-anchor cofactor test here shares the floor identity with
PR #51. The new step in this argument is to sieve the floor quotient
**over primes** at a single endpoint, after localizing PR #43.
No priority claim. See [Middle.md](Middle.md) for the proof of the
prefix lemma and [Escape.md](Escape.md) for the interval sieve.

## Reproducible finite tests

From the root, run with assertions enabled.

    g++ -O3 -std=c++17 research/owner_scan.cpp -o /tmp/owners
    /tmp/owners > /tmp/pairs
    python3 research/owner_hist.py < /tmp/pairs
    diff -u research/owner_hist.csv owner_hist.csv
    diff -u research/owner_excess.csv owner_excess.csv

The scan assigns anchor conflicts to the anchor first. For the rest,
the least previously owned prime is used. Each distinct prime is
recorded once. The mandatory subset consists of primes uniquely
witnessing at least one rejection, even if first encountered in a tie.
This subset gives a lower bound for every assignment. It need not
itself cover all rejections. The histogram excludes owners 0 and 1
but keeps **all** middle owners, including those with no assigned prime.
Following middle.cpp, the scan schedules only odd primes with at least
two possible odd hits. Every actual conflict between accepted-candidate
odd offsets requires spacing at least 2p. At each level through 23 a
separate direct gcd and trial-division scan checks the assignment
and mandatory flags. Counts and the least-prime assignment's rounded
mass are checked against middle.csv through 47. The first per-owner
and total unit-cost failures at 13 and 37 are regression controls.

The owner histogram is joint in number of distinct assigned primes,
number with a>p, number with a>2Tp, and the indicator a H_a > T.
T=sqrt(log Y) uses the actual integer Y, including between primes.
The levels 2 through 47 cover every nontrivial primorial up to 47.
The middle is empty at 1. The scanner retains every owner-prime
pair in the temporary file, grouped by prime levels (the primorial
is unchanged between them). Each header is Y, level, n, selected
middle count, pair count. Following rows are owner, prime, mandatory
bit, including owner 1 for completeness.

Counts are exact. In owner_excess.csv all low/high columns are
integer enclosures in units of 10^(-22). H is assigned mass, E
is excess, miss is assigned mass outside W(ceil(2T)), singleE is
excess on owners of one assigned prime, noDelayE is excess on owners
with no a>p. The latter two columns are separate diagnostics.
The Python code uses exact rational H per owner. It bounds log by
the atanh expansion after binary range reduction, takes integer
square roots, and checks every threshold comparison against both
endpoints. Empty bands and nonempty bands with no assigned primes
are retained. At 47 the least and mandatory sets coincide. Of
1,463,615 positive-excess owners, 1,456,261 have one prime. They
contribute about 0.507754 of the 0.869798 excess. Multiplicity
is not necessary to create excess. This observation is finite only.

Lean replay with the repository pin and manifest:

    lake build Finite
    mkdir -p .lake/build/lib/lean/research
    lake env lean -o .lake/build/lib/lean/research/Middle.olean research/Middle.lean
    lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/Delayed.olean research/Delayed.lean
    lake env leanchecker -v research.Delayed

The Lean proofs handle the exact quotient index, early-window necessity,
missed-window excess, finite summation, and the single prime-set budget.
The analytic bounds (including the localized prefix lemma, Suzuki input
and upper sieve) are written mathematics, outside the Lean audit.
