# The first surviving offsets and independent control of proper terms

Written proof + finite replay + Lean-certified finite core
(`research/EscapeCore.lean`). The sieve estimate, CRT prescription,
first-window theorem, and middle-band bound are NOT Lean-certified.
Base 2dd20eeff17a6455433680dd3c74eb99b758ef57.
Use the strict cutoff 1 <= a < n. Let B(n) be the offsets selected
with initial zero and U(n) those without. Write W for reciprocal weight.
Each scan exists and is unique by recursion on offsets (the prior set
decides the next bit). Taking successive accepted offsets therefore
agrees with taking successive least eligible choices below n. The mark
1 always survives for n > 1 under the strict cutoff (offset a = n
would give mark 0; see `offset_eq_anchor_mark_zero` in the Lean core). Adding offset n changes weight by at most 1/n.

## Exact shift

For n >= 2, U(n+1) = {1} union (1+B(n)). The first mark is n and
the remaining scan is identical mark by mark. Thus
0 < W(U(n+1))-W(B(n)) = 1 - sum over B(n) of 1/(a(a+1)) <= 1/2
by telescoping and acceptance of 1. Full divergence is equivalent.
Rough labels need not shift because the threshold changes.

## Converse to the primorial construction

Let q be the least prime not dividing n. Every 2 <= a < q is
blocked by the anchor. If q < n it survives since gcd(n-q,n-1)
divides q-1 and every prime dividing q-1 divides n, hence cannot
divide n-1. Thus for 2 <= D < n the anchored minimum 1 is attained
iff the primorial through D divides n. The least start is the least
multiple strictly above D. Shift by one for the unanchored minimum
3/2 through D+1. This strengthens the sufficient construction in
PrimeReservationAndLocalObstruction.md. By the prime number theorem
D <= (1+o(1)) log n along growing such prefixes.

For even n, through min(2q,n-1) the survivors are exactly 1 and
the primes p in [q,2q] not dividing n. Indeed composites have a
factor below q. The remaining offsets are odd and their marks avoid
all primes below q by coprimality to n and divisibility of n by
those primes. Any shared prime r >= q divides an even difference
strictly below 2q, impossible since r is odd. At 2q+1 < n only
offset 1 can conflict, precisely when q divides n-1, subject also
to the anchor test. At n=10, q=3, offset 7 passes the anchor but
shares 3 with mark 9. For odd n the extension fails already at
n=5, a=3. The first-survivor assertion still holds.

## Prescribing the rough/proper split with the entire selection fixed

Fix any odd prime q and list the primes q=p0 < ... < pk < 2q.
For EVERY subset T of indices 1,...,k there are infinitely many
even n > 2q with this least omitted prime, selecting 1 and ALL
these primes through 2q, with precisely the p_i for i in T proper.

Set n=0 modulo each prime below q. For each j<k set n modulo p_j
to p_(j+1)-p_j if j+1 belongs to T, otherwise 1. Set n=1 modulo
p_k. CRT gives an infinite progression. All assigned residues at
and above q are nonzero and smaller than their moduli. The window
theorem gives the selection. For a selected p_i, a prime divisor
of n-p_i at most p_i must be an earlier p_j. Since p_i < 2p_j
the required residue is the even difference p_i-p_j. This never
equals 1 and matches a prescribed difference precisely for the
chosen successor. Offset 1 is rough. This proves the claim.

Consequently the full reciprocal weight on this window is fixed
while the rough contribution beyond q can be zero or the entire
remaining weight. No positive fraction of that remaining weight
is necessarily rough. This construction controls no later windows.
Example q=3 gives n=8 versus 16 through offset 5: both select
{1,3,5}, with marks 7,5,3 versus 15,13,11. (Correction: an earlier
draft said n=10; in fact B(10) cap [1,5] = {1,3}, since offset 5 has
mark 5 sharing the factor 5 with the anchor. The Lean core certifies
these controls as `window_q3_controls`, and escape.py asserts them.)

## Uniform tail for any admissible set

Here is a self-contained sieve estimate. In A < a <= 2A, A an
integer >= 2, at most z=floor(A^(1/5)) selected marks have a
prime factor <= z (charge one such prime injectively). Count the
others in the clipped interval of length at most A. On squarefree
indices d <= z put G=sum 1/phi(d), y_d=mu(d)/(phi(d)G), and
lambda_d=d sum over squarefree m <= z divisible by d of mu(m/d)y_m.
Then lambda_1=1, |lambda_d|<=d and by inversion
sum over multiples d of r of lambda_d/d = y_r.
The square of the sum of lambda_d over divisors of a mark majorizes
the sifted indicator. Counting multiples with error <=1 gives
at most A/G + O(z^4), since the quadratic form with entries
1/lcm(d,e) is sum_r phi(r)y_r^2 = 1/G by expanding gcd(d,e).
G dominates the squarefree harmonic sum, which is at least the
ordinary harmonic sum through z divided by sum_{k>=1} 1/k^2
(write each integer uniquely as a square times a squarefree part).
Thus the shell costs O(1/log A), including the charged marks.
Dyadic summation gives (for non-integer Y round up; the initial
partial shell sits inside the integer shell (floor Y, 2 floor Y] up
to O(1/Y) boundary weight, and the final partial shell is bounded
by the full shell bound at its scale) for 2 <= Y <= n
a tail O(1/log Y + log(log n/log Y)). In particular a fixed
power cutoff costs O_theta(1). This is standard sieve reasoning.

For a negative answer it now suffices to find C and unbounded
primorial starts n=P(Y) with selected weight on Y<a<sqrt(n)
at most C. The estimate above only gives O(log log n) there.
Conversely divergence on that band for these starts alone would
not prove the full question. No claim of resolution or priority.

## Replay

Run python3 research/escape.py from the repository root (the checker
refuses to run under python3 -O, where its asserts would be stripped).
The checker compares gcd and factor scans on finite prefixes, asserts
positive controls (n=8 and n=16 select {1,3,5} through offset 5), the
falsifier control (n=10 selects only {1,3}; offset 5 is blocked by the
anchor), and the strict-cutoff boundary control (n=2 selects {1}).
It tests all 88 CRT masks for odd prime q through 23.
Run lean research/EscapeCore.lean with the pinned 4.36.0 toolchain for
the Lean core; it prints axioms for every theorem. See Chojecki v2 for the rough convention
and the README for Eric Li's separate analytic work and attribution.

## Test ledger by dependency

Numbers refer to the attack list. Grouped open items identify what
was not verified here. No timing or sample is a proof.

* 1,6,10: original editions and complete registry history unverified.
  Chojecki v2 sections 1–2 distinguish unrestricted insertion of n+p
  for primes p>n, which contributes nothing below n.
* 2–5,7–9: shift and recursion above. B(4)={1,3}, U(4)={1,2,3}.
  Target for every scan family satisfying Greedy b n (A n) is
  Tendsto (fun n => weight n (A n)) atTop atTop.
* 11–14,16–18,20: sieve above. Its bound grows as log(1/theta)
  for Y=n^theta>=2. Improving finitely many shells saves bounded
  weight. 15: no complete duplicate audit. 19: composite m<n
  has least factor <=sqrt(m)<sqrt(n), hence cannot be rough there.
* 21–25,27–28,30: exact prefix and middle band above. 26,29:
  positive but bounded budget optimization remains open.
* 31–33,36: a shared prime with earlier b divides a-b<=a.
  Each rough mark with 2^j<a<=2^(j+1), a<n contributes at least
  2^(-j-1). Primorial through the last endpoint kills every predetermined
  finite list of such shells (j <= J) simultaneously, taking a multiple
  above the cutoff; one fixed start does not kill shells at arbitrarily
  large offsets.
* 34–35,37–40: missing endpoint control. A sufficient condition is
  that for some fixed c>0 the sum of 1/j over j>=1 with at least
  c 2^j/j rough offsets in those shells tends to infinity with n.
  The CRT examples obstruct a local replacement by rough mass.
* 41–42,45,48: partition selected offsets by least factor >a
  (infinity at mark 1) versus <=a. Nonnegative proper mass alone
  cannot bound the other summand. See the two extreme masks.
  Prefix zeros say nothing about full zeros.
* 43–44,46–47,49–50: no uniform conditional full-tail mean or
  independent classification replay here. The shift changes labels.
* 51–60: separate numerical and kernel audit of the #41/#42
  certificates outstanding; this branch does not replay them. The Lean
  core here certifies only the finite levers named below.
* 61–65,67–70: reserve distinct prime factors as in escape.py.
  Owner b of r blocks exactly floor((D-b)/r) later offsets through
  D<n with harmonic cost sum_{1<=t<=(D-b)/r} 1/(b+tr).
  These lists overlap: n=6,a=4 blocked by zero, while n=10,a=4
  is blocked by zero and 1 via 2 and 3. A prime has one owner,
  an offset may have several. 66: no sharp cut estimate.
* 71,79,80: bounded deterministic cross-check. 72–78: statistical
  campaign deferred because it cannot certify uniform endpoint
  behavior. No fitted concentration claim.
* 81–85: density one misses powers of two. Conditioning on the
  all-proper mask forces the indicated labels with probability one.
  Primorial multiples defeat any predetermined finite shell list.
  All weights here use 1/a without averaging.
* 86–90: sieve derived above, original source audit incomplete.
  Sharp parity and endpoint failures recorded above.
* 91–100: lead is the prescribed split. No global sequence bound or
  novelty claim. Lean certification covers the finite core only
  (tests 11 and 31 steps, shell charging count, q=3 controls, strict
  cutoff); see replay and missing band.

## First-hour audit addendum (tests 11-15, 21-24, 31-33)

Independent recheck of the three levers, same labels: written argument,
finite replay, Lean core below. No resolution, no novelty claim.

* 11-14 shell bound: the Selberg weights are consistent
  (`lambda_1 = 1`, `|lambda_d| <= d`, inversion identity as stated);
  the error is `O(z^4) = O(A^(4/5))` at `z = A^(1/5)`, and
  `G >= c log z` via the square-times-squarefree decomposition, so a
  shell `(A, 2A]` costs `O(1/log A)` for ANY pairwise coprime selection,
  greedy or not. Dyadic sum: tail from `Y = n^theta` is `O_theta(1)`,
  constant growing like `log(1/theta)`. This is the cheapest real lever
  and it is one-sided: it caps large offsets, it cannot force divergence.
* 15 duplication: standard Selberg upper-bound sieve; no complete
  #460/#1210 literature audit was done in this pass, so no priority
  claim for the corollary.
* 21-24 CRT negative route: primorial anchor kills offsets `2..D`
  exactly (converse included above), so `D = O(log n)`; combined with
  the shell tail, a negative answer is reduced to bounding selected
  weight on the middle band `Y < a < sqrt(n)` along primorial starts.
  That band is the named missing lemma; the shell estimate alone
  gives only `O(log log n)` there.
* 31-33 rough inclusion: shared prime `p | m, b`, `m < b`, forces
  `p <= b - m <= n - m`; rough marks are forced in both conventions.
  Primorial starts kill every predetermined finite list of dyadic
  rough shells simultaneously (one fixed start does not kill shells at
  arbitrarily large offsets), so no single-shell rough lower bound is
  uniform (test 33 mechanism).

Lean core: `research/EscapeCore.lean`, core-only (no Mathlib import),
pinned Lean 4.36.0, exit 0, axioms inside the standard three
(`propext`, `Classical.choice`, `Quot.sound`; printed per theorem in
the file). It certifies test 31's prime-divides-difference step and
its anchor form `prime_le_anchor_sub`, test 11's charging injection
(charged primes distinct) and the shell counting bound
`charged_marks_count_le` (at most z-1 charged marks, via
`nodup_length_le_pred`), the q=3 window controls
`window_q3_controls` (n=8 and n=16 select offsets 1,3,5; n=10 does
not select offset 5 — axiom-free `decide`), and the strict-cutoff
boundary `offset_eq_anchor_mark_zero`. The sieve estimate, CRT
prescription, first-window theorem, and middle-band bound are NOT
Lean-certified. QA note: the counting bound and controls were added
after independent audit caught the n=10 example error, a vacuous
`python3 -O` checker guard, stale "no Lean" labels, and an unqualified
"every dyadic shell" claim; all four are corrected above.

Replay: `python3 research/escape.py` (PASS, 88 CRT masks) and
`lean research/EscapeCore.lean` with the 4.36.0 toolchain.
