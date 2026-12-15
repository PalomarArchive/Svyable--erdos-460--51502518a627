# Exact second-window owner theorem — finite advance, not a solution

Base: `2dd20eeff17a6455433680dd3c74eb99b758ef57` (Lean 4.36.0).
PR #43: requested head `4615315803303240d40ed0b18f5d8ad61520fbdc`;
observed live head `72e67ff67ed28a400afadac8103fb898c4b7a89d`.
Escape.md, EscapeCore.lean and escape.py are byte-identical across these
heads. The later Middle.md adds a distinct-witness prime-cost lower bound
and explicit failures of unit-cost transfer; that argument is written,
not a kernel-certified asymptotic result. #44 was read at its live and
requested head `4f6aea1b7b177bd998f472df5226fff229e75773`: its bracket
has an antitone-weight hypothesis and its covariance conclusion is about
a profinite model. No covariance result is transferred here.

## Theorem

Let n be even, q >= 3, and every integer k with 1 < k < q share a
nontrivial factor with n. Let B be the anchored greedy positive offsets
with strict cutoff d < n. For every 1 < d < n with d <= 3q,

    d in B iff gcd(n-d,n)=1 and gcd(n-d,n-1)=1.

If d is anchor-eligible, rejection occurs **iff**

    d = 2p+1, p >= q, and p divides n-1.

The witness p is prime, is unique (p=(d-1)/2), and is owned by offset 1.
No two positive eligible offsets with earlier offset >1 collide through
3q. For q the least omitted prime, the small-cover premise follows by
factoring k into primes below q. In particular it holds for primorials
with q the next prime. The proof uses the exact offset recurrence, not
the profinite bracket or the uniform sieve. The offset recurrence is
defined in the core-only file; transport from the repository Mathlib
Finset Greedy interface and the prime-factor implication for small cover
are elementary written identifications, not separately Lean-checked.

Proof: anchor eligibility implies both offsets and any shared gcd g are
odd and coprime to n. A conflict gives g >= q, and d-a = kg, with k
positive and even. As d-a < 3q <= 3g, k=2. If a>1, eligibility gives
a>=q, so d<=3q forces a=g=q and then g divides n, contradicting eligibility.
Thus a=1. Every nontrivial divisor of g is also coprime to n, hence at
least q; a proper one would imply g>=2q, impossible. Conversely p dividing
n-1 and d-1=2p divides n-d, so offset 1 rejects d.

Boundary: inclusive 3q is valid. The next odd offset can fail: n=14,
q=3, d=11 is anchor-eligible and coprime to offset 1, yet shares factor 3
with earlier accepted a=5. A q=5 control is n=72, d=17, a=7.

## Exact mask obstruction (written corollary)

In the second window 2q<d<=3q for q>=5 least omitted prime, every
anchor-eligible offset is prime, because a composite below q^2 has a
prime divisor below q. Only safe-prime-shaped offsets d=2p+1 can be
rejected by greediness. All other eligible offsets must be accepted.
For q=3 the general gcd rule also handles the composite endpoint 9.

In the successor-residue CRT construction of Escape.md, p in [q,3q/2)
with prime d=2p+1 has residue n mod p equal to either 1 or the even
successor gap. If d is kept anchor-eligible by assigning it a nonzero
residue, its rejection bit is the complement of the corresponding
successor-proper bit. This restriction is on that construction, not
every possible CRT prescription of rough/proper labels. No rough/proper
label transfer via the endpoint shift is used.

This kills the arbitrary second-window acceptance-mask route at offsets
not of shape 2p+1. For the eligible offsets of that shape it gives exact
residue conditions, with the same owner 1. It does NOT control a growing
list of windows. The new theorem saves only a fixed-ratio shell; the
existing O(1/log q) shell upper bound cannot sum this into a constant
middle budget. Beyond 3q, other owners appear. No conclusion about full
divergence follows, not even on primorials alone.

## Exact remaining obligation

Let P(Y) be the primorial and D=floor(sqrt(P(Y)-1)). The negative route
still needs a constant C such that for every K there is Y>=K with

    sum_{a in B(P(Y)), Y<a<=D} 1/a <= C.

The competing all-n positive route must control actual owner loads, not
just distinct witness-prime cost. The live #43 proposed sufficient excess
bound is still unproved: for all sufficiently large Y choose an assignment
of blocking primes to rejected offsets with qualifying distinct prime
reciprocal mass H_a at each middle owner, and show

    sum_{Y<a<=D, a selected} max(H_a - sqrt(log Y)/a,0) = o(log Y).

This is a sufficient lemma for divergence on primorials (using the
written simultaneous-prefix lower bound in #43), not all-n divergence.
The exact second-window theorem identifies the first region with no
middle-owner blocking, but cannot bound late acquisition or multiplicity
after it. A bounded subsequence cannot be inferred from finite samples.

## Reproduction

```sh
lean -DwarningAsError=true research/SecondWindow.lean | tee audit.log
python3 research/second-window-check.py
python3 -O research/second-window-check.py
```

Use pipefail when piping the Lean command. Exact local Lean 4.36.0 run:
seven named declarations, standard three axioms only (sharp finite
control has none); exit zero with warnings treated as errors.
Independent gcd and bounded-prime reservation scans agreed on 5000 even
anchors and 5 primorials. All 88 successor masks and 108 linked
second-window decisions passed, including with optimized Python. The
bounded-prime scan is exact since any shared prime divides a positive
offset difference within the prefix. The unchanged #43 escape.py also
passed 9999 consecutive anchors, 5 primorials, 88 masks and the -O guard.

No fresh external priority, registry or FC search was done; existing
registry notes are not a current verification. No submission, contact,
issue or merge. Exact-head Actions and independent fresh-checkout replay
remain to be observed.
