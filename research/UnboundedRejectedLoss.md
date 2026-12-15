# Unbounded overcount in an anchored packing comparison for Erdős 460

**Theorem.** Fix any real C and natural K. There are natural A > K and M > 0
such that for **every** n = A + Mj with j natural,

    ∑ min(1/b, L(n,b)) > C.

The sum runs over K < b < n with b > 1, gcd(n−b,n) = 1, n−b odd,
and both n−1 and n−b divisible by 3. The same fixed finite subset of
these offsets already suffices on the entire progression.

For prime p set k = floor(log₂ p) and H(p) = 2^k k(k+1). The loss is

    L(n,b) = max(0, ∑ 1/(b+p) − 1/b),

where the inner sum is over primes p dividing n−b with b+p < H(p).
All arithmetic is exact. The final sum coerces the rational loss to ℝ.

The principal Lean statement is
`Erdos460.Packed.Rejected.unbounded_rejected_loss` in
[UnboundedRejectedLoss.lean](UnboundedRejectedLoss.lean).
The stronger fixed-set construction is `persistent`. Lean also proves
`excluded` and `exclusive`. Offset 1 rejects every such b, and any set
of pairwise coprime translates can use at most one. The strict anchored
scan is [AcquisitionFixedPoint.Greedy](AcquisitionFixedPoint.lean).

## Why this quantity arises

[DyadicToll.lean](DyadicToll.lean) and [PackedChallenge.lean](PackedChallenge.lean)
give a uniform truncation for any compatible set T of offsets. Discard d
if some prime p dividing n−d has d ≥ H(p). Its weight costs at most
1/H(p), and each p pays at most once. The total cost is at most 1 by
telescoping 1/(k(k+1)) over dyadic blocks.

A selected b outside T can block at most one retained d of T per prime p.
The gap is at least p. Paying for 1/b leaves at most L(n,b) in excess.
[PrimePressure.comparison](PrimePressure.lean) thus gives

    W(T) ≤ S(n) + 1 + E,

where S(n) is the anchored greedy sum through n−1 and E bounds total
loss over every compatible set of possible replacement offsets outside T.
The predicate Closed records which offsets survive the earlier-choice test.
[PressureWitness.lean](PressureWitness.lean) includes an exact finite example
at n = 30085, b = 46.

The new theorem rules out a constant bound on the sum over all eligible
centers, even after the cutoff, parity restriction and cap above. A compatible
set can take at most one of the witnesses. The theorem leaves open the
uniform estimate with compatibility and greedy order retained. It settles
neither full divergence nor the existence of bounded greedy sums along an
unbounded sequence.

## Proof

Take a = K + 32. Mathlib's `not_summable_one_div_on_primes` supplies a finite
set of primes ≥ a with arbitrarily large reciprocal sum. Process the smallest
three p < q < r in turn. Retain r if r ≤ 2p. When r > 2p, the three terms
cost at most 3/p ≤ 6/p − 6/r. This telescopes with the next step. In the
other case 3/p ≤ 6/r. The formal induction gives

    sum over input primes ≤ 6/a + 6 times the sum over retained r.

For each retained r take b = 2r or 4r so that b is 1 modulo 3.
The b are distinct because all r are odd. Specify n congruent to b modulo
p and q, and to 1 modulo r, 2 and 3. The triples are disjoint. The Chinese
remainder theorem supplies a common progression starting past every b.
Hence b is coprime to n, n−b is odd and offset 1 rejects b.

Since p ≥ 32 and b ≤ 8p, both p and q pass the cutoff. The two terms
1/(b+p) and 1/(b+q) sum to at least 2/(b+r) ≥ 4/(3b), giving
L(n,b) ≥ 1/(3b) after paying 1/b. The capped sum therefore diverges
in the sense of the stated threshold theorem. All steps are checked in Lean.

## Reproduce

Base [845af1d](https://github.com/Svyable/erdos-460/commit/845af1dce4134112504e8f0458cb1a33a0131ea5),
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The four supporting packing modules recover the standalone proof
`Erdos460Packed.lean` (SHA-256
`88ed59e5a66dbe79b76b2f52d033af6b09447866b1e0eb7bcf6497f4f5b533ca`).
The final module proves the infinite progression statement and the cap.

```bash
lake exe cache get $(awk '/^import Mathlib\./{print $2}' research/UnboundedRejectedLoss.lean)
lake env bash research/check-rejected-loss.sh
```

The script uses a fresh build directory, promotes warnings to errors,
audits printed dependencies and runs independent exact CRT checks.
The Python tests are regression examples. No theorem depends on their output.
