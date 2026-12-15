# A 3-of-60 local obstruction for Erdős #460

**Status:** unconditional finite theorem, with Lean candidate in
`research/owner-wheel/OwnerWheel30.lean`, replay in `replay30.py`.
Independent exact-head CI is required; this is **not** a resolution of
pointwise divergence. Built on the pinned exact branch of draft PR #122,
`5b675c136e17baf956dd2b83e941c60b3bca85b7`.

## Exact local theorem

Assume \(30\mid n\), and let \(b\) be a positive owner with
\(\gcd(b,30)=1\). A target \(a=b+2p<n\) must satisfy:

* \(p\) prime and \(p\mid n-b\);
* \(n-a\) is quarter-rough in the offset sense:
  every prime \(q\mid n-a\) has \(a<4q\);
* \(a\ge20\).

Then \(p\) and \(a\) are coprime to \(30\).
For a fixed reduced residue class of \(b\bmod30\), exactly
**three** of the eight reduced residue classes of \(p\bmod30\)
also satisfy \(\gcd(b+2p,15)=1\).

Proof of the first assertion: if \(q\in\{2,3,5\}\) divided \(p\),
then \(q\mid n-a\), contrary to \(a\ge20\ge4q\).
If \(q\mid a\), then \(q\mid n-a\) since \(q\mid n\), again contrary
to quarter-roughness. For the count, \(p\) is a unit modulo each
of \(2,3,5\), and for each of the odd \(q\in\{3,5\}\) the further
condition \(q\nmid b+2p\) removes exactly one unit class:
\(q-2\) classes remain. CRT gives
\((3-2)(5-2)=3\) classes modulo \(30\).

Since \(a=b+2p\), the three possible \(p\bmod30\) residues
give three \(a\bmod60\) residues. Partition an arbitrary interval
\([L,U]\) by quotient \(\lfloor(a-L)/60\rfloor\). Within each block
each of the three residues occurs at most once. Therefore

\[
 \#\{a\in A\}\le
 3\left(\left\lfloor\frac{U-L}{60}\right\rfloor+1\right)
\]

for any finite family \(A\) of such targets.
This is the statement of `owner_interval_capacity_thirty`.

The previous one-owner 3-wheel spacing theorem gives only one
target per 12 slots, or as many as five per 60 slots.

## Sharpness on a genuine greedy history

Take \(n=6,636,450\), select offset zero initially, then run the
strict scan of \(a=1,\dots,n-1\). Through offset 53, the selected
offsets (including zero) are

\[
0,1,7,11,13,17,19,23,31,43,47,49.
\]

The selected owner \(b=7\) blocks three quarter-rough targets:

| target \(a\) | witness prime \(p\) | \(n-a\) factorization |
| --- | --- | --- |
| 29 | 11 | \(11\cdot603311\) |
| 41 | 17 | \(13\cdot17\cdot30029\) |
| 53 | 23 | \(23\cdot288539\) |

Each \(p\mid n-7\) and \(a=7+2p\).
All three offsets lie in the 60-slot window \([29,88]\).
Hence replacing the bound 3 with 2 is **false even for the
actual anchored greedy process**.

`replay30.py` checks independent gcd and factor-owner histories
at 80 endpoints divisible by 30, verifies all eight wheel residue
cases, and validates this sharpness example under Python and Python -O.

## Why this is not yet a divergence proof

The wheel is a **local capacity bound**, not a uniform weighted
budget over all owners. One owner can own many distinct large prime
factors of \(n-b\) over many wheels. To deduce \(S(n)\to\infty\)
one must still derive a pointwise lower supply of demand offsets
whose reciprocal weight cannot be paid for by those owner fibers
simultaneously. No such global quantitative bridge has been
established here.

## Verification target

Pinned source dependencies for `OwnerWheel.lean`:
Lean v4.33.1; Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`.

Compile in a directory containing `HalfRough.lean`,
`QuarterRough.lean`, `OwnerWheel.lean`,
`OwnerWheel30.lean`:

```sh
lean -DwarningAsError=true -o HalfRough.olean HalfRough.lean
lean -DwarningAsError=true -o QuarterRough.olean QuarterRough.lean
lean -DwarningAsError=true -o OwnerWheel.olean OwnerWheel.lean
lean -DwarningAsError=true OwnerWheel30.lean
python3 research/owner-wheel/replay30.py
python3 -O research/owner-wheel/replay30.py
```

`#print axioms owner_interval_capacity_thirty` is in the Lean
module and CI enforces the standard transitive axiom allowlist
`propext`, `Classical.choice`, `Quot.sound`.
