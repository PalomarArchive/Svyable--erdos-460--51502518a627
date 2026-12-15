# Cyclic zero-cone moment certificate

Let C be an integer-valued sequence of period P with |C(n+1)-C(n)|<=1.
Fix a natural k with 2k+1<=P. Define S=sum C and T=sum C^2 over one
complete period and E_k=T-(2k+1)S+P*k*(k+1).

**Theorem:** 3 E_k < k(k+1)(2k+1) implies C(n) != 0 for every n.

Proof. The polynomial g(x)=(x-k)(x-k-1) is nonnegative for integer x.
If C(z)=0 then C(z+r)<=|r| for -k<=r<=k, using the unit-step condition.
The 2k+1 positions are distinct modulo P. On x<=k, g is decreasing,
so the sum of g over this cone is at least
k(k+1)+2*sum_{j=0}^{k-1}j(j+1)=k(k+1)(2k+1)/3.
The remainder of the period has nonnegative defect. This contradicts
the strict moment certificate. The triangular cycle of length 2k+1,
values min(i,P-i), attains equality, so the threshold is sharp for
general cyclic unit-step sequences. In particular strictness matters.
The earlier single-zero test only uses k(k+1).

Sliding window counts C(n)=sum_{t=0}^{H-1}1_A(n+t) of a periodic Boolean
sequence automatically satisfy the two-sided unit-step property. Hence
the conclusion certifies that every length-H window meets A, not only
a density statement. It uses actual complete period moments, not a
truncated modulus inventory. This is a new geometry-aware proof
candidate, separate from the pending PR #256. Mathematical priority is
not claimed; the discrete moment polynomial is elementary.

Examples and executed regressions:
- P=30, A coprime residues, H=8, k=2: S=64,T=148,E=8. Old threshold 6
  fails; new threshold 10 proves no empty window.
- P=2310, H=60,k=12: S=28800,T=360792,E=1152<1300.
  Actual minimal zero-free length is 14. The bound is not optimal.
- Across 646 wheel/window pairs, the old test certifies 356 and the
  cone test 496. Root parameter searched over 1..min((P-1)//2,floor(mean)+3).
  The cone test had no false positive. On the 2310 wheel H=1..144, the
  old test certifies 0 and the cone test 81.
- 3640 exhaustive small cyclic unit-step cases (periods 3..7, values
  0..3, admissible k), plus 9 sharp triangular cycles.
Independent regression code is check.py. The CI proof-only audit is
standalone core Lean 4.36, no dependency on the pending wheel transport.

Exact moment bridge for fixed coprime wheel (written): with P the period,
p=phi/P, and normalized pair kernel K(d), let D(t)=t-sum_{d=1}^t K(d).
Then Var(C)=Hp(1-p)-2p^2 sum_{t=1}^{H-1}D(t).
Insert S=P*Hp and T=P*(Var(C)+(Hp)^2) into the cone criterion.
The weighted defect source in #256 targets the underlying identity.
This is not a uniform proof of #460: the full active prime set must be
included, the period can be huge, and effective window lengths/greedy
ownership still require a same-endpoint argument. No Palomar submission.

## One-sided cone: actual nested activation

For the anchored convention n-a with increasing active prime sets in a,
C(n)=sum_{a=L}^U I_a(n-a) satisfies C(n+1)<=C(n)+1, since after shifting
the summation index each interior event has one extra activation layer;
only one new boundary bit can be added. In increasing spatial position
i=U-a, this is precisely nestedWindow with increasing allowed residue sets.
The same argument on a forward cone of k+1 distinct positions now gives
3 E_k >= k(k+1)(k+2) whenever a zero occurs. Strict reversal certifies
every endpoint. No symmetric Lipschitz premise is needed.

Symmetric-step falsifier in the full nested cutoff model: primes 2,3,
offsets 1..4, n mod 6 = 5 to 0, C decreases from 3 to 1. We must use
the asymmetric theorem, not the larger symmetric threshold.

Executed independent tests: 18066 one-sided cyclic unit-rise cases
(periods 2..7, values 0..3, all k from 1 to P-1), zero false positives.
For the full nested live-prime windows with cutoff prime lists through
11 and U below the next prime, 167 windows were tested. Exactly 34 were
zero-free. With the same admissible root search, the scalar and the
one-sided cone tests each certified 16. Thus the new threshold is a
strict mathematical strengthening but does not yet improve the number
of certified windows in this small nested #460-specific test set.
The arithmetic pair-count bridge and a uniform bound are still required.
