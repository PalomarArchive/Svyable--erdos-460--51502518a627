# Triple-exponential tails for the profinite rough fluctuations

**Written proof.** For either sieve cutoff of the [log-shell proof](FullVarianceLogShells.md), let F be the centered L² limit of the Haar rough series in [the truncated law](ShortIntervalsAndProperTail.md#4-a-genuine-centered-limit-law-for-the-truncated-full-rough-sums). Its two tails are bounded above on the triple-exponential scale: for sufficiently large t,

    Pr(|F|>t) ≤ exp[−exp(exp(c t))]

for an absolute c>0. The self-rough F has matching lower order on the iterated-log scale in **both** directions. Both proper-only limiting laws have the same upper order, matching the lower order from the existing factorial construction. These are statements about the Haar and proper-only limits, not about the as-yet unidentified residual law of the full integer rough sums.

## 1. Reveal one prime residue at a time

Let Z be Haar on the profinite integers, Q_p the product of primes ≤p, and M_p=E[F | Z mod Q_p]. Put V_d=V(t_d), and set W_<(d) to be the indicator that d avoids the already fixed residue Z modulo every prime <p. Only d with t_d≥p are affected when the residue at p is revealed. The increment is exactly

    [1/V(p)] Σ_(d:t_d≥p) (V_d/d) W_<(d) [1/p − 1_{d≡Z mod p}].

This follows from the conditional local product formula, first on finite sums and then in L². On each fixed finite residue cylinder the conditional sums converge as real numbers, in particular the block summation below represents this increment. We claim the uniform bound O(log p/p).

On a dyadic block (X,2X] with p≤X≤p^K for a fixed large K, the unrestricted counts are ≤X and the specified mod-p class has ≤X/p+1 entries. Using V_d/d≪1/(X log X), the total signed weight in absolute value, *before multiplying by 1/V(p)*, is O(1/(p log X)). The bound also holds for clipped blocks and the sum of these bounds is O_K(1/p).

For X≥p^K use the one-dimensional beta sieve with cutoff the primes <p and level floor(sqrt(X/p)). On a prefix of length H≤X of (X,2X], compare the old-sieved count in the new mod-p class to 1/p times the old-sieved unrestricted count. For the former, parametrize by (d−Z)/p, so the length is H/p+O(1) and each old prime removes one residue since p is invertible there. Both main local products equal V(p−)=Π_(q<p)(1−1/q). A residue count at each squarefree sieve modulus has discrepancy ≤1. The two main terms cancel up to O(1), leaving uniform count discrepancy

    ≪ (H/p) V(p−) exp[−c₁ log(X/p)/log p] + sqrt(X/p).

The same bound holds for intervals clipped by the initial offset threshold for t_d≥p, by taking prefix differences. Summation by parts against decreasing V_d/d and multiplication by 1/V(p) gives block contribution

    ≪ exp[−c₁ log(X/p)/log p]/(p log X)
       + log p / (sqrt(p X) log X).

The first terms sum to O(1/p) by substituting log X/log p in the dyadic sum; the second are geometrically summable. Together with the initial blocks this proves the claimed increment bound. The small primes, or a bounded initial range, can be absorbed into the absolute constant.

## 2. Martingale upper and lower bounds

The same bounded-discrepancy sieve argument, now for primes ≤P and without the new p-class, gives an O(1) bound on the contribution to M_P from d beyond the prefix with t_d≤P. For clarity, between P and P^K an old-rough count in length X is O(X/log P) by uniform upper sieve, which cancels 1/V(P); beyond P^K the centered prefix discrepancy is O(X V(P) exp[−c log X/log P]+sqrt X). Weighted Abel summation is exactly as above. For the prefix with t_d≤P the actual sums are uniformly O(1+log log P), using the crude offset bound blockwise (for the relaxed cutoff the final offset is O(P log P)); the CRT means have that bound too. Thus ||M_P||∞≪1+log log P.

The future squared increment bounds sum to O(log² P/P), even using all integers above P rather than just primes. Apply Azuma–Hoeffding to the martingale difference after P and pass to the L² limit. This also holds conditional on any fixed residue cylinder modulo Q_P because future prime residues remain independent Haar and the increment bounds are uniform. It yields

    Pr(|F−M_P|>u | Z mod Q_P) ≤ 2 exp(−c₂ u² P/log² P).

Choose P=exp(exp(c₃ t)) with c₃ sufficiently small so ||M_P||∞≤t/2; the displayed triple-exponential upper bound follows, after adjusting the constant in the innermost exponential.

For self-rough F, [the primorial drift calculation](CenteredGreedyOscillation.md) gives M_P≈−e^(−γ)log log P on residue 0 and M_P≈(1−e^(−γ))log log P on residue −1, in both cases with O(1) error. Choose P=exp(exp(C₄t)) large so the mean has absolute size ≥2t in the desired direction. Conditional Azuma shows that even within that residue cylinder the appropriate sign exceeds t with probability at least 1/2. The cylinder has mass 1/Q_P≥exp(−P log P) by the trivial primorial bound. Thus each one-sided tail is ≥exp[−exp(exp(C t))], matching the order of the three iterated logarithms but not their constants.

Finally the full Haar relaxed-minus-self-rough band differs from F_U−F_L only by a finite constant (the summable expected band) and a bounded small-offset correction. The [proper-only charging comparison](ShortIntervalsAndProperTail.md#3-independent-direct-proof-of-the-limiting-tail) bounds either limiting proper variable by that band plus a constant, giving the same triple-exponential upper order. The factorial lower tail already proved on the same Haar laws provides the reverse iterated-log order. None of these estimates says that the centered full finite-integer S has its entire law equal to its Haar projection.

Classical inputs: the beta-sieve estimate in [Li v2 (4.13)](https://arxiv.org/html/2606.17955v2#S4), the uniform short interval upper sieve in his Lemma 2.3, Mertens, and Azuma–Hoeffding. No Lean or external review claim.

## Sharp left-tail slope for the self-rough Haar law

For the self-rough cutoff, the actual prefix is nonnegative and its unconditional center is c₀ log log P+O(1). The [shared tail lemma](UniformPrimorialBias.md) yields M_P≥−c₀ log log P−C uniformly, with equality up to O(1) on the residue-zero cylinder. For the upper probability bound, choose log log P=(t−C−2)/c₀ so M_P≥−t+2 and apply Azuma at u=2. For the lower probability bound choose log log P=(t+C′+2)/c₀ with C′ bounding the zero-cylinder drift error; conditional Azuma then gives a negative excursion of size t with at least half the mass of the cylinder. Since this cylinder has mass ≥exp(−P log P), taking three logarithms yields log log log(1/Pr(F<−t))=t/c₀+O(1). This sharp slope is for the Haar left tail only.
