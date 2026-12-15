# Extreme low greedy prefixes: a finite-cutoff small-ball attack

2026-12-07. Written mathematical candidate, AI-assisted research with Sven Hardy Benson. Stacked on PR #24 at 423436844c52273c2c8cbfd32c8c32bbc2b91512; uses its written sieve/martingale bounds and is conditional on their correctness. No Lean certification, independent review, priority claim, or pointwise resolution.

## 1. Statement

Let Z be Haar-uniform in the profinite integers. For either initial-zero convention b, let W_b,D(Z) be the sum of reciprocal selected positive offsets d<=D. Interpret this via the finite CRT greedy rule: take any integer representative n>D of Z modulo Q_D=product of primes <=D and scan the offsets through D. The result is independent of the representative since common prime factors of n-d and n-e must divide d-e (including e=0). The initial offset is not charged.

Write c0=exp(-gamma). There are absolute constants C,K0>0 such that for every fixed K>=K0,

    exp(-(D^(alpha_+) * O(log D))) / K
      <= Pr(W_b,D <= K)
      <= 2 exp(-c D^alpha_- / log^2 D),             (1)

for sufficiently large D depending on K, where

    alpha_- = exp(-(K+C)/c0),
    alpha_+ = exp(-(K-C)/c0).

Enlarge C and K0 so 0<alpha_-<alpha_+<1/2. Equivalently, for either convention,

    exp(-(K+C)/c0)
    <= liminf_D [log log(1/Pr(W_b,D<=K))/log D]
    <= limsup_D [log log(1/Pr(W_b,D<=K))/log D]
    <= exp(-(K-C)/c0).

In particular the logarithm of this stretched-exponential exponent is -K/c0+O(1), with absolute constants. This is an extreme lower-tail statement about the **finite prefix**, not just a fixed-threshold tail of the centered Haar limit. The order D->infinity at fixed K is essential in the stated result.

## 2. Uniform finite-cutoff martingale control

Use the self-rough indicator I_d=1 if Z-d avoids every prime <=d, and L_D=sum_(d<=D) I_d/d. Every self-rough offset is forced, so W_b,D>=L_D. Let

    m_D = E L_D = sum_(d<=D) V(d)/d,
    V(y) = product_(p<=y)(1-1/p).

By quantitative Mertens, m_D=c0 log log D+O(1) for D>=3, uniformly in D. Reveal the independent residues mod the primes in increasing order. Denote conditional expectation given residues through P by E_P.

The proof of the increment bound O(log p/p) in [HaarRoughTripleTails.md](HaarRoughTripleTails.md), section 1, applies uniformly to a *finite* cutoff D: all block sums may be clipped by D. In detail the exact increment is

    (1/V(p)) sum_(p<=d<=D) [V(d)/d] W_<(d)
                               [1/p - 1_(d=Z mod p)],

where W_< is the mask of survival against primes <p. The initial dyadic block bound and subsequent beta-sieve discrepancy estimates of that note are independent of the upper cutoff, and Abel summation works on any clipped prefix. No convergence of the infinite series is needed. Consequently a uniform bound on the squared increments after P is O(log^2 P/P), using even the sum over all integers >P. Conditional Azuma-Hoeffding, on any fixed cylinder through P, yields

    Pr(|L_D-E_P L_D|>=u | Z mod Q_P)
       <= 2 exp(-c u^2 P/log^2 P).                   (2)

This is a finite martingale, not an inference from weak convergence or the tail of a limiting random variable.

For 3<=P<D, the conditional mean of the portion (P,D] is

    sum_(P<d<=D) [V(d)/d] w_P(d),

where w_P(d)=1_(gcd(d-Z,Q_P)=1)/V(P). By the uniform primorial-bias bound in [UniformPrimorialBias.md](UniformPrimorialBias.md), the difference from m_D-m_P is O(1) uniformly in P,D and the residue: subtract the signed tails starting at P and at D. The prefix through P is nonnegative. Hence

    E_P L_D >= c0 log(log D/log P)-C1.               (3)

All constants here are independent of the cylinder. This uniformity, not just a fixed-residue asymptotic, is the key input.

## 3. Upper bound for low prefixes

Fix K and set P=floor(D^alpha_-) with alpha_-=exp(-(K+C)/c0). For sufficiently large D, P>=3 and (3) is at least K+1 if C>C1+1. Conditional on every cylinder through P, W_b,D<=K implies L_D<=K and thus a downward deviation by at least one from its conditional mean. Apply (2), then average over cylinders:

    Pr(W_b,D<=K) <= 2 exp(-c P/log^2 P).

Absorb the floor into the constant. Replacing log P by log D only weakens the bound. This gives the right-hand side of (1).

## 4. Matching low-prefix cylinder

Set P=floor(D^alpha_+) with alpha_+=exp(-(K-C)/c0) and condition on Z=1 mod Q_P. Offset 1 is always selected in both conventions, even when offset zero is initially used: consecutive translates are coprime. Every other selected offset d>1 has gcd(d-1,Q_P)=1, by incompatibility with offset 1. In particular through P+1 only offsets 1 and 2 are possible. On the dyadic blocks between P+1 and P^2, the same uniform interval upper sieve as in [CenteredGreedyOscillation.md](CenteredGreedyOscillation.md), section 2, bounds the number of permitted offsets by O(X/log P) in a block of length X comparable to its left endpoint. The total reciprocal weight through P^2 is therefore bounded by an absolute constant, independently of all remaining residues.

For the tail P^2<d<=D, use Li's pointwise prime-label charging certificate (see https://arxiv.org/html/2606.17955v2#S3 and the cited oscillation note). The small least-prime factors pay a bounded total charge by coprimality; other selected terms lie in the relaxed-rough envelope with cutoff t_d=d/(2 log d). Thus

    W_b,D <= C2 + U_(P^2,D],

where U is the relaxed-rough sum. This holds in the Haar model by taking integer representatives n>D; all tests in the finite prefix are determined by Q_D. For large P, t_d>=P whenever d>P^2. The conditional expected relaxed tail is its unconditional mean plus O(1), uniformly, by subtracting the two uniform primorial-bias tails (now for t_d). Quantitative Mertens and the summable cutoff correction give

    E[W_b,D | Z=1 mod Q_P]
       <= c0 log(log D/log P)+C3.

Choose C>C3+2, so the right side is <=K-1 for sufficiently large D; the floor in P changes the logarithmic ratio by o(1). Enlarge K0 to ensure alpha_+<1/2. Markov on the nonnegative W_b,D implies conditional probability of W_b,D<=K at least 1/K. The cylinder probability is exactly 1/Q_P>=exp(-P log P), using Q_P<=P^P. Hence

    Pr(W_b,D<=K) >= exp(-P log P)/K.

This is the left-hand side of (1). It is important not to infer existence of bounded *full* greedy sums from these prefixes.

## 5. Transfer to integers and remaining pointwise obstacle

For N large let D=floor(log N/(4 log log N)). Then D tends to infinity, Q_D<=D^D<=N^(1/4), and any event on residues modulo Q_D has empirical frequency among 1<=n<=N differing from its Haar probability by at most Q_D/N. Discard n<=D at cost D/N. The full sum W_b(n) dominates its prefix when n>D. Thus for every fixed K>=K0,

    #{n<=N: W_b(n)<=K}/N
       <= 2 exp(-c D^alpha_- / log^2 D) + N^(-3/4) + D/N.

The corresponding prefix event has a lower bound exp(-O(D^alpha_+ log D))/K - N^(-3/4) - D/N, positive for sufficiently large N. In terms of log N, the stretched-exponential exponents are alpha_±+o(1). The lower estimate concerns prefixes only. These bounds do not rule out an infinite zero-density set of exceptional integers and need not improve every existing density-one estimate numerically. Their contribution is the two-sided K-dependent exponent for the extreme prefix event, with the same leading slope 1/c0 for both greedy conventions.

The constructive low-prefix cylinder shows why a proof using only cutoff D comparable to log n cannot force pointwise divergence: low prefix weight is compatible with many actual integers. Controlling the additional weight beyond such a cutoff remains essential. Any application to moving K=K(D), or to cutoffs much larger than log n, needs explicit uniform error control not established here.

## Dependencies and limitations

Classical inputs and attribution are those of PR #24: Li's prime-label charging bound, quantitative Mertens, the uniform beta-sieve discrepancy estimates and Azuma-Hoeffding. In particular (2) relies on the exact increment and clipped-block estimates of its Haar martingale proof; it is not a new independent sieve theorem. This note has no new formal claims, no changes to Comparator/Palomar targets, and no independent novelty search. It should be reviewed together with PR #24's proof package before landing.
