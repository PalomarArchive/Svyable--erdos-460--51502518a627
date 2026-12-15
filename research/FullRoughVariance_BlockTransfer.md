# Full self-rough variance via block transfer

2026-12-12. Written AI-assisted argument, not Lean-verified. This duplicates the earlier full-variance argument in research/FullVarianceLogShells.md; no new mathematical priority is claimed. Companion to CenteredRoughLaw_Q419.md.

## Apex
For L(n)=sum_{1<=d<n} I_d(n)/d, where I_d(n) indicates no prime <=d divides n-d, prove
sum_{N<n<=2N} (L(n)-mean_N L)^2 = O(N).
This is the full variance target discussed by Eric Li, arXiv:2606.17955v1, Proposition 4.17 and §13. No finite-u asymptotic, prime pair conjecture, or RH assumed. The fixed-power asymptotic in Question 4.18 is NOT claimed.

## Proof candidate
1. Choose a sufficiently small fixed theta>0 so that s>=1/(2 theta) meets the dimension-two beta-sieve fundamental lemma's minimum s threshold. Li's Lemma 4.3 / Appendix A.1 supplies uniform O(exp(-c s)) relative error plus O(N^{1/2} log N) absolute error with s=log(N)/(2 log z). This underlying unconditional theorem applies for all sufficiently large s, not only sequences tending to infinity. Re-run the one/two-residue proof at fixed theta; do not cite Lemma 4.5 outside its stated asymptotic range without this step.
2. In the companion note's log-scale blocks from K=2 up to Y=N^theta, the relative error contribution to the sum of L2 block norms is O(sum_{j>=0} exp(-c' 2^j/theta))=O(1); diagonal norms and additive errors also sum to O(1). The offset 1 is deterministic. Thus || L_{<=Y}-mu_Y ||_{L2(N<n<=2N)}=O(1).
3. Handle the high-offset tail deterministically. In every dyadic offset block D<=d<2D with d<n, roughness implies n-d avoids residue zero for every prime <= D^{1/4}. Equivalently d avoids n mod p. The standard dimension-one upper-bound sieve, on the entire interval [D,2D), gives at most C D/log D such offsets uniformly in n and D>=3; this is the same kind of bound used by Li in Proposition 5.1 (use his Lemma 2.3; Lemma 2.2 has a different parameter range). Pad the final partial block rather than applying the estimate to a very short interval. Hence block weight <= C/log D. Sum dyadic blocks from D about Y to 2N:
sum_{Y<d<n} I_d(n)/d <= C' [1 + log(log(2N)/log Y)] = O_theta(1),
uniformly in N<n<=2N. No independence or asymptotic for the high tail is needed to bound its L2 norm.
4. Minkowski gives || L-mu_Y ||_2=O_theta(1). Centering at the actual dyadic mean can only decrease squared error, giving the apex. Since theta is fixed, theta-dependent constants are absolute after choosing it once.

This also gives mean-square concentration about mu_{N^theta}, which differs from e^{-gamma} log log N by O(1) using quantitative Mertens (or use the exact mu for a minimal dependency statement). It does NOT prove a limiting distribution for the full L(n), since the bounded high-offset tail has not been shown to converge to a constant or law. It also does not give the finite-u two-dimensional kernel requested in Question 4.18.

## Falsifier and wall
The first thing to audit is the uniform beta-sieve estimate at fixed, sufficiently large s; inspect the theorem Li cites and rederive the dependence on the local dimension constant. The second is the uniform upper-bound sieve for a translated interval of length D with z=D^{1/4}. If either bound cannot be justified, keep the subpower law as a separate result. No proof using unproved sieve hypotheses may be marked unconditional. Next Lean theorem: a deterministic dyadic tail bound derived from a proved translated-interval upper-bound sieve, then finite block Minkowski.
