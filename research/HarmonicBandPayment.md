# Variable-tariff harmonic compression (Erdős 460)

Status: **WRITTEN finite bridge + Lean candidate, not a resolution**. No claim that this abstract sufficient condition holds for genuine primorial owners, no historical novelty claim. AI-assisted.

## Scan and exact target
The full truncated greedy reciprocal sum (both anchor conventions) is distinct from proper-only nondivergence. See [Erdős 460](https://www.erdosproblems.com/460), [discussion](https://www.erdosproblems.com/forum/thread/460), [Li, arXiv:2606.17955](https://arxiv.org/abs/2606.17955), and the repo README. Upstream FC 460.lean was not accessible at the observed main path. Public Palomar search did not establish a duplicate-free result; registry completeness is unverified. This does not change any registry target.

Prior work: [#86](https://github.com/Svyable/erdos-460/pull/86) at fba2058505824e929681b935d8273d014880bd88 uses the variable tariff k on exponent groups, and requires positive harmonic share for a log-log lower bound. [#87](https://github.com/Svyable/erdos-460/pull/87) at ea8c602abb17c427463ccfeb599d25adf0e21672 uses a **fixed** tariff sqrt(log Y) and a positive fraction of comparable exponent blocks for its stronger quantitative goal. Do not conflate them. The Mira window/variance method is the imported plan, not a transferred theorem. The exact primorial is fixed throughout.

## Backwards induction / bridge
For a genuine group k>=1 let c_k be clipped credit and w_k the disjoint selected reciprocal weight. The previous wallet lemma supplies 0<=w_k and c_k<=k*w_k. For each complete dyadic band B_r=[2^r,2^(r+1)-1], write L=2^r. Then
    sum_{k in B_r} c_k / L <= 2 sum_{k in B_r} w_k.
Proof: c_k<=k*w_k<=2L*w_k; sum and cancel L>0.
For any disjoint family of paid bands with mean credit >=mu>0, total middle weight >= mu * (#paid bands)/2. **Divergence of the number of paid bands alone suffices**, even if their fraction of all bands tends to zero. More generally divergence of the sum of band means suffices; the same per-band inequality sums directly. This is weaker than demanding a positive share of the total harmonic weight when the goal is mere divergence rather than a quantitative log-log rate. No assumption that every shell or group pays. The reduction direction is explicit: genuine band means + disjointness imply primorial middle divergence. This still does not imply full all-n divergence.

## Perturbation pair / falsifier
Take k=1,...,2^m. Both credit vectors have exactly half ones and half zeros, mean 1/2 and variance 1/4. Set abstract weight w_k=c_k/k (exactly satisfies the payment interface). In terminal-half placement all ones occur at k>2^(m-1), so total weight <1. In alternating placement each full dyadic band from r=1 has half ones and pays at least 1/4, hence total >=(m-1)/4. Identical ordinary mean, density and variance do NOT fix the variable-tariff conclusion. These are abstract wallet countermodels, NOT realizable primorial sequences. The fixed-tariff #87 argument is not falsified. Boundary: upper tariff 2L can attain equality in the abstract interface; remove cap and c=1,w=1/3,k=3,L=1 fails. Null: all zero. Exact Fraction replay tests the pair through m=13 and random bands without relying on Python assert.

## Exact wall / next flip
Prove, for exact P(Y), a uniform positive clipped-credit mean on a number of disjoint complete dyadic bands of *group indices* tending to infinity with Y; or directly show the sum of these means diverges. This is a third scale, beyond the owner shells and exponent groups. Even very sparse good bands suffice. No pointwise control inferred from endpoint density, no APR estimate imported. A next negative test is to measure the actual band means (not terminal partial bands), using the #84/#86 owner census and independently verified chronological ownership. For the asymptotic gate the analytic AP/delay correlation remains open.

Repro: lean -DwarningAsError=true research/HarmonicBandPayment.lean; python3 research/check_harmonic_band.py; python3 -O research/check_harmonic_band.py. CI pins the exact head toolchain, checks five axiom lines and standard-axiom allowlist. Local Lean unavailable; pending exact-head CI.
