# Prime-label amplification at a single greedy endpoint

Status: unconditional written finite lemma and moment consequence; Lean candidate for the gap and owner uniqueness lemmas, pending exact-head audit. No full Erdős #460 resolution or priority claim. Stacked on audited #264 (893c52c4d6863dfd40f4748201ccf5051d946880).

## Certificate

At one fixed n take the actual anchored greedy selected offsets S. Let R be any finite set of distinct rejected offsets in [D,2D), all below n, with d <= p^3 for every prime p dividing n-d. Let P_d consist of any subset of prime labels p | n-d acquired by an earlier positive selected offset (one owner per prime by greedy pairwise coprimality). No independence assumptions. This can be restricted to the late family U of #264.

**Pair codegree theorem.** For distinct d,e in R, |P_d ∩ P_e| <= 2. If three distinct common primes p,q,r existed, then pqr | |d-e|. Since each prime cubed is at least D, pqr >= D, whereas 0 < |d-e| < D. Contradiction. More generally a window of width W <= L^k and label floor L permits at most k-1 shared prime labels. The proof is exactly the product-divisibility argument, not an averaging statement.

## Quadratic incidence budget

Let N=|R|, M=|union P_d|, t_p=|{d:p in P_d}| and I=sum_p t_p. Double-count unordered pairs of rows sharing a label:

    sum_p binom(t_p,2) = sum_{d<e}|P_d ∩ P_e| <= 2 binom(N,2).
    sum_p t_p^2 <= I + 2 N(N-1).
    I^2 <= M (I + 2 N(N-1)).

The last inequality is Cauchy–Schwarz, including the empty case. If every row has at least m>0 labels, then

    M >= m^2 N/(m+2(N-1))   (N>0).

Indeed I>=mN and I^2/(I+2N(N-1)) is increasing. This is real quadratic pressure on the number of **distinct labels**, not a rank assertion about an arbitrary tensor. All terms refer to one endpoint and one row family. Prime ownership also gives M <= sum_{a active} omega_{>=L}(n-a), with L=ceil(D^(1/3)); for L>1 the latter is bounded by sum log(n-a)/log L over those owners. This turns quadratic pressure into a finite budget test on any chosen late family.

## Global upgrade: no scale restriction, weighted moments

The doubling window is unnecessary. For any two distinct positive rough rows d<e<n at the same endpoint, each shared prime satisfies e<=p^3, so the product of any three distinct shared primes is at least e and divides e-d<e. Thus the pair codegree cap of two holds across ALL scales simultaneously. The same proof works for an integer exponent k>=1, with cap k-1. The new Lean declaration rough_pair_excludes_three is the cubic case.

For arbitrary nonnegative row weights w_d (in particular 1/d), set W=sum_d w_d, Q=sum_d w_d^2 |P_d|, S2=sum_d w_d^2, t_p=sum_{d:p in P_d} w_d, and I_w=sum_p t_p. Then the exact expansion is

    sum_p t_p^2 = Q + 2 sum_{d<e} w_d w_e |P_d intersect P_e|
                 <= Q + 2(W^2-S2).
    I_w^2 <= M [Q + 2(W^2-S2)].

The first bound is a literal pair count; the second is Cauchy–Schwarz. This is the same-endpoint, cross-scale weighted arithmetic amplification certificate, without uniformity assumptions. More simply Q<=w_max I_w, hence I_w^2<=M[w_max I_w+2W^2]. When W>0 and I_w>=mW, monotonicity gives M>=m^2 W/(m w_max+2W). The global M is still a count of distinct labels, NOT a bound on greedy reciprocal cost.

Independent Python exact-rational replay on all rough anchor-eligible rejected rows, not only bands, at n=2..400 checked 112,442 unordered pairs, the exact weighted second-moment identity/inequality, and weighted Cauchy–Schwarz. No failures. The global moment is written and computationally checked, not yet Lean-formalized.

The goal now is the **weighted owner/label bridge**: derive a uniform restriction on the effective prime-label budget of a late optimal family on bounded-G endpoints or show those endpoints can evade it. The all-scale codegree bound removes the need to glue separate window pair moments; it does not control label budgets by reciprocal owner prices on its own.

## Sharpness and failure modes

At n=1156, d=155 and e=309 lie in [155,310); their marks 1001=7*11*13 and 847=7*11^2 are anchor-coprime, rough in the stated sense, and rejected by the actual greedy history. Both share labels 7,11 with earlier selected offset 1 (n-1=1155). Thus two is sharp, and two labels need not imply two owners. Offset 77 owns label 13. Copying a label cannot increase the distinct-label incidence or provide an independent certificate.

Independent local Python replay of actual greedy histories n=2..400, on dyadic windows and rough anchor-eligible rejected rows, checked 22,183 unordered row pairs and the moment inequality on every nonempty window. No violations. The sharp fixture was checked separately. The replay is included in this branch.

## Exact missing bridge

The #264 Hall cut forces many rows per active owner, not many distinct labels per row. The global weighted upgrade above controls pair overlaps, but its distinct-label budget still needs an owner-price bridge. The new pair budget does not supply a growing m; roughness actually caps row degree on polynomial scales. Nor does cardinality alone control reciprocal mass across scales. A successful next attack must either prove a **weighted**, scale-sensitive multiplicity lower bound on bounded-G endpoints, or construct actual unbounded endpoints evading that bound. Do not identify common owner with common prime, replace actual acquisition by arbitrary covers, or assert the RH-inspired analogy proves a theorem. No external RH claim is imported.

Suggested next test: choose a localized subfamily U and optimize distinct-label coverage under the exact #264 cuts, weighting each row by 1/d and each owner by its actual price. Record genuine pair overlaps and compare with the height budget; test against #257/#259 compatible exchange families before proposing uniformity.
