module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

open scoped BigOperators
open Finset

namespace Erdos460.JointAdversary

/-!
# Erdős 460 — joint lower + deep-rough adversary core

Status: exact finite obstruction lemmas + computational falsifier search
(`research/JointAdversary.md`, `research/check_joint_adversary.py`).
This file does NOT prove Erdős 460, does NOT prove joint divergence,
and does NOT exhibit a bounded joint sequence.

Same-sequence quantity (scaled finite analogue of PR #95's split, with
the lower cutoff `A` and deep threshold factor `F` as parameters):

  `J(n; A, F) = (selected greedy weight on offsets 2 ≤ a < A)
              + (deep-rough weight on offsets A ≤ a ≤ D)`,

where deep-rough at offset `a` means `P⁻(n-a) > F * a` (or `n-a = 1`).
The greedy/selected part is handled computationally; this Lean core
certifies the arithmetic tradeoffs any adversary sequence must pay:

* `deep_rough`: deep-rough offsets are rough (hence forced/selected
  in either greedy convention, by the usual rough-forced argument).
* `deep_prime_of_le_sq`: a deep survivor with `n-a ≤ (F*a)^2` is prime
  (cofactor budget: a composite deep survivor exceeds `(F*a)^2`).
* `anchor_prod_le`: distinct anchor primes dividing `n` have product
  at most `n` (CRT height cost of owner activation).
* `deep_escape_of_anchor`: if every prime `p ≤ F*q`, `p ≠ q`, divides
  `n` and `q ∤ n`, then prime offset `q` is deep-rough.  Killing the
  deep escape at `q` therefore requires an inactive prime `≤ F*q`
  (or `q ∣ n`): `deep_or_inactive_or_dvd`.
* `anchor_height_of_no_escape`: full activation below `F*q` costs the
  full primorial-like product `∏ p ≤ F*q, p ≠ q ≤ n`.
* `large_killer_unique`: a killer prime `p > 2*Q` can kill at most one
  offset in `(Q, 2*Q]` (owner budget for large killers).
* `joint_eq_union`, `le_joint_left`, `le_joint_right`: the joint sum
  over disjoint lower/deep offset sets dominates each part.
-/

/-- Roughness in offset form, verbatim shape of `Erdos460.Rough`:
`m = 1` or every prime divisor of `m` exceeds the cutoff. -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Deep-rough at offset `a` with threshold factor `F`:
`n - a = 1` or `P⁻(n-a) > F * a`.  Matches `deepTest` in PR #95
(`F * (n-m) < m.minFac` with `a = n - m`). -/
def Deep (n F a : ℕ) : Prop :=
  n - a = 1 ∨ F * a < (n - a).minFac

/-- Reciprocal weight of a finset of offsets. -/
noncomputable def offsetWeight (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, 1 / (a : ℝ)

/-- Joint weight: lower selected offsets plus deep-rough offsets,
as two explicit finsets (disjointness is a hypothesis where needed). -/
noncomputable def jointWeight (low deep : Finset ℕ) : ℝ :=
  offsetWeight low + offsetWeight deep

theorem deep_rough {n F a : ℕ} (hF : 1 ≤ F) (h : Deep n F a) :
    Rough (n - a) a := by
  rcases h with h1 | h1
  · exact Or.inl h1
  · refine Or.inr fun p hp hd ↦ ?_
    have hle : a ≤ F * a := by
      calc a = 1 * a := (one_mul a).symm
        _ ≤ F * a := Nat.mul_le_mul_right a hF
    exact lt_of_le_of_lt hle
      (lt_of_lt_of_le h1 (Nat.minFac_le_of_dvd hp.two_le hd))

/-- Cofactor budget: a composite deep survivor is large. -/
theorem sq_lt_of_deep_composite {n F a : ℕ} (h : Deep n F a)
    (h0 : n - a ≠ 0) (h1 : n - a ≠ 1) (hcomp : ¬ (n - a).Prime) :
    (F * a) ^ 2 < n - a := by
  rcases h with h' | hdeep
  · exact absurd h' h1
  · set m := n - a with hm
    have hm1 : m ≠ 1 := h1
    have hm0 : m ≠ 0 := h0
    have hpp : m.minFac.Prime := Nat.minFac_prime hm1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have hk1 : k ≠ 1 := by
      rintro rfl
      apply hcomp
      rw [hk, mul_one]
      exact hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · simp [h0] at hk
        omega
      · omega
    have hq : k.minFac.Prime := Nat.minFac_prime (by omega : k ≠ 1)
    have hqk : k.minFac ∣ k := Nat.minFac_dvd k
    have hkm : k.minFac ∣ m := by
      have h := dvd_mul_of_dvd_left hqk m.minFac
      rwa [mul_comm, ← hk] at h
    have hpq : m.minFac ≤ k.minFac :=
      Nat.minFac_le_of_dvd hq.two_le hkm
    have hkq : k.minFac ≤ k := Nat.le_of_dvd (by omega) hqk
    have hsq : m.minFac ^ 2 ≤ m := by
      calc m.minFac ^ 2 = m.minFac * m.minFac := by ring
        _ ≤ m.minFac * k :=
            Nat.mul_le_mul_left _ (le_trans hpq hkq)
        _ = m := hk.symm
    have hlt : (F * a) ^ 2 < m.minFac ^ 2 :=
      Nat.pow_lt_pow_left hdeep (by norm_num)
    exact lt_of_lt_of_le hlt hsq

/-- Deep survivors at offsets with `(F*a)^2 ≥ n-a` are prime
(or the unit).  In particular, for `a > √n / F` deep-rough
is exactly primality of `n - a`. -/
theorem deep_prime_of_le_sq {n F a : ℕ} (h : Deep n F a)
    (h0 : n - a ≠ 0) (h1 : n - a ≠ 1) (hle : n - a ≤ (F * a) ^ 2) :
    (n - a).Prime := by
  by_contra hcomp
  exact absurd (sq_lt_of_deep_composite h h0 h1 hcomp) (not_lt.mpr hle)

/-- CRT height cost: distinct anchor primes dividing `n`
have product at most `n`. -/
theorem anchor_prod_le {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) :
    ∏ p ∈ S, p ≤ n := by
  have hdvd : ∏ p ∈ S, p ∣ n :=
    Finset.prod_primes_dvd n (fun p hp ↦ (hS p hp).1.prime)
      (fun p hp ↦ (hS p hp).2)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd

/-- Deep escape under full anchor activation: if every prime
`p ≤ F*q` other than `q` itself divides `n`, and `q ∤ n`,
then offset `q` is deep-rough.  This is the deep analogue of
the next-prime escape (PR #101), with threshold `F*q` in place
of `q`. -/
theorem deep_escape_of_anchor {n F q : ℕ} (hq : q.Prime)
    (hqn : ¬ q ∣ n) (hqle : q ≤ n) (hne : n - q ≠ 1)
    (hact : ∀ p : ℕ, p.Prime → p ≤ F * q → p ≠ q → p ∣ n) :
    Deep n F q := by
  refine Or.inr ?_
  by_contra hle
  push Not at hle
  set m := n - q with hm
  have hm1 : m ≠ 1 := hne
  have hpp : m.minFac.Prime := Nat.minFac_prime hm1
  have hdvd : m.minFac ∣ n - q := Nat.minFac_dvd m
  by_cases hpq : m.minFac = q
  · apply hqn
    have h : q ∣ n - q := hpq ▸ hdvd
    have h2 : q ∣ n := by
      have := Nat.dvd_add h (dvd_refl q)
      rwa [Nat.sub_add_cancel hqle] at this
    exact h2
  · have hpn : m.minFac ∣ n := hact _ hpp hle hpq
    have hq_dvd : m.minFac ∣ q := by
      have h := Nat.dvd_sub hpn hdvd
      rwa [Nat.sub_sub_self hqle] at h
    rcases (Nat.dvd_prime hq).mp hq_dvd with h1 | h1
    · exact hpp.ne_one h1
    · exact hpq h1

/-- Tradeoff form: at a prime offset `q ≤ n` with `n - q ≠ 1`,
either `q` is deep-rough (pays `1/q` into the joint sum),
or `q ∣ n` (anchor activation at `q` itself), or some prime
`p ≤ F*q`, `p ≠ q`, is inactive (`p ∤ n`).  There is no fourth
way to kill the deep escape. -/
theorem deep_or_inactive_or_dvd {n F q : ℕ} (hq : q.Prime)
    (hqle : q ≤ n) (hne : n - q ≠ 1) :
    Deep n F q ∨ q ∣ n ∨
      ∃ p : ℕ, p.Prime ∧ p ≤ F * q ∧ p ≠ q ∧ ¬ p ∣ n := by
  by_cases hqn : q ∣ n
  · exact Or.inr (Or.inl hqn)
  · by_cases hact : ∀ p : ℕ, p.Prime → p ≤ F * q → p ≠ q → p ∣ n
    · exact Or.inl (deep_escape_of_anchor hq hqn hqle hne hact)
    · push Not at hact
      obtain ⟨p, hp, hple, hpq, hpn⟩ := hact
      exact Or.inr (Or.inr ⟨p, hp, hple, hpq, hpn⟩)

/-- Height cost of full activation: if every prime `p ≤ F*q`,
`p ≠ q`, divides `n ≠ 0`, then their product is at most `n`.
For `F*q` beyond `log n` scale this is impossible, so some
prime below the deep threshold is always inactive at large
offsets — the adversary cannot buy the deep escape's death
with anchor activation alone. -/
theorem anchor_height_of_no_escape {n F q : ℕ} (hn : n ≠ 0)
    (hact : ∀ p : ℕ, p.Prime → p ≤ F * q → p ≠ q → p ∣ n) :
    ∏ p ∈ (Finset.Icc 2 (F * q)).filter (fun p ↦ p.Prime ∧ p ≠ q), p
      ≤ n := by
  apply anchor_prod_le hn
  intro p hp
  simp only [mem_filter, mem_Icc] at hp
  exact ⟨hp.2.1, hact p hp.2.1 hp.1.2 hp.2.2⟩

/-- Owner budget for large killers: a prime `p > 2*Q` dividing
both `n - q₁` and `n - q₂` with `Q < q₁, q₂ ≤ 2*Q` forces
`q₁ = q₂`.  Distinct large-killed offsets in a dyadic block
need distinct large killer primes. -/
theorem large_killer_unique {n Q q₁ q₂ p : ℕ}
    (hp : 2 * Q < p) (h1 : Q < q₁) (h1' : q₁ ≤ 2 * Q)
    (h2 : Q < q₂) (h2' : q₂ ≤ 2 * Q)
    (hq1 : q₁ ≤ n) (hq2 : q₂ ≤ n)
    (hd1 : p ∣ n - q₁) (hd2 : p ∣ n - q₂) :
    q₁ = q₂ := by
  wlog hle : q₁ ≤ q₂ generalizing q₁ q₂ with H
  · exact (H h2 h2' h1 h1' hq2 hq1 hd2 hd1 (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : q₁ < q₂ := lt_of_le_of_ne hle hne
  have hdvd : p ∣ q₂ - q₁ := by
    have h := Nat.dvd_sub hd1 hd2
    have hsub : n - q₁ - (n - q₂) = q₂ - q₁ := by omega
    rwa [hsub] at h
  have hpos : 0 < q₂ - q₁ := by omega
  have hle2 : p ≤ q₂ - q₁ := Nat.le_of_dvd hpos hdvd
  omega

theorem offsetWeight_nonneg (S : Finset ℕ) : 0 ≤ offsetWeight S := by
  unfold offsetWeight
  exact sum_nonneg fun a _ ↦ by positivity

theorem joint_eq_union {low deep : Finset ℕ}
    (hdisj : Disjoint low deep) :
    jointWeight low deep = offsetWeight (low ∪ deep) := by
  unfold jointWeight offsetWeight
  rw [sum_union hdisj]

theorem le_joint_left (low deep : Finset ℕ) :
    offsetWeight low ≤ jointWeight low deep := by
  unfold jointWeight
  exact le_add_of_nonneg_right (offsetWeight_nonneg deep)

theorem le_joint_right (low deep : Finset ℕ) :
    offsetWeight deep ≤ jointWeight low deep := by
  unfold jointWeight
  exact le_add_of_nonneg_left (offsetWeight_nonneg low)

/-- Finite control (positive): offset 17 is deep-rough for
`n = 30030`, `F = 10` (`n - 17 = 30013`, prime, `> 170`). -/
example : Deep 30030 10 17 := by
  unfold Deep
  norm_num [Nat.minFac]

/-- Finite control (falsifier): offset 17 is NOT deep-rough for
`n = 510510`, `F = 13`: `17 ∣ n`, so `17 ∣ n - 17` and
`P⁻(n-17) = 17 ≤ 13 * 17` — the `q ∣ n` alternative of
`deep_or_inactive_or_dvd`.  (The inactive-prime alternative is
instantiated at `q = 19`: `41 ∣ 510510 - 19`, `41 ≤ 13 * 19`,
`41 ∤ 510510`; see the checker.) -/
example : ¬ Deep 510510 13 17 := by
  unfold Deep
  norm_num [Nat.minFac]

/-- Finite control (boundary): `F * a = P⁻(n-a)` is not deep
(strict inequality).  `n = 30030`, `a = 29`, `n - a = 30001`;
use the small exact instance `n = 100`, `a = 9`, `F = 1`:
`n - a = 91 = 7 * 13`, `P⁻ = 7 < 9`, not deep; and
`n = 104`, `a = 9`, `n - a = 95 = 5 * 19`, `P⁻ = 5`.
The sharp boundary instance: `n = 128`, `a = 7`, `F = 1`,
`n - a = 121 = 11^2`, `P⁻ = 11 > 7` is deep, while
`F = 2` gives `F * a = 14 > 11`, not deep. -/
example : Deep 128 1 7 ∧ ¬ Deep 128 2 7 := by
  constructor <;> unfold Deep <;> norm_num [Nat.minFac]

end Erdos460.JointAdversary

#print axioms Erdos460.JointAdversary.deep_rough
#print axioms Erdos460.JointAdversary.sq_lt_of_deep_composite
#print axioms Erdos460.JointAdversary.deep_prime_of_le_sq
#print axioms Erdos460.JointAdversary.anchor_prod_le
#print axioms Erdos460.JointAdversary.deep_escape_of_anchor
#print axioms Erdos460.JointAdversary.deep_or_inactive_or_dvd
#print axioms Erdos460.JointAdversary.anchor_height_of_no_escape
#print axioms Erdos460.JointAdversary.large_killer_unique
#print axioms Erdos460.JointAdversary.offsetWeight_nonneg
#print axioms Erdos460.JointAdversary.joint_eq_union
#print axioms Erdos460.JointAdversary.le_joint_left
#print axioms Erdos460.JointAdversary.le_joint_right
