/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Finite
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section
open scoped BigOperators

namespace Erdos460

/-- Use Q for the convention without offset zero, and Q+2 for the
convention that requires coprimality with the initial translate n. -/
def shift (b : Bool) : ℕ := if b then 2 else 0

private theorem shift_le (b : Bool) : shift b ≤ 2 := by
  cases b <;> decide

/-- If Q is a common multiple of all positive integers through y+2,
every odd prime p≤y forces the translate Q-p into the proper part of
the greedy set for n=Q+shift b, in both conventions. -/
theorem proper_forced_of_multiple (b : Bool) {Q y p : ℕ} {A : Finset ℕ}
    (hQ : y + 2 < Q) (hdiv : ∀ q : ℕ, 0 < q → q ≤ y + 2 → q ∣ Q)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpy : p ≤ y)
    (hG : Greedy b (Q + shift b) A) :
    Q - p ∈ A \ roughSet (Q + shift b) := by
  classical
  have hs := shift_le b
  have hpQ : p ∣ Q := hdiv p hp.pos (by omega)
  have hpM : p ∣ Q - p := Nat.dvd_sub hpQ (dvd_refl p)
  have only_p : ∀ q : ℕ, q.Prime → q ∣ Q-p → q ≤ y+2 → q = p := by
    intro q hq hqm hql
    have hqp := Nat.dvd_sub (hdiv q hq.pos hql) hqm
    rw [show Q-(Q-p)=p by omega] at hqp
    exact ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
  have hmem : Q-p ∈ Finset.Ico 1 (Q+shift b) := by
    apply Finset.mem_Ico.mpr
    omega
  apply Finset.mem_sdiff.mpr
  constructor
  · apply hG.2.2 (Q-p) hmem
    · intro hb
      have htwo : shift b = 2 := by simp [shift, hb]
      by_contra hc
      obtain ⟨q, hq, hqm, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hgap : q ∣ (Q+shift b)-(Q-p) := Nat.dvd_sub hqn hqm
      have hql := Nat.le_of_dvd (show 0 < (Q+shift b)-(Q-p) by omega) hgap
      have hqe := only_p q hq hqm (by omega)
      subst q
      have h2 := Nat.dvd_sub hqn hpQ
      rw [show Q+shift b-Q=2 by omega] at h2
      have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) h2
      omega
    · intro t ht hmt
      have htn := (Finset.mem_Ico.mp (hG.1.1 ht)).2
      by_contra hc
      obtain ⟨q,hq,hqm,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hgap : q ∣ t-(Q-p) := Nat.dvd_sub hqt hqm
      have hql := Nat.le_of_dvd (Nat.sub_pos_of_lt hmt) hgap
      have hqe := only_p q hq hqm (by omega)
      subst q
      by_cases hb : b = true
      · have htwo : shift b = 2 := by simp [shift, hb]
        have hgapEq : t-(Q-p) = p := by
          by_contra hn
          have hpos : 0 < t-(Q-p)-p := by omega
          have hdd : p ∣ t-(Q-p)-p := Nat.dvd_sub hgap (dvd_refl p)
          have := Nat.le_of_dvd hpos hdd
          omega
        have htQ : t = Q := by omega
        have h2Q : 2 ∣ Q := hdiv 2 (by omega) (by omega)
        have h2n : 2 ∣ Q+shift b := by rw [htwo]; exact Nat.dvd_add h2Q (dvd_refl 2)
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨2, Nat.prime_two, by simpa [htQ] using h2Q, h2n⟩) (hG.2.1 t ht hb)
      · have hzero : shift b = 0 := by simp [shift, hb]
        omega
  · intro hm
    have hr : Rough (Q-p) (Q+shift b-(Q-p)) := (Finset.mem_filter.mp hm).2
    rcases hr with h | h
    · omega
    · have := h p hp hpM
      omega

/-- Explicit finite lower bound by shifted reciprocal odd primes. -/
theorem proper_prime_lower (b : Bool) {Q y : ℕ} {A : Finset ℕ}
    (hQ : y + 2 < Q) (hdiv : ∀ q : ℕ, 0 < q → q ≤ y + 2 → q ∣ Q)
    (hG : Greedy b (Q+shift b) A) :
    (∑ p ∈ (Finset.Icc 3 y).filter Nat.Prime, 1 / ((p+shift b : ℕ) : ℝ)) ≤
      properWeight (Q+shift b) A := by
  classical
  let P := (Finset.Icc 3 y).filter Nat.Prime
  let B := P.image (fun p ↦ Q-p)
  have hsub : B ⊆ A \ roughSet (Q+shift b) := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    have h := Finset.mem_filter.mp hp
    exact proper_forced_of_multiple b hQ hdiv h.2
      (Finset.mem_Icc.mp h.1).1 (Finset.mem_Icc.mp h.1).2 hG
  have hinj : Set.InjOn (fun p : ℕ ↦ Q-p) P := by
    intro p hp q hq heq
    have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hq' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    change Q - p = Q - q at heq
    omega
  calc
    (∑ p ∈ P, 1 / ((p+shift b : ℕ) : ℝ)) = weight (Q+shift b) B := by
      unfold weight B
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      have hpy := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      rw [show Q+shift b-(Q-p)=p+shift b by omega]
    _ ≤ properWeight (Q+shift b) A := by
      unfold weight properWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

/-- Odd-prime harmonic partial sums are unbounded, by Mathlib's formal
proof of Erdős's elementary divergence theorem for prime reciprocals. -/
theorem oddPrimeSum_unbounded (C : ℝ) :
    ∃ y : ℕ, C < ∑ p ∈ (Finset.Icc 3 y).filter Nat.Prime, 1 / (p : ℝ) := by
  classical
  by_contra hn
  push Not at hn
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := C+1)
  · intro n
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    split <;> positivity
  · intro n
    have hs : (Finset.range n).filter Nat.Prime ⊆
        insert 2 ((Finset.Icc 3 n).filter Nat.Prime) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      by_cases he : p = 2
      · simp [he]
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        have h2 := hp'.2.two_le
        have hlt := Finset.mem_range.mp hp'.1
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp'.2⟩
    calc
      (∑ i ∈ Finset.range n, Set.indicator {p | Nat.Prime p}
        (fun k : ℕ ↦ (1:ℝ)/k) i) =
          ∑ p ∈ (Finset.range n).filter Nat.Prime, 1/(p:ℝ) := by
        simp [Finset.sum_filter, Set.indicator_apply]
      _ ≤ ∑ p ∈ insert 2 ((Finset.Icc 3 n).filter Nat.Prime), 1/(p:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
      _ = 1/2 + ∑ p ∈ (Finset.Icc 3 n).filter Nat.Prime, 1/(p:ℝ) := by
        rw [Finset.sum_insert]
        · norm_num
        · simp
      _ ≤ C+1 := by linarith [hn n]

/-- Arbitrarily large inputs force arbitrarily large proper sums, in
either initial convention, uniformly over all greedy realizations. -/
theorem greedy_proper_unbounded_above (b : Bool) (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, ∀ A : Finset ℕ, Greedy b n A → C < properWeight n A := by
  classical
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (2*C)
  let z := max y K
  let Q := (z+3).factorial
  have hQ : z+2 < Q := by
    have h := Nat.self_le_factorial (z+3)
    dsimp [Q]
    omega
  have hdiv : ∀ q : ℕ, 0 < q → q ≤ z+2 → q ∣ Q := by
    intro q hq hql
    exact Nat.dvd_factorial hq (by omega)
  have hzK : K ≤ z := le_max_right _ _
  refine ⟨Q+shift b, by omega, ?_⟩
  intro A hA
  have hs : (Finset.Icc 3 y).filter Nat.Prime ⊆
      (Finset.Icc 3 z).filter Nat.Prime := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp'' := Finset.mem_Icc.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp''.1, hp''.2.trans (le_max_left _ _)⟩,hp'.2⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ ↦ 1/(p:ℝ)) hs (fun _ _ _ ↦ by positivity)
  have hhalf :
      (∑ p ∈ (Finset.Icc 3 z).filter Nat.Prime, 1/(p:ℝ))/2 ≤
      ∑ p ∈ (Finset.Icc 3 z).filter Nat.Prime, 1/((p+shift b:ℕ):ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hp3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hs2 := shift_le b
    have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
    have hsR : (shift b : ℝ) ≤ 2 := by exact_mod_cast hs2
    rw [div_div, Nat.cast_add]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlower := proper_prime_lower b hQ hdiv hA
  linarith


/-- Every prescribed proper-weight threshold is exceeded on an entire
eventual arithmetic progression, not just on isolated factorial inputs. -/
theorem greedy_proper_large_on_progression (b : Bool) (C : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ Q : ℕ, M ∣ Q → M ≤ Q →
      ∀ A : Finset ℕ, Greedy b (Q+shift b) A →
        C < properWeight (Q+shift b) A := by
  classical
  obtain ⟨y,hy⟩ := oddPrimeSum_unbounded (2*C)
  let M := (y+3).factorial
  have hM : y+2 < M := by
    have h := Nat.self_le_factorial (y+3)
    dsimp [M]
    omega
  refine ⟨M, by omega, ?_⟩
  intro Q hMQ hle A hA
  have hQ : y+2 < Q := by omega
  have hdiv : ∀ q : ℕ, 0 < q → q ≤ y+2 → q ∣ Q := by
    intro q hq hql
    exact (Nat.dvd_factorial hq (by omega : q ≤ y+3)).trans hMQ
  have hhalf :
      (∑ p ∈ (Finset.Icc 3 y).filter Nat.Prime, 1/(p:ℝ))/2 ≤
      ∑ p ∈ (Finset.Icc 3 y).filter Nat.Prime, 1/((p+shift b:ℕ):ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have hp3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
    have hsR : (shift b : ℝ) ≤ 2 := by exact_mod_cast shift_le b
    rw [div_div, Nat.cast_add]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlower := proper_prime_lower b hQ hdiv hA
  linarith


end Erdos460
