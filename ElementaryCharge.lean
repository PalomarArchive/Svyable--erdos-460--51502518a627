/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Finite

@[expose] public section
open scoped BigOperators
namespace Erdos460.ElementaryCharge
open Erdos460

/-! First-principles finite charging for the elementary proper mean.
All bounds hold for arbitrary admissible families, not just greedy ones.
The cutoff L is a free parameter, not an assumed analytic estimate. -/

/-- A proper term has a least prime factor no larger than its offset. -/
theorem proper_minFac_spec {n m : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hm : m ∈ A \ roughSet n) :
    2 ≤ m ∧ m < n ∧ m.minFac.Prime ∧ m.minFac ∣ m ∧ m.minFac ≤ n-m := by
  classical
  have hmA := (Finset.mem_sdiff.mp hm).1
  have hi := Finset.mem_Ico.mp (hA.1 hmA)
  have hnR := (Finset.mem_sdiff.mp hm).2
  have hm1 : m ≠ 1 := by
    intro he
    exact hnR (Finset.mem_filter.mpr ⟨hA.1 hmA, Or.inl he⟩)
  have hnot : ¬ Rough m (n-m) := fun h ↦
    hnR (Finset.mem_filter.mpr ⟨hA.1 hmA,h⟩)
  have hw : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ n-m := by
    by_contra h
    apply hnot
    right
    intro p hp hpm
    by_contra hle
    exact h ⟨p,hp,hpm,by omega⟩
  obtain ⟨p,hp,hpm,hpd⟩ := hw
  have hmin : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpm
  exact ⟨by omega,hi.2,Nat.minFac_prime hm1,Nat.minFac_dvd m,hmin.trans hpd⟩

/-- Distinct selected proper terms cannot charge the same least prime. -/
theorem minFac_injOn_proper {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : Set.InjOn Nat.minFac (↑(A \ roughSet n) : Set ℕ) := by
  intro x hx y hy he
  change x ∈ A \ roughSet n at hx
  change y ∈ A \ roughSet n at hy
  by_contra hne
  have hx' := proper_minFac_spec hA hx
  have hy' := proper_minFac_spec hA hy
  have hxy : x.minFac ∣ y := by rw [he]; exact hy'.2.2.2.1
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨x.minFac,hx'.2.2.1,hx'.2.2.2.1,hxy⟩)
    (hA.2 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne)

/-- Large-offset terms, indexed by translates. -/
noncomputable def farTerms (n : ℕ) (A : Finset ℕ) (L : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (A \ roughSet n).filter (fun m ↦ L m.minFac ≤ n-m)

/-- The remaining proper terms. -/
noncomputable def nearTerms (n : ℕ) (A : Finset ℕ) (L : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (A \ roughSet n) \ farTerms n A L

theorem mem_farTerms {n m : ℕ} {A : Finset ℕ} {L : ℕ → ℕ} :
    m ∈ farTerms n A L ↔ m ∈ A \ roughSet n ∧ L m.minFac ≤ n-m := by
  classical
  simp [farTerms]

theorem mem_nearTerms {n m : ℕ} {A : Finset ℕ} {L : ℕ → ℕ} :
    m ∈ nearTerms n A L ↔ m ∈ A \ roughSet n ∧ n-m < L m.minFac := by
  classical
  simp only [nearTerms, Finset.mem_sdiff, mem_farTerms]
  constructor
  · rintro ⟨hm,hn⟩
    exact ⟨hm,lt_of_not_ge (fun h ↦ hn ⟨hm,h⟩)⟩
  · rintro ⟨hm,hl⟩
    exact ⟨hm,fun h ↦ (not_le_of_gt hl) h.2⟩

theorem proper_split (n : ℕ) (A : Finset ℕ) (L : ℕ → ℕ) :
    properWeight n A = weight n (nearTerms n A L) + weight n (farTerms n A L) := by
  classical
  unfold properWeight weight nearTerms
  exact (Finset.sum_sdiff (Finset.filter_subset _ _ :
    farTerms n A L ⊆ A \ roughSet n)).symm

/-- Exact far-charge estimate: one reciprocal cutoff per prime. -/
theorem far_weight_le_prime_budget {n N : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) (hn : n ≤ N) (L : ℕ → ℕ)
    (hL : ∀ p : ℕ, p.Prime → 0 < L p) :
    weight n (farTerms n A L) ≤
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 1/(L p : ℝ) := by
  classical
  let F := farTerms n A L
  have hsub : F.image Nat.minFac ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
    have hs := proper_minFac_spec hA (mem_farTerms.mp hm).1
    have hpm := Nat.le_of_dvd (by omega : 0 < m) hs.2.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hs.2.2.1.two_le,by omega⟩,hs.2.2.1⟩
  have hi : Set.InjOn Nat.minFac F := by
    intro x hx y hy he
    exact minFac_injOn_proper hA (mem_farTerms.mp hx).1 (mem_farTerms.mp hy).1 he
  calc
    weight n F ≤ ∑ m ∈ F, 1/(L m.minFac : ℝ) := by
      unfold weight
      apply Finset.sum_le_sum
      intro m hm
      have hs := proper_minFac_spec hA (mem_farTerms.mp hm).1
      apply one_div_le_one_div_of_le
      · exact_mod_cast hL m.minFac hs.2.2.1
      · exact_mod_cast (mem_farTerms.mp hm).2
    _ = ∑ p ∈ F.image Nat.minFac, 1/(L p : ℝ) := by
      rw [Finset.sum_image hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

/-- Near costs can be summed over all possible offsets of a single
translate, with no coprimality or greedy hypotheses on the offset sum. -/
theorem near_row_le_offset_budget (N m : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (L : ℕ → ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ m ∈ nearTerms n (A n) L),
      1/((n-m:ℕ):ℝ)) ≤
      ∑ d ∈ Finset.Ico m.minFac (L m.minFac), 1/(d:ℝ) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun n ↦ m ∈ nearTerms n (A n) L)
  have hspec : ∀ n ∈ S, m < n ∧ m.minFac ≤ n-m ∧ n-m < L m.minFac := by
    intro n hn
    have ht := mem_nearTerms.mp (Finset.mem_filter.mp hn).2
    have hs := proper_minFac_spec (hA n) ht.1
    exact ⟨hs.2.1,hs.2.2.2.2,ht.2⟩
  have hi : Set.InjOn (fun n : ℕ ↦ n-m) S := by
    intro x hx y hy he
    have hx' := (hspec x hx).1
    have hy' := (hspec y hy).1
    change x-m=y-m at he
    omega
  have hsub : S.image (fun n ↦ n-m) ⊆ Finset.Ico m.minFac (L m.minFac) := by
    intro d hd
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Ico.mpr (hspec n hn).2
  calc
    (∑ n ∈ S, 1/((n-m:ℕ):ℝ)) =
        ∑ d ∈ S.image (fun n ↦ n-m), 1/(d:ℝ) := by
      rw [Finset.sum_image hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

/-- The entire near budget is independent of the selected family. -/
theorem near_prefix_le_translate_budget (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (L : ℕ → ℕ) :
    (∑ n ∈ Finset.Icc 1 N, weight n (nearTerms n (A n) L)) ≤
      ∑ m ∈ Finset.Icc 2 N, ∑ d ∈ Finset.Ico m.minFac (L m.minFac), 1/(d:ℝ) := by
  classical
  have hsub : ∀ n ∈ Finset.Icc 1 N, nearTerms n (A n) L ⊆ Finset.Icc 2 N := by
    intro n hn m hm
    have hs := proper_minFac_spec (hA n) (mem_nearTerms.mp hm).1
    exact Finset.mem_Icc.mpr ⟨hs.1,hs.2.1.le.trans (Finset.mem_Icc.mp hn).2⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 2 N,
        if m ∈ nearTerms n (A n) L then 1/((n-m:ℕ):ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      unfold weight
      rw [← Finset.sum_filter]
      congr 1
      ext m
      simp only [Finset.mem_filter]
      exact ⟨fun hm ↦ ⟨hsub n hn hm,hm⟩,fun hm ↦ hm.2⟩
    _ = ∑ m ∈ Finset.Icc 2 N, ∑ n ∈ Finset.Icc 1 N,
        if m ∈ nearTerms n (A n) L then 1/((n-m:ℕ):ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m _
      rw [← Finset.sum_filter]
      exact near_row_le_offset_budget N m A hA L

/-- The finite charging reduction for the elementary mean. No greedy
assumption, asymptotic estimate, or imported analytic theorem is used.
It remains to choose L and bound the two explicit number-theoretic budgets. -/
theorem proper_prefix_le_charging_budgets (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (L : ℕ → ℕ)
    (hL : ∀ p : ℕ, p.Prime → 0 < L p) :
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤
      (N:ℝ)*(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 1/(L p:ℝ)) +
      ∑ m ∈ Finset.Icc 2 N, ∑ d ∈ Finset.Ico m.minFac (L m.minFac), 1/(d:ℝ) := by
  classical
  let B : ℝ := ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 1/(L p:ℝ)
  have hfar : (∑ n ∈ Finset.Icc 1 N, weight n (farTerms n (A n) L)) ≤
      (N:ℝ)*B := by
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, B :=
        Finset.sum_le_sum (fun n hn ↦
          far_weight_le_prime_budget (hA n) (Finset.mem_Icc.mp hn).2 L hL)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hnear := near_prefix_le_translate_budget N A hA L
  calc
    _ = ∑ n ∈ Finset.Icc 1 N,
        (weight n (nearTerms n (A n) L) + weight n (farTerms n (A n) L)) :=
      Finset.sum_congr rfl (fun n _ ↦ proper_split n (A n) L)
    _ = (∑ n ∈ Finset.Icc 1 N, weight n (nearTerms n (A n) L)) +
        (∑ n ∈ Finset.Icc 1 N, weight n (farTerms n (A n) L)) := Finset.sum_add_distrib
    _ ≤ _ := by
      change _ ≤ (N:ℝ)*B + _
      linarith only [hfar,hnear]

end Erdos460.ElementaryCharge
