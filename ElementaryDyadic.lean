/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Mathlib

@[expose] public section
open scoped BigOperators
namespace Erdos460.ElementaryDyadic

/-! Arithmetic-only budget estimates. No information about the
distribution of primes is used for the far budget. -/

theorem harmonic_block (a : ℕ) (ha : 0 < a) :
    (∑ d ∈ Finset.Ico a (2*a), 1/(d:ℝ)) ≤ 1 := by
  calc
    _ ≤ ∑ _d ∈ Finset.Ico a (2*a), 1/(a:ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      apply one_div_le_one_div_of_le
      · exact_mod_cast ha
      · exact_mod_cast (Finset.mem_Ico.mp hd).1
    _ = 1 := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        show 2*a-a=a by omega, show a*2-a=a by omega]
      have haR : (a:ℝ) ≠ 0 := by positivity
      field_simp <;> ring

theorem harmonic_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ d ∈ Finset.Ico a c, 1/(d:ℝ)) =
      (∑ d ∈ Finset.Ico a b, 1/(d:ℝ)) +
      (∑ d ∈ Finset.Ico b c, 1/(d:ℝ)) := by
  classical
  have hu : Finset.Ico a b ∪ Finset.Ico b c = Finset.Ico a c := by
    ext d
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    have h := Finset.mem_Ico.mp hd
    have h' := Finset.mem_Ico.mp hd'
    omega
  rw [← hu, Finset.sum_union hd]

/-- Every multiplicative interval of length 2^k costs at most k. -/
theorem harmonic_dyadic (a k : ℕ) (ha : 0 < a) :
    (∑ d ∈ Finset.Ico a (a*2^k), 1/(d:ℝ)) ≤ (k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < a*2^k := by positivity
    have hmid : a ≤ a*2^k := by
      have hp0 : 0 < (2:ℕ)^k := by positivity
      have hp : 1 ≤ (2:ℕ)^k := by omega
      simpa using Nat.mul_le_mul_left a hp
    have he : a*2^(k+1) = 2*(a*2^k) := by
      rw [pow_succ]
      ring
    rw [he, harmonic_split a (a*2^k) (2*(a*2^k)) hmid (by omega)]
    have hb := harmonic_block (a*2^k) hpos
    push_cast
    linarith

def bandBase (k : ℕ) : ℕ := 2^(2^k)

theorem bandBase_succ (k : ℕ) :
    bandBase (k+1) = bandBase k * bandBase k := by
  unfold bandBase
  rw [pow_succ (2:ℕ) k, pow_mul, pow_two]

theorem bandBase_ge_two (k : ℕ) : 2 ≤ bandBase k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [bandBase_succ]
    have h := Nat.mul_le_mul ih ih
    omega

theorem bandBase_growth (k : ℕ) : k+2 ≤ bandBase k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := Nat.mul_le_mul_left (bandBase k) (bandBase_ge_two k)
    rw [bandBase_succ]
    omega

theorem band_exists (p : ℕ) : ∃ k : ℕ, p < bandBase (k+1) := by
  refine ⟨p,?_⟩
  have h := bandBase_growth (p+1)
  omega

/-- The first double-exponential upper endpoint strictly above p. -/
noncomputable def bandLevel (p : ℕ) : ℕ := Nat.find (band_exists p)

theorem bandLevel_upper (p : ℕ) : p < bandBase (bandLevel p+1) :=
  by
    unfold bandLevel
    exact Nat.find_spec (band_exists p)

theorem bandLevel_lower {p : ℕ} (hp : 2 ≤ p) : bandBase (bandLevel p) ≤ p := by
  by_cases h0 : bandLevel p = 0
  · simpa [h0, bandBase] using hp
  · let k := bandLevel p-1
    have hk : k < bandLevel p := by dsimp [k]; omega
    have he : k+1 = bandLevel p := by dsimp [k]; omega
    have hk' : k < Nat.find (band_exists p) := by simpa only [bandLevel] using hk
    have hnot : ¬ p < bandBase (k+1) := Nat.find_min (band_exists p) hk'
    rw [he] at hnot
    omega

theorem bandLevel_le {p N : ℕ} (hp : p ≤ N) : bandLevel p ≤ N := by
  have h := bandBase_growth (N+1)
  unfold bandLevel
  exact Nat.find_min' (band_exists p) (show p < bandBase (N+1) by omega)

/-- Cutoff p * 4^k, expressed with natural powers of two. -/
noncomputable def cutoff (p : ℕ) : ℕ := p * 2^(2*bandLevel p)

theorem cutoff_pos {p : ℕ} (hp : 0 < p) : 0 < cutoff p := by
  unfold cutoff
  positivity

/-- The near-offset harmonic budget is bounded by twice the band level. -/
theorem near_harmonic_budget {p : ℕ} (hp : 0 < p) :
    (∑ d ∈ Finset.Ico p (cutoff p), 1/(d:ℝ)) ≤ (2:ℝ)*bandLevel p := by
  simpa [cutoff, Nat.cast_mul] using harmonic_dyadic p (2*bandLevel p) hp

/-- The whole kth band, even allowing composite integers, costs ≤ 2^(-k). -/
theorem far_band_budget (k : ℕ) :
    (∑ p ∈ Finset.Ico (bandBase k) (bandBase (k+1)),
      1/((p*2^(2*k):ℕ):ℝ)) ≤ (1/2:ℝ)^k := by
  let I := Finset.Ico (bandBase k) (bandBase (k+1))
  have hpos : 0 < bandBase k := by have h := bandBase_ge_two k; omega
  have he : bandBase (k+1) = bandBase k * 2^(2^k) := bandBase_succ k
  have hh := harmonic_dyadic (bandBase k) (2^k) hpos
  rw [← he] at hh
  have hh' : (∑ p ∈ I, 1/(p:ℝ)) ≤ (2:ℝ)^k := by
    simpa [I] using hh
  change (∑ p ∈ I, 1/((p*2^(2*k):ℕ):ℝ)) ≤ _
  calc
    _ = (∑ p ∈ I, 1/(p:ℝ)) / (2:ℝ)^(2*k) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      push_cast
      rw [div_div]
    _ ≤ (2:ℝ)^k / (2:ℝ)^(2*k) :=
      div_le_div_of_nonneg_right hh' (by positivity)
    _ = (1/2:ℝ)^k := by
      rw [two_mul, pow_add, div_pow, one_pow]
      have h : (2:ℝ)^k ≠ 0 := by positivity
      field_simp <;> ring

theorem geometric_half_prefix (K : ℕ) :
    (∑ k ∈ Finset.range K, (1/2:ℝ)^k) = 2-2*(1/2:ℝ)^K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The far budget is at most 2 over ALL integers ≥2. Consequently no
prime harmonic estimate, PNT, Mertens theorem or Euler product is
needed for the far half of the elementary mean argument. -/
theorem far_integer_budget (N : ℕ) :
    (∑ p ∈ Finset.Icc 2 N, 1/(cutoff p:ℝ)) ≤ 2 := by
  classical
  let P := Finset.Icc 2 N
  let K := Finset.range (N+1)
  have hrow : ∀ p ∈ P, 1/(cutoff p:ℝ) =
      ∑ k ∈ K, if bandLevel p = k then 1/(cutoff p:ℝ) else 0 := by
    intro p hp
    have hmem : bandLevel p ∈ K := Finset.mem_range.mpr
      (by have h := bandLevel_le (Finset.mem_Icc.mp hp).2; omega)
    symm
    calc
      _ = (if bandLevel p = bandLevel p then 1/(cutoff p:ℝ) else 0) := by
        apply Finset.sum_eq_single (bandLevel p)
        · intro k _ hne
          simp [Ne.symm hne]
        · intro hn
          exact (hn hmem).elim
      _ = _ := by simp
  have hband : ∀ k : ℕ,
      (∑ p ∈ P.filter (fun p ↦ bandLevel p = k), 1/(cutoff p:ℝ)) ≤ (1/2:ℝ)^k := by
    intro k
    let S := P.filter (fun p ↦ bandLevel p = k)
    have hs : S ⊆ Finset.Ico (bandBase k) (bandBase (k+1)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hl := bandLevel_lower (Finset.mem_Icc.mp hp'.1).1
      have hu := bandLevel_upper p
      rw [hp'.2] at hl hu
      exact Finset.mem_Ico.mpr ⟨hl,hu⟩
    change (∑ p ∈ S, 1/(cutoff p:ℝ)) ≤ _
    calc
      _ = ∑ p ∈ S, 1/((p*2^(2*k):ℕ):ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [cutoff, (Finset.mem_filter.mp hp).2]
      _ ≤ ∑ p ∈ Finset.Ico (bandBase k) (bandBase (k+1)),
            1/((p*2^(2*k):ℕ):ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
      _ ≤ _ := far_band_budget k
  change (∑ p ∈ P, 1/(cutoff p:ℝ)) ≤ _
  calc
    _ = ∑ p ∈ P, ∑ k ∈ K,
        if bandLevel p = k then 1/(cutoff p:ℝ) else 0 :=
      Finset.sum_congr rfl hrow
    _ = ∑ k ∈ K, ∑ p ∈ P,
        if bandLevel p = k then 1/(cutoff p:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ K, (1/2:ℝ)^k := by
      apply Finset.sum_le_sum
      intro k _
      rw [← Finset.sum_filter]
      exact hband k
    _ ≤ 2 := by
      change (∑ k ∈ Finset.range (N+1), (1/2:ℝ)^k) ≤ 2
      rw [geometric_half_prefix]
      have h : 0 ≤ 2*(1/2:ℝ)^(N+1) := by positivity
      linarith

theorem far_prime_budget (N : ℕ) :
    (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, 1/(cutoff p:ℝ)) ≤ 2 := by
  calc
    _ ≤ ∑ p ∈ Finset.Icc 2 N, 1/(cutoff p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)
    _ ≤ _ := far_integer_budget N

/-- Finite layer cake: the exact sum of integer levels equals the sum
of cardinalities of their nested upper tails. No probability is used. -/
theorem level_sum_eq_tail_counts (S : Finset ℕ) (f : ℕ → ℕ) (K : ℕ)
    (hK : ∀ m ∈ S, f m ≤ K) :
    (∑ m ∈ S, (f m:ℝ)) =
      ∑ j ∈ Finset.range K, ((S.filter fun m ↦ j < f m).card:ℝ) := by
  classical
  have hrow : ∀ m ∈ S, (f m:ℝ) =
      ∑ j ∈ Finset.range K, if j < f m then (1:ℝ) else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    have he : (Finset.range K).filter (fun j ↦ j < f m) =
        Finset.range (f m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hh := hK m hm
      omega
    rw [he]
    simp
  calc
    _ = ∑ m ∈ S, ∑ j ∈ Finset.range K,
        if j < f m then (1:ℝ) else 0 := Finset.sum_congr rfl hrow
    _ = ∑ j ∈ Finset.range K, ∑ m ∈ S,
        if j < f m then (1:ℝ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp

end Erdos460.ElementaryDyadic

#print axioms Erdos460.ElementaryDyadic.harmonic_block
#print axioms Erdos460.ElementaryDyadic.harmonic_split
#print axioms Erdos460.ElementaryDyadic.harmonic_dyadic
#print axioms Erdos460.ElementaryDyadic.bandBase_succ
#print axioms Erdos460.ElementaryDyadic.bandBase_ge_two
#print axioms Erdos460.ElementaryDyadic.bandBase_growth
#print axioms Erdos460.ElementaryDyadic.bandLevel_upper
#print axioms Erdos460.ElementaryDyadic.bandLevel_lower
#print axioms Erdos460.ElementaryDyadic.bandLevel_le
#print axioms Erdos460.ElementaryDyadic.cutoff_pos
#print axioms Erdos460.ElementaryDyadic.near_harmonic_budget
#print axioms Erdos460.ElementaryDyadic.far_band_budget
#print axioms Erdos460.ElementaryDyadic.geometric_half_prefix
#print axioms Erdos460.ElementaryDyadic.far_integer_budget
#print axioms Erdos460.ElementaryDyadic.far_prime_budget
#print axioms Erdos460.ElementaryDyadic.level_sum_eq_tail_counts
