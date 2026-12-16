/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import ElementaryDyadic
public import ElementaryCoprime

@[expose] public section
open scoped BigOperators
namespace Erdos460.ElementaryTail
open ElementaryDyadic ElementaryCoprime

/-! Near-budget closure: finite factorial periods and layer cake.
No imported analytic estimate, limiting distribution, or greedy
hypothesis is used. The constants are deliberately nonoptimized. -/

private theorem two_pow_mono {a b : ℕ} (h : a ≤ b) :
    (2:ℕ)^a ≤ 2^b := by
  exact pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) h

private theorem two_pow_strict {a b : ℕ} (h : a < b) :
    (2:ℕ)^a < 2^b := by
  have hm := two_pow_mono (show a+1 ≤ b by omega)
  rw [pow_succ] at hm
  have hp : 0 < (2:ℕ)^a := by positivity
  omega

private theorem le_two_pow_aux (k : ℕ) : k ≤ (2:ℕ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    omega

theorem bandLevel_mono {p N : ℕ} (hp : p ≤ N) :
    bandLevel p ≤ bandLevel N := by
  unfold bandLevel
  apply Nat.find_min'
  exact hp.trans_lt (bandLevel_upper N)

/-- Every dyadic block contributes at least one half. -/
theorem harmonic_block_lower (a : ℕ) (ha : 0 < a) :
    (1/2:ℝ) ≤ ∑ d ∈ Finset.Ico a (2*a), 1/(d:ℝ) := by
  calc
    _ = ∑ _d ∈ Finset.Ico a (2*a), 1/((2*a:ℕ):ℝ) := by
      simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,
        show 2*a-a=a by omega,show a*2-a=a by omega,Nat.cast_mul,Nat.cast_ofNat]
      have h : (a:ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < d by have := (Finset.mem_Ico.mp hd).1; omega)
      · exact_mod_cast (Finset.mem_Ico.mp hd).2.le

theorem harmonic_dyadic_lower (ell : ℕ) :
    (ell:ℝ)/2 ≤ ∑ d ∈ Finset.Ico 1 ((2:ℕ)^ell), 1/(d:ℝ) := by
  induction ell with
  | zero => norm_num
  | succ ell ih =>
    have hp : 0 < (2:ℕ)^ell := by positivity
    have he : (2:ℕ)^(ell+1) = 2*2^ell := by rw [pow_succ,mul_comm]
    rw [he,harmonic_split 1 (2^ell) (2*2^ell) (by omega) (by omega)]
    have hb := harmonic_block_lower (2^ell) hp
    push_cast
    linarith

/-- The factorial period fits inside N when the exponent is at most
half the top double-exponential band level. -/
theorem factorial_period_fits {ell K N : ℕ}
    (hK : bandBase K ≤ N) (hell : 2*ell ≤ K) :
    (2^ell).factorial ≤ N := by
  let y := (2:ℕ)^ell
  have hf : y.factorial ≤ y^y := by
    first
    | exact Nat.factorial_le_pow y
    | exact?
  have he : y^y = 2^(ell*2^ell) := by dsimp [y]; rw [pow_mul]
  have hm : ell*2^ell ≤ (2:ℕ)^K := by
    calc
      _ ≤ 2^ell * 2^ell := Nat.mul_le_mul_right _ (le_two_pow_aux ell)
      _ = 2^(2*ell) := by rw [two_mul,pow_add]
      _ ≤ _ := two_pow_mono hell
  have hs : (2:ℕ)^(ell*2^ell) ≤ bandBase K := two_pow_mono hm
  exact hf.trans ((by rw [he]; exact hs : y^y ≤ bandBase K).trans hK)

private theorem prime_le_of_dvd_factorial {p y : ℕ} (hp : p.Prime)
    (h : p ∣ y.factorial) : p ≤ y := by
  induction y with
  | zero =>
    exact (hp.not_dvd_one (by simpa using h)).elim
  | succ y ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact Nat.le_of_dvd (by omega) h
    · exact (ih h).trans (by omega)

/-- Least-prime tails lie in the coprime residues of a factorial. -/
theorem coprime_factorial_of_minFac_gt {m y : ℕ} (h : y < m.minFac) :
    Nat.Coprime m y.factorial := by
  by_contra hc
  obtain ⟨p,hp,hpm,hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpy := prime_le_of_dvd_factorial hp hpf
  have hmin := Nat.minFac_le_of_dvd hp.two_le hpm
  omega

noncomputable def levelTail (N j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 N).filter (fun m ↦ j < bandLevel m.minFac)

/-- The central finite near-tail inequality. The chosen cutoff is
y=2^ell, ell=min(2^j,K/2), so the factorial period is ≤N and all
translates in the jth level tail avoid every prime through y. -/
theorem levelTail_card_le {N K j : ℕ}
    (hK : bandBase K ≤ N) (hK2 : 2 ≤ K) :
    ((levelTail N j).card:ℝ) ≤
      4*(N:ℝ)/(min (2^j) (K/2):ℕ) := by
  classical
  let ell := min ((2:ℕ)^j) (K/2)
  let y := (2:ℕ)^ell
  have hell : 0 < ell := by
    dsimp [ell]
    have hp : 0 < (2:ℕ)^j := by positivity
    exact lt_min hp (by omega)
  have hell2 : 2*ell ≤ K := by
    have h := min_le_right ((2:ℕ)^j) (K/2)
    change ell ≤ K/2 at h
    omega
  have hQ : y.factorial ≤ N := factorial_period_fits hK hell2
  have hs : levelTail N j ⊆
      (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m y.factorial) := by
    intro m hm
    have hm' : m ∈ Finset.Icc 2 N ∧ j < bandLevel m.minFac :=
      Finset.mem_filter.mp hm
    have hmi := Finset.mem_Icc.mp hm'.1
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hlow := bandLevel_lower hp.two_le
    have he : ell < (2:ℕ)^(bandLevel m.minFac) := by
      have hl : ell ≤ (2:ℕ)^j := min_le_left _ _
      exact hl.trans_lt (two_pow_strict hm'.2)
    have hyp : y < m.minFac := (two_pow_strict he).trans_le hlow
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hmi.2⟩,
      coprime_factorial_of_minFac_gt hyp⟩
  have hc : ((levelTail N j).card:ℝ) ≤
      (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m y.factorial)).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hs
  have hH : (ell:ℝ)/2 ≤ ∑ a ∈ Finset.Icc 1 y, 1/(a:ℝ) := by
    calc
      _ ≤ ∑ a ∈ Finset.Ico 1 y, 1/(a:ℝ) := harmonic_dyadic_lower ell
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (by intro a ha; have h := Finset.mem_Ico.mp ha
            exact Finset.mem_Icc.mpr ⟨h.1,h.2.le⟩)
        (fun _ _ _ ↦ by positivity)
  have hpack := factorial_coprime_prefix_mul_harmonic_le y N hQ
  have hprod : ((levelTail N j).card:ℝ)*((ell:ℝ)/2) ≤ 2*(N:ℝ) := by
    calc
      _ ≤ (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m y.factorial)).card:ℝ) *
          ((ell:ℝ)/2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m y.factorial)).card:ℝ) *
          (∑ a ∈ Finset.Icc 1 y, 1/(a:ℝ)) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ _ := hpack
  have hellR : (0:ℝ) < ell := by exact_mod_cast hell
  change ((levelTail N j).card:ℝ) ≤ 4*(N:ℝ)/(ell:ℝ)
  apply (le_div_iff₀ hellR).mpr
  linarith

private theorem reciprocal_min_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1/((min a b:ℕ):ℝ) ≤ 1/(a:ℝ)+1/(b:ℝ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]
    have h' : 0 ≤ 1/(b:ℝ) := by positivity
    linarith
  · rw [min_eq_right (by omega)]
    have h' : 0 ≤ 1/(a:ℝ) := by positivity
    linarith

/-- Uniform average level bound with the original constant 20. -/
theorem minFac_level_sum_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, (bandLevel m.minFac:ℝ)) ≤ 20*(N:ℝ) := by
  classical
  let K := bandLevel N
  have hlevel : ∀ m ∈ Finset.Icc 2 N, bandLevel m.minFac ≤ K := by
    intro m hm
    have hi := Finset.mem_Icc.mp hm
    have hp := Nat.le_of_dvd (by omega : 0 < m) (Nat.minFac_dvd m)
    exact bandLevel_mono (hp.trans hi.2)
  by_cases hsmall : K ≤ 1
  · calc
      _ ≤ ∑ _m ∈ Finset.Icc 2 N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact_mod_cast (hlevel m hm).trans hsmall
      _ ≤ _ := by
        have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := by
          intro m hm
          have h := Finset.mem_Icc.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega,h.2⟩
        have hcard := Finset.card_le_card hsub
        have hcard' : (Finset.Icc 2 N).card ≤ N := by simpa using hcard
        have hR : ((Finset.Icc 2 N).card:ℝ) ≤ N := by exact_mod_cast hcard'
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        have hN : (0:ℝ) ≤ N := by positivity
        linarith
  · have hK2 : 2 ≤ K := by omega
    have hN2 : 2 ≤ N := by
      by_contra hn
      have h := bandLevel_mono (show N ≤ 1 by omega)
      have h1 : bandLevel 1 = 0 := by
        unfold bandLevel
        apply Nat.eq_zero_of_le_zero
        apply Nat.find_min'
        change 1 < bandBase (0+1)
        decide
      rw [h1] at h
      change K ≤ 0 at h
      omega
    have hK : bandBase K ≤ N := bandLevel_lower hN2
    let B := K/2
    have hB : 0 < B := by dsimp [B]; omega
    have hKB : K ≤ 3*B := by dsimp [B]; omega
    have hBR : (0:ℝ) < B := by exact_mod_cast hB
    have hKR : (K:ℝ)/(B:ℝ) ≤ 3 := by
      apply (div_le_iff₀ hBR).mpr
      exact_mod_cast hKB
    have hgeom : (∑ j ∈ Finset.range K, 1/(↑((2:ℕ)^j):ℝ)) ≤ 2 := by
      calc
        _ = ∑ j ∈ Finset.range K, (1/2:ℝ)^j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
        _ ≤ _ := by
          rw [geometric_half_prefix]
          have h : 0 ≤ 2*(1/2:ℝ)^K := by positivity
          linarith
    have hs : (∑ j ∈ Finset.range K, 1/((min (2^j) B:ℕ):ℝ)) ≤ 5 := by
      calc
        _ ≤ ∑ j ∈ Finset.range K, (1/(↑((2:ℕ)^j):ℝ)+1/(B:ℝ)) :=
          Finset.sum_le_sum (fun j _ ↦ reciprocal_min_le (a := 2^j) (by positivity) hB)
        _ = (∑ j ∈ Finset.range K, 1/(↑((2:ℕ)^j):ℝ)) + (K:ℝ)/(B:ℝ) := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
        _ ≤ _ := by linarith
    have hcake := level_sum_eq_tail_counts (Finset.Icc 2 N)
      (fun m ↦ bandLevel m.minFac) K hlevel
    calc
      _ = ∑ j ∈ Finset.range K, ((levelTail N j).card:ℝ) := hcake
      _ ≤ ∑ j ∈ Finset.range K, 4*(N:ℝ)/(min (2^j) B:ℕ) :=
        Finset.sum_le_sum (fun j _ ↦ levelTail_card_le (j := j) hK hK2)
      _ = 4*(N:ℝ)*(∑ j ∈ Finset.range K, 1/((min (2^j) B:ℕ):ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*(N:ℝ) by positivity)
        linarith

/-- The complete near-translate budget is at most 40N, independently
of the greedy model and the far budget. -/
theorem near_translate_budget (N : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, ∑ d ∈ Finset.Ico m.minFac (cutoff m.minFac), 1/(d:ℝ))
      ≤ 40*(N:ℝ) := by
  calc
    _ ≤ ∑ m ∈ Finset.Icc 2 N, (2:ℝ)*bandLevel m.minFac := by
      apply Finset.sum_le_sum
      intro m hm
      have hi := Finset.mem_Icc.mp hm
      have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      exact near_harmonic_budget hp.pos
    _ = 2*(∑ m ∈ Finset.Icc 2 N, (bandLevel m.minFac:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith [minFac_level_sum_le N]

end Erdos460.ElementaryTail

#print axioms Erdos460.ElementaryTail.bandLevel_mono
#print axioms Erdos460.ElementaryTail.harmonic_block_lower
#print axioms Erdos460.ElementaryTail.harmonic_dyadic_lower
#print axioms Erdos460.ElementaryTail.factorial_period_fits
#print axioms Erdos460.ElementaryTail.coprime_factorial_of_minFac_gt
#print axioms Erdos460.ElementaryTail.levelTail_card_le
#print axioms Erdos460.ElementaryTail.minFac_level_sum_le
#print axioms Erdos460.ElementaryTail.near_translate_budget
