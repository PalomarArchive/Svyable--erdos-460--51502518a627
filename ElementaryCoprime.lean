/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Mathlib

@[expose] public section
open scoped BigOperators
namespace Erdos460.ElementaryCoprime

/-! A finite gcd-class packing proof of the harmonic upper bound for
the density of coprime residues. This replaces the Euler product in
the elementary proper-mean argument. -/

def unitsBelow (Q : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun r ↦ Nat.Coprime r Q)

def gcdClass (Q a : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun r ↦ Nat.gcd r Q = a)

/-- Passing to a remainder does not destroy coprimality. -/
theorem coprime_mod_right {r q : ℕ} (hr : Nat.Coprime r q) :
    Nat.Coprime (r % q) q := by
  by_contra hc
  obtain ⟨p,hp,hpr,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hmul : p ∣ q*(r/q) := hpq.trans (dvd_mul_right _ _)
  have hdiv := Nat.dvd_add hpr hmul
  rw [Nat.mod_add_div] at hdiv
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdiv,hpq⟩) hr

/-- If q divides Q, every unit modulo Q is a unit modulo q. -/
theorem coprime_of_dvd_right {r q Q : ℕ}
    (hr : Nat.Coprime r Q) (hq : q ∣ Q) : Nat.Coprime r q := by
  by_contra hc
  obtain ⟨p,hp,hpr,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpr,hpq.trans hq⟩) hr

/-- For a positive divisor a of Q, unit residues inject into the
product of the gcd-a class and a labels. The injection uses quotient
and remainder modulo Q/a, so no CRT or multiplicative totient
formula is needed. -/
theorem units_card_le_gcdClass_mul {Q a : ℕ}
    (hQ : 0 < Q) (ha : 0 < a) (hd : a ∣ Q) :
    (unitsBelow Q).card ≤ (gcdClass Q a).card * a := by
  classical
  let q := Q/a
  have hQeq : a*q = Q := by
    have h := Nat.mod_add_div Q a
    rw [Nat.mod_eq_zero_of_dvd hd, zero_add] at h
    exact h
  have hq : 0 < q := by
    by_contra hn
    have he : q = 0 := le_antisymm (Nat.le_of_not_gt hn) (Nat.zero_le q)
    rw [he,mul_zero] at hQeq
    omega
  have hqdiv : q ∣ Q := ⟨a,by rw [mul_comm]; exact hQeq.symm⟩
  let f : ℕ → ℕ × ℕ := fun r ↦ (a*(r%q), r/q)
  have hmaps : ∀ r ∈ unitsBelow Q, f r ∈ (gcdClass Q a).product (Finset.range a) := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hrQ := Finset.mem_range.mp hr'.1
    have hc := coprime_mod_right (coprime_of_dvd_right hr'.2 hqdiv)
    have hlt : a*(r%q) < Q := by
      have hh := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt r hq) ha
      rwa [hQeq] at hh
    have hg : Nat.gcd (a*(r%q)) Q = a := by
      calc
        _ = Nat.gcd (a*(r%q)) (a*q) := by rw [hQeq]
        _ = a * Nat.gcd (r%q) q := by
          first
          | exact Nat.gcd_mul_left a (r%q) q
          | exact?
        _ = a := by
          change Nat.gcd (r%q) q = 1 at hc
          rw [hc,mul_one]
    have hdivlt : r/q < a := by
      by_contra hn
      have hle : q*a ≤ q*(r/q) := Nat.mul_le_mul_left q (by omega)
      have he : q*a = Q := by rw [mul_comm,hQeq]
      have hrdecomp := Nat.mod_add_div r q
      omega
    exact Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,hg⟩,
      Finset.mem_range.mpr hdivlt⟩
  have hinj : Set.InjOn f (unitsBelow Q) := by
    intro r _ s _ he
    have he1 : a*(r%q) = a*(s%q) := congrArg Prod.fst he
    have he2 : r/q = s/q := congrArg Prod.snd he
    have hm : r%q = s%q := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hh | hh
      · have hlt := Nat.mul_lt_mul_of_pos_left hh ha
        omega
      · have hlt := Nat.mul_lt_mul_of_pos_left hh ha
        omega
    have hr := Nat.mod_add_div r q
    have hs := Nat.mod_add_div s q
    rw [hm,he2] at hr
    omega
  have hsub : (unitsBelow Q).image f ⊆ (gcdClass Q a).product (Finset.range a) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    exact hmaps r hr
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  change (unitsBelow Q).card ≤ ((gcdClass Q a) ×ˢ (Finset.range a)).card at hcard
  rw [Finset.card_product,Finset.card_range] at hcard
  exact hcard

/-- The disjoint gcd classes indexed by any finite collection of
divisors have total mass at most Q. -/
theorem gcdClass_card_sum_le (Q : ℕ) (D : Finset ℕ) :
    (∑ a ∈ D, ((gcdClass Q a).card:ℝ)) ≤ Q := by
  classical
  have hrow : ∀ r ∈ Finset.range Q,
      (∑ a ∈ D, if Nat.gcd r Q = a then (1:ℝ) else 0) ≤ 1 := by
    intro r _
    rw [← Finset.sum_filter]
    have hs : D.filter (fun a ↦ Nat.gcd r Q = a) ⊆ {Nat.gcd r Q} := by
      intro a ha
      have he := (Finset.mem_filter.mp ha).2
      exact Finset.mem_singleton.mpr he.symm
    calc
      _ ≤ ∑ _a ∈ ({Nat.gcd r Q}:Finset ℕ), (1:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)
      _ = _ := by simp
  calc
    _ = ∑ a ∈ D, ∑ r ∈ Finset.range Q,
        if Nat.gcd r Q = a then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter]
      simp [gcdClass]
    _ = ∑ r ∈ Finset.range Q, ∑ a ∈ D,
        if Nat.gcd r Q = a then (1:ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _r ∈ Finset.range Q, (1:ℝ) := Finset.sum_le_sum hrow
    _ = _ := by simp

/-- General harmonic packing inequality. Any finite collection of
positive divisors of Q furnishes a bound on the number of its units. -/
theorem units_card_mul_harmonic_le {Q : ℕ} (hQ : 0 < Q)
    (D : Finset ℕ) (hD : ∀ a ∈ D, 0 < a ∧ a ∣ Q) :
    ((unitsBelow Q).card:ℝ) * (∑ a ∈ D, 1/(a:ℝ)) ≤ Q := by
  have hclass : ∀ a ∈ D,
      ((unitsBelow Q).card:ℝ) * (1/(a:ℝ)) ≤ ((gcdClass Q a).card:ℝ) := by
    intro a ha
    have h := units_card_le_gcdClass_mul hQ (hD a ha).1 (hD a ha).2
    have h' : ((unitsBelow Q).card:ℝ) ≤ ((gcdClass Q a).card:ℝ)*a := by
      exact_mod_cast h
    have haR : (0:ℝ) < a := by exact_mod_cast (hD a ha).1
    rw [mul_one_div]
    exact (div_le_iff₀ haR).mpr h'
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hclass).trans (gcdClass_card_sum_le Q D)

/-- Finite periodic counting: a prefix of length N meets no more than
floor(N/Q)+1 complete residue blocks. -/
theorem coprime_prefix_card_le {Q N : ℕ} (hQ : 0 < Q) :
    ((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m Q)).card ≤
      (unitsBelow Q).card * (N/Q+1) := by
  classical
  let S := (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m Q)
  let f : ℕ → ℕ × ℕ := fun m ↦ (m%Q,m/Q)
  have hmaps : ∀ m ∈ S, f m ∈ (unitsBelow Q).product (Finset.range (N/Q+1)) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hle := (Finset.mem_Icc.mp hm'.1).2
    have hd : m/Q ≤ N/Q := by
      first
      | exact Nat.div_le_div_right hle
      | exact?
    exact Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hQ),
        coprime_mod_right hm'.2⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hd)⟩
  have hinj : Set.InjOn f S := by
    intro m _ n _ he
    have h1 : m%Q = n%Q := congrArg Prod.fst he
    have h2 : m/Q = n/Q := congrArg Prod.snd he
    have hm := Nat.mod_add_div m Q
    have hn := Nat.mod_add_div n Q
    rw [h1,h2] at hm
    omega
  have hsub : S.image f ⊆ (unitsBelow Q).product (Finset.range (N/Q+1)) := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
    exact hmaps m hm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hc
  change S.card ≤ ((unitsBelow Q) ×ˢ (Finset.range (N/Q+1))).card at hc
  rw [Finset.card_product,Finset.card_range] at hc
  exact hc

/-- Combining packing with complete residue blocks gives the harmonic
density bound directly, with factor two for the possible last block. -/
theorem coprime_prefix_mul_harmonic_le {Q N : ℕ}
    (hQ : 0 < Q) (hQN : Q ≤ N) (D : Finset ℕ)
    (hD : ∀ a ∈ D, 0 < a ∧ a ∣ Q) :
    (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m Q)).card:ℝ) *
      (∑ a ∈ D, 1/(a:ℝ)) ≤ 2*(N:ℝ) := by
  let H : ℝ := ∑ a ∈ D, 1/(a:ℝ)
  have hH : 0 ≤ H := Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hcount := coprime_prefix_card_le (N := N) hQ
  have hc : (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m Q)).card:ℝ)
      ≤ ((unitsBelow Q).card:ℝ)*((N/Q+1:ℕ):ℝ) := by exact_mod_cast hcount
  have hpack := units_card_mul_harmonic_le hQ D hD
  have hmul : Q*(N/Q+1) ≤ 2*N := by
    have hh := Nat.mod_add_div N Q
    rw [Nat.mul_add,mul_one]
    omega
  have hmulR : (Q:ℝ)*((N/Q+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hmul
  change _ * H ≤ _
  calc
    _ ≤ (((unitsBelow Q).card:ℝ)*((N/Q+1:ℕ):ℝ))*H :=
      mul_le_mul_of_nonneg_right hc hH
    _ = (((unitsBelow Q).card:ℝ)*H)*((N/Q+1:ℕ):ℝ) := by ring
    _ ≤ (Q:ℝ)*((N/Q+1:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right hpack (by positivity)
    _ ≤ _ := hmulR

/-- Specialization to factorial periods, with no formula for the
totient of a factorial. -/
theorem factorial_coprime_prefix_mul_harmonic_le (y N : ℕ)
    (h : y.factorial ≤ N) :
    (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m y.factorial)).card:ℝ) *
      (∑ a ∈ Finset.Icc 1 y, 1/(a:ℝ)) ≤ 2*(N:ℝ) := by
  apply coprime_prefix_mul_harmonic_le (Nat.factorial_pos y) h
  intro a ha
  have h' := Finset.mem_Icc.mp ha
  exact ⟨by omega,Nat.dvd_factorial (by omega) h'.2⟩

end Erdos460.ElementaryCoprime

#print axioms Erdos460.ElementaryCoprime.coprime_mod_right
#print axioms Erdos460.ElementaryCoprime.coprime_of_dvd_right
#print axioms Erdos460.ElementaryCoprime.units_card_le_gcdClass_mul
#print axioms Erdos460.ElementaryCoprime.gcdClass_card_sum_le
#print axioms Erdos460.ElementaryCoprime.units_card_mul_harmonic_le
#print axioms Erdos460.ElementaryCoprime.coprime_prefix_card_le
#print axioms Erdos460.ElementaryCoprime.coprime_prefix_mul_harmonic_le
#print axioms Erdos460.ElementaryCoprime.factorial_coprime_prefix_mul_harmonic_le
