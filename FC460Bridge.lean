/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import FC460Reference
public import ElementaryConsequences
@[expose] public section

open Filter
namespace FCReference.Erdos460

/-- The prescribed offset one is compatible with every earlier offset in the strict scan. -/
theorem prefix_invariants (b : Bool) (n : ℕ) (hn : 1 < n) :
    ∀ t < n, (∀ a ∈ greedyPrefix b n t, a ≤ t) ∧
      ((greedyPrefix b n t : Finset ℕ) : Set ℕ).Pairwise
        (fun a c => Nat.Coprime (n - a) (n - c)) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    cases b <;> simp [greedyPrefix, Set.Pairwise]
  | succ t ih =>
    intro ht
    obtain ⟨hle, hpair⟩ := ih (by omega)
    rw [greedyPrefix]
    split_ifs with h
    · constructor
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · omega
        · exact (hle a ha).trans (by omega)
      · have hadj : ∀ c ∈ greedyPrefix b n t, Nat.Coprime (n - (t+1)) (n-c) := by
          rcases h with hone | hall
          · intro c hc
            have hs := hle c hc
            have hc0 : c = 0 := by omega
            obtain rfl := hc0
            have he : n = (n-1)+1 := by omega
            have hcop : Nat.Coprime (n-1) n := by
              conv_rhs => rw [he]
              simp
            simpa [hone] using hcop
          · exact hall
        intro a ha c hc hne
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
          rcases Finset.mem_insert.mp hc with hc' | hc
        · exact (hne hc'.symm).elim
        · exact hadj _ hc
        · subst c
          exact (hadj _ ha).symm
        · exact hpair ha hc hne
    · exact ⟨fun a ha => (hle a ha).trans (by omega), hpair⟩

noncomputable def translates (b : Bool) (n : ℕ) : Finset ℕ :=
  (selected b n).image (fun a => n-a)

theorem translates_admissible (b : Bool) (n : ℕ) :
    _root_.Erdos460.Admissible n (translates b n) := by
  classical
  constructor
  · intro m hm
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    have hh := (Finset.mem_filter.mp ha).2
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro m hm k hk hmk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
    have hap := Finset.mem_filter.mp ha
    have hcp := Finset.mem_filter.mp hc
    have hn : 1 < n := by omega
    exact (prefix_invariants b n hn (n-1) (by omega)).2 hap.1 hcp.1
      (fun e => hmk (congrArg (fun z : ℕ => n-z) e))

theorem proper_iff_not_rough (n a : ℕ) (ha : a < n) :
    Proper n a ↔ ¬ _root_.Erdos460.Rough (n-a) (n-(n-a)) := by
  rw [show n-(n-a)=a by omega]
  unfold Proper _root_.Erdos460.Rough
  constructor
  · rintro ⟨p,hp,hpa,hpd⟩ (h1 | hrough)
    · have he : p ∣ 1 := h1 ▸ hpd
      have hp1 := Nat.dvd_one.mp he
      exact hp.ne_one hp1
    · exact (not_lt_of_ge hpa) (hrough p hp hpd)
  · intro h
    by_contra hno
    apply h
    right
    intro p hp hpd
    exact lt_of_not_ge (fun hpa => hno ⟨p,hp,hpa,hpd⟩)

theorem properSum_eq (b : Bool) (n : ℕ) :
    properSum b n = _root_.Erdos460.properWeight n (translates b n) := by
  classical
  unfold properSum _root_.Erdos460.properWeight _root_.Erdos460.weight
  have hs : translates b n \ _root_.Erdos460.roughSet n =
      ((selected b n).filter (Proper n)).image (fun a => n-a) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hm
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hin
      have h := (Finset.mem_filter.mp ha).2
      apply Finset.mem_image.mpr
      refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,rfl⟩
      apply (proper_iff_not_rough n a h.2).mpr
      intro hr
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hr⟩)
    · intro hm
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hsel,hprop⟩ := Finset.mem_filter.mp ha
      have h := (Finset.mem_filter.mp hsel).2
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_image.mpr ⟨a,hsel,rfl⟩,?_⟩
      intro hr
      exact (proper_iff_not_rough n a h.2).mp hprop (Finset.mem_filter.mp hr).2
  rw [hs,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    rw [show n-(n-a)=a by omega]
  · intro a ha c hc he
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
    change n-a = n-c at he
    omega

theorem properSum_dyadic (b : Bool) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properSum b n ≤ 84 := by
  obtain ⟨n,hn,h⟩ := _root_.Erdos460.ElementaryConsequences.proper_dyadic_84
    (translates b) (translates_admissible b) m hm
  exact ⟨n,hn,(properSum_eq b n).trans_le h⟩

/-- Negative answer to FC's anchored proper-only question, also valid without the anchor. -/
theorem properSum_not_tendsto (b : Bool) : ¬ Tendsto (properSum b) atTop atTop := by
  intro h
  obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 h (85 : ℝ))
  obtain ⟨n,hn,h84⟩ := properSum_dyadic b (K+1) (by omega)
  have hnK : K ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
  have h85 := hK n hnK
  linarith

/-- Above 42, every level is beaten arbitrarily far out, for either scan. -/
theorem properSum_frequently_le (b : Bool) (B : ℝ) (hB : 42 < B) (K : ℕ) :
    ∃ n > K, properSum b n ≤ B := by
  classical
  by_contra! hn
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) * B / (B-42))
  have hgap : (K : ℝ) * B < (N : ℝ) * (B-42) :=
    (div_lt_iff₀ (sub_pos.mpr hB)).mp hN
  have hKN : K ≤ N := by
    by_contra! h
    have h' : (N : ℝ) ≤ K := by exact_mod_cast h.le
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ B by linarith)
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith only [hgap,h'',hN0]
  let A := translates b
  have hu : (∑ n ∈ Finset.Ioc K N, properSum b n) ≤ 42 * (N : ℝ) := by
    simp_rw [properSum_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ioc K N ⊆ Finset.Icc 1 N from fun n h => by
        have hh := Finset.mem_Ioc.mp h
        exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)
      (fun n _ _ => by
        unfold _root_.Erdos460.properWeight _root_.Erdos460.weight
        exact Finset.sum_nonneg fun _ _ => by positivity)).trans
      (_root_.Erdos460.ElementaryMean.proper_mean_42 N A (translates_admissible b))
  have hl : (∑ _n ∈ Finset.Ioc K N, B) ≤ ∑ n ∈ Finset.Ioc K N, properSum b n :=
    Finset.sum_le_sum (fun n h => (hn n (Finset.mem_Ioc.mp h).1).le)
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hKN] at hl
  linarith only [hl,hu,hgap]

/-- The exact negative endpoint for the anchored version of FC #460(ii). -/
theorem erdos_460_parts_ii_neg : ¬ Tendsto (properSum true) atTop atTop :=
  properSum_not_tendsto true

example : selected true 6 = {1,5} := by decide
example : selected false 6 = {1,2,3,5} := by decide
example : Proper 6 2 := ⟨2,by decide,by decide,by decide⟩
example : ¬ Proper 6 5 := by
  rintro ⟨p,hp,_,hd⟩
  exact hp.ne_one (Nat.dvd_one.mp hd)

end FCReference.Erdos460

#print axioms FCReference.Erdos460.properSum_eq
#print axioms FCReference.Erdos460.properSum_dyadic
#print axioms FCReference.Erdos460.properSum_not_tendsto

#print axioms FCReference.Erdos460.properSum_frequently_le

#print axioms FCReference.Erdos460.erdos_460_parts_ii_neg
