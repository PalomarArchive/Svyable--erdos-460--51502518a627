import ShiftTail
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos460.Acquisition.ShiftTail

theorem prime_iff_natPrime (p : ℕ) : Prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]
  rfl

noncomputable def prefixWeight (S : ℕ → Prop) (D : ℕ) : ℝ :=
  open Classical in
  ∑ d ∈ (Finset.Icc 1 D).filter S, 1 / (d : ℝ)

noncomputable def primeTail (s Y : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc (s+1) Y).filter Nat.Prime, 1 / (p : ℝ)

theorem primeTail_mono (s : ℕ) {Y Z : ℕ} (h : Y≤Z) :
    primeTail s Y ≤ primeTail s Z := by
  unfold primeTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩,hp⟩
  · intro p _ _
    positivity

/-- The shifted-prime argument uses the already formalized elementary
    divergence of reciprocal primes, not any short interval theorem. -/
theorem primeTail_diverges (s : ℕ) (C : ℝ) :
    ∃ K, ∀ Y≥K, C ≤ primeTail s Y := by
  classical
  have hex : ∃ K, C < primeTail s K := by
    by_contra! hn
    apply not_summable_one_div_on_primes
    let H := (Finset.range (s+1)).filter Nat.Prime
    apply summable_of_sum_range_le
      (c := (∑ p ∈ H, 1/(p:ℝ)) + C)
    · intro i
      simp only [Set.indicator_apply,Set.mem_ofPred_eq]
      split <;> positivity
    · intro n
      let P := (Finset.range n).filter Nat.Prime
      let T := (Finset.Icc (s+1) n).filter Nat.Prime
      have hsub : P ⊆ H ∪ T := by
        intro p hp
        obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
        have hpn := Finset.mem_range.mp hi
        by_cases h : p<s+1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩)
      have hdis : Disjoint H T := by
        apply Finset.disjoint_left.mpr
        intro p hp ht
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
        omega
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p : ℕ => (1:ℝ)/p) hsub (by intro p _ _; positivity)
      rw [Finset.sum_union hdis] at hsum
      have ht := hn n
      change (∑ p ∈ T, (1:ℝ)/p) ≤ C at ht
      calc
        _ = ∑ p ∈ P, (1:ℝ)/p := by
          simp [P,Finset.sum_filter,Set.indicator_apply]
        _ ≤ _ := by linarith
  obtain ⟨K,hK⟩ := hex
  exact ⟨K,fun Y hY => hK.le.trans (primeTail_mono s hY)⟩

theorem prefixWeight_mono (S : ℕ → Prop) {D E : ℕ} (h : D≤E) :
    prefixWeight S D ≤ prefixWeight S E := by
  classical
  unfold prefixWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩,hs⟩
  · intro d _ _
    positivity

theorem positive_prefix_lower {M Y s : ℕ} {S : ℕ → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s)
    (hG : Greedy (M+s) S) :
    primeTail s (Y-s)/2 ≤ prefixWeight S Y := by
  classical
  let P := (Finset.Icc (s+1) (Y-s)).filter Nat.Prime
  let T := P.image (fun p => s+p)
  have hsub : T ⊆ (Finset.Icc 1 Y).filter S := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    have hp0 := hp.pos
    have hsp : s<p := by omega
    have hsum : s+p≤Y := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hsum⟩,
      positive_prime_forced hw hM hs hsp ((prime_iff_natPrime p).mpr hp) hsum hG⟩
  have hinj : Set.InjOn (fun p : ℕ => s+p) (P : Set ℕ) := by
    intro p hp q hq he
    change s+p=s+q at he
    omega
  calc
    primeTail s (Y-s)/2 = ∑ p ∈ P, (1 / (p:ℝ))/2 := by
      unfold primeTail P
      rw [Finset.sum_div]
    _ ≤ ∑ p ∈ P, 1 / ((s+p:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have hsp : (s:ℝ)≤p := by exact_mod_cast (show s≤p by omega)
      rw [div_div,Nat.cast_add]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = ∑ d ∈ T, 1/(d:ℝ) := (Finset.sum_image (f := fun d : ℕ => (1:ℝ)/d) hinj).symm
    _ ≤ prefixWeight S Y := by
      unfold prefixWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro d _ _; positivity)

theorem negative_prefix_lower {M Y s : ℕ} {S : ℕ → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 0<s)
    (hG : Greedy (M-s) S) :
    primeTail s Y ≤ prefixWeight S (Y-s) := by
  classical
  let P := (Finset.Icc (s+1) Y).filter Nat.Prime
  let T := P.image (fun p => p-s)
  have hsub : T ⊆ (Finset.Icc 1 (Y-s)).filter S := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      negative_prime_forced hw hM hs (by omega) ((prime_iff_natPrime p).mpr hp) hhi hG⟩
  have hinj : Set.InjOn (fun p : ℕ => p-s) (P : Set ℕ) := by
    intro p hp q hq he
    change p-s=q-s at he
    have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hq' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  calc
    primeTail s Y = ∑ p ∈ P, 1/(p:ℝ) := rfl
    _ ≤ ∑ p ∈ P, 1/((p-s:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<p-s by omega))
        (by exact_mod_cast Nat.sub_le p s)
    _ = ∑ d ∈ T, 1/(d:ℝ) := (Finset.sum_image (f := fun d : ℕ => (1:ℝ)/d) hinj).symm
    _ ≤ prefixWeight S (Y-s) := by
      unfold prefixWeight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro d _ _; positivity)

/-- Positive fixed shifts >=2 cannot supply bounded full-weight
    subsequences if their wheel cutoffs tend to infinity. -/
theorem positive_shift_diverges (s : ℕ) (hs : 2≤s) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ S, Greedy (M+s) S → C ≤ prefixWeight S Y := by
  obtain ⟨K,hK⟩ := primeTail_diverges s (2*C)
  refine ⟨K+s,?_⟩
  intro Y hY M hM hw S hG
  have h := hK (Y-s) (by omega)
  have hlow := positive_prefix_lower hw hM hs hG
  linarith

/-- Negative fixed shifts cannot supply bounded full-weight
    subsequences if their wheel cutoffs tend to infinity. -/
theorem negative_shift_diverges (s : ℕ) (hs : 0<s) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ S, Greedy (M-s) S → C ≤ prefixWeight S (Y-s) := by
  obtain ⟨K,hK⟩ := primeTail_diverges s C
  exact ⟨K,fun Y hY M hM hw S hG =>
    (hK Y hY).trans (negative_prefix_lower hw hM hs hG)⟩

theorem zero_shift_prefix_weight {M Y : ℕ} {S : ℕ → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hY : 1≤Y) (hG : Greedy M S) :
    prefixWeight S Y = 1 := by
  classical
  unfold prefixWeight
  have he : (Finset.Icc 1 Y).filter S = {1} := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd,hdY⟩,hs⟩
      exact (zero_shift_iff hw hM hd hdY hG).mp hs
    · rintro rfl
      exact ⟨⟨by omega,hY⟩,one_selected hG (by omega)⟩
  rw [he]
  norm_num

theorem unit_shift_prefix_weight {M Y : ℕ} {S : ℕ → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hY : 2≤Y) (hG : Greedy (M+1) S) :
    prefixWeight S Y = 3/2 := by
  classical
  unfold prefixWeight
  have he : (Finset.Icc 1 Y).filter S = {1,2} := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd,hdY⟩,hs⟩
      exact (unit_shift_iff hw hM hY hd hdY hG).mp hs
    · rintro (rfl|rfl)
      · exact ⟨⟨by omega,by omega⟩,(unit_shift_iff hw hM hY (by decide) (by omega) hG).mpr (Or.inl rfl)⟩
      · exact ⟨⟨by omega,by omega⟩,(unit_shift_iff hw hM hY (by decide) hY hG).mpr (Or.inr rfl)⟩
  rw [he]
  norm_num

#print axioms primeTail_diverges
#print axioms positive_prefix_lower
#print axioms negative_prefix_lower
#print axioms positive_shift_diverges
#print axioms negative_shift_diverges
#print axioms zero_shift_prefix_weight
#print axioms unit_shift_prefix_weight

theorem primeTail_mono_both {s B Y Z : ℕ} (hs : s≤B) (hY : Y≤Z) :
    primeTail B Y ≤ primeTail s Z := by
  unfold primeTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi.trans hY⟩,hp⟩
  · intro p _ _
    positivity

/-- Uniform for arbitrary moving positive shifts in a bounded range. -/
theorem positive_bounded_shifts_diverge (B : ℕ) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 2≤s → s≤B → ∀ S, Greedy (M+s) S →
        C ≤ prefixWeight S Y := by
  obtain ⟨K,hK⟩ := primeTail_diverges B (2*C)
  refine ⟨K+B,?_⟩
  intro Y hY M hM hw s hs hsB S hG
  have h := hK (Y-B) (by omega)
  have htail : primeTail B (Y-B) ≤ primeTail s (Y-s) :=
    primeTail_mono_both hsB (by omega)
  have hlow := positive_prefix_lower hw hM hs hG
  linarith

/-- Uniform for arbitrary moving negative shifts in a bounded range. -/
theorem negative_bounded_shifts_diverge (B : ℕ) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 0<s → s≤B → ∀ S, Greedy (M-s) S →
        C ≤ prefixWeight S (Y-s) := by
  obtain ⟨K,hK⟩ := primeTail_diverges B C
  refine ⟨K,?_⟩
  intro Y hY M hM hw s hs hsB S hG
  exact (hK Y hY).trans ((primeTail_mono_both hsB (le_refl Y)).trans
    (negative_prefix_lower hw hM hs hG))

/-- Direct strict full-weight conclusions, not merely fixed-cutoff claims. -/
theorem positive_full_weight_diverges (B : ℕ) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 2≤s → s≤B → ∀ S, Greedy (M+s) S →
        C ≤ prefixWeight S (M+s-1) := by
  obtain ⟨K,hK⟩ := positive_bounded_shifts_diverge B C
  refine ⟨K,?_⟩
  intro Y hY M hM hw s hs hsB S hG
  exact (hK Y hY M hM hw s hs hsB S hG).trans
    (prefixWeight_mono S (by omega))

theorem negative_full_weight_diverges (B : ℕ) (C : ℝ) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, ∀ M>Y, Wheel M Y →
      ∀ s, 0<s → s≤B → ∀ S, Greedy (M-s) S →
        C ≤ prefixWeight S (M-s-1) := by
  obtain ⟨K,hK⟩ := negative_bounded_shifts_diverge B C
  refine ⟨K,?_⟩
  intro Y hY M hM hw s hs hsB S hG
  exact (hK Y hY M hM hw s hs hsB S hG).trans
    (prefixWeight_mono S (by omega))

#print axioms primeTail_mono_both
#print axioms positive_bounded_shifts_diverge
#print axioms negative_bounded_shifts_diverge
#print axioms positive_full_weight_diverges
#print axioms negative_full_weight_diverges

end Erdos460.Acquisition.ShiftTail
