/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Oscillation

@[expose] public section
open scoped BigOperators
namespace Erdos460

/-! The offset model is defined on all natural offsets, including the
tail beyond n. Absolute translated integers are used for coprimality.
Only positive offsets strictly below n contribute to the truncated sum.
Neither the infinite rule nor its existence is defined in terms of Greedy. -/

/-- Absolute value of the translated integer n-d, in natural coordinates. -/
def offsetTranslate (n d : ℕ) : ℕ := (n-d)+(d-n)

theorem offsetTranslate_of_le {n d : ℕ} (h : d ≤ n) :
    offsetTranslate n d = n-d := by
  unfold offsetTranslate
  omega

/-- Acceptance is exactly compatibility with every earlier selected
positive offset, and optionally with offset zero. -/
def InfiniteOffsetRule (b : Bool) (n : ℕ) (S : Set ℕ) : Prop :=
  0 ∉ S ∧ ∀ d : ℕ, 0 < d →
    (d ∈ S ↔ (b = true → Nat.Coprime (offsetTranslate n d) n) ∧
      ∀ e : ℕ, e < d → e ∈ S →
        Nat.Coprime (offsetTranslate n d) (offsetTranslate n e))

/-- Construct the infinite greedy offset predicate by well-founded
recursion on the offset, without a finite-model existence hypothesis. -/
def offsetSelected (b : Bool) (n : ℕ) (d : ℕ) : Prop :=
  0 < d ∧ (b = true → Nat.Coprime (offsetTranslate n d) n) ∧
    ∀ e : ℕ, (he : e < d) → offsetSelected b n e →
      Nat.Coprime (offsetTranslate n d) (offsetTranslate n e)
termination_by d

def canonicalOffsets (b : Bool) (n : ℕ) : Set ℕ :=
  {d | offsetSelected b n d}

theorem canonicalOffsets_rule (b : Bool) (n : ℕ) :
    InfiniteOffsetRule b n (canonicalOffsets b n) := by
  constructor
  · change ¬ offsetSelected b n 0
    rw [offsetSelected]
    omega
  · intro d hd
    change offsetSelected b n d ↔
      (b = true → Nat.Coprime (offsetTranslate n d) n) ∧
      ∀ e : ℕ, e < d → offsetSelected b n e →
        Nat.Coprime (offsetTranslate n d) (offsetTranslate n e)
    rw [offsetSelected]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd,h⟩⟩

/-- The infinite acceptance rule determines its selected offsets uniquely. -/
theorem infiniteOffsetRule_unique {b : Bool} {n : ℕ} {S T : Set ℕ}
    (hS : InfiniteOffsetRule b n S) (hT : InfiniteOffsetRule b n T) :
    S = T := by
  ext d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd : d = 0
    · subst d
      exact ⟨fun h ↦ (hS.1 h).elim, fun h ↦ (hT.1 h).elim⟩
    have hdpos : 0 < d := by omega
    rw [hS.2 d hdpos, hT.2 d hdpos]
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨hz, fun e hed ht ↦ he e hed ((ih e hed).mpr ht)⟩
    · rintro ⟨hz, he⟩
      exact ⟨hz, fun e hed hs ↦ he e hed ((ih e hed).mp hs)⟩

theorem infiniteOffsetRule_exists_unique (b : Bool) (n : ℕ) :
    ∃! S : Set ℕ, InfiniteOffsetRule b n S :=
  ⟨canonicalOffsets b n, canonicalOffsets_rule b n,
    fun S hS ↦ infiniteOffsetRule_unique hS (canonicalOffsets_rule b n)⟩

noncomputable def offsetPrefix (n : ℕ) (S : Set ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (fun m ↦ n-m ∈ S)

theorem mem_offsetPrefix {n m : ℕ} {S : Set ℕ} :
    m ∈ offsetPrefix n S ↔ m ∈ Finset.Ico 1 n ∧ n-m ∈ S := by
  classical
  simp [offsetPrefix]

/-- The finite translated set of an independently specified infinite
offset rule satisfies exactly the existing finite greedy predicate. -/
theorem offsetPrefix_greedy {b : Bool} {n : ℕ} {S : Set ℕ}
    (hS : InfiniteOffsetRule b n S) : Greedy b n (offsetPrefix n S) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro m hm
    exact (mem_offsetPrefix.mp hm).1
  · intro x hx y hy hxy
    change x ∈ offsetPrefix n S at hx
    change y ∈ offsetPrefix n S at hy
    have hx' := mem_offsetPrefix.mp hx
    have hy' := mem_offsetPrefix.mp hy
    have hxi := Finset.mem_Ico.mp hx'.1
    have hyi := Finset.mem_Ico.mp hy'.1
    have htx : offsetTranslate n (n-x) = x := by
      unfold offsetTranslate
      omega
    have hty : offsetTranslate n (n-y) = y := by
      unfold offsetTranslate
      omega
    by_cases h : x < y
    · have hc := ((hS.2 (n-x) (by omega)).mp hx'.2).2
        (n-y) (by omega) hy'.2
      simpa only [htx, hty] using hc
    · have hc := ((hS.2 (n-y) (by omega)).mp hy'.2).2
        (n-x) (by omega) hx'.2
      simpa only [htx, hty] using hc.symm
  · intro m hm hb
    have hm' := mem_offsetPrefix.mp hm
    have hi := Finset.mem_Ico.mp hm'.1
    have ht : offsetTranslate n (n-m) = m := by
      unfold offsetTranslate
      omega
    have hc := ((hS.2 (n-m) (by omega)).mp hm'.2).1 hb
    simpa only [ht] using hc
  · intro m hm hz he
    have hi := Finset.mem_Ico.mp hm
    have ht : offsetTranslate n (n-m) = m := by
      unfold offsetTranslate
      omega
    apply mem_offsetPrefix.mpr
    refine ⟨hm, (hS.2 (n-m) (by omega)).mpr ⟨?_, ?_⟩⟩
    · rw [ht]
      exact hz
    · intro e hed hes
      have he0 : 0 < e := by
        by_contra h
        have heq : e = 0 := by omega
        exact hS.1 (heq ▸ hes)
      have hte : n-e ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
      have heq : n-(n-e) = e := by omega
      have hmem : n-e ∈ offsetPrefix n S :=
        mem_offsetPrefix.mpr ⟨hte, by simpa only [heq] using hes⟩
      rw [ht, offsetTranslate_of_le (show e ≤ n by omega)]
      exact he (n-e) hmem (by omega)

/-- Conversely, every finite greedy realization is the restriction
of the unique infinite offset rule. No consistency assumption remains. -/
theorem greedy_eq_canonicalPrefix {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hA : Greedy b n A) : A = offsetPrefix n (canonicalOffsets b n) :=
  greedy_unique hA (offsetPrefix_greedy (canonicalOffsets_rule b n))

noncomputable def truncatedOffsets (n : ℕ) (S : Set ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (fun d ↦ d ∈ S)

noncomputable def truncatedWeight (n : ℕ) (S : Set ℕ) : ℝ :=
  ∑ d ∈ truncatedOffsets n S, 1/(d:ℝ)

theorem mem_truncatedOffsets {n d : ℕ} {S : Set ℕ} :
    d ∈ truncatedOffsets n S ↔ d ∈ Finset.Ico 1 n ∧ d ∈ S := by
  classical
  simp [truncatedOffsets]

theorem truncatedOffsets_image (n : ℕ) (S : Set ℕ) :
    (truncatedOffsets n S).image (fun d ↦ n-d) = offsetPrefix n S := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
    have hd' := mem_truncatedOffsets.mp hd
    have hi := Finset.mem_Ico.mp hd'.1
    have he : n-(n-d) = d := by omega
    exact mem_offsetPrefix.mpr ⟨Finset.mem_Ico.mpr (by omega),
      by simpa only [he] using hd'.2⟩
  · intro hm
    have hm' := mem_offsetPrefix.mp hm
    have hi := Finset.mem_Ico.mp hm'.1
    exact Finset.mem_image.mpr ⟨n-m,
      mem_truncatedOffsets.mpr ⟨Finset.mem_Ico.mpr (by omega),hm'.2⟩,
      by omega⟩

/-- The full reciprocal weight agrees exactly, term for term, with the
original positive-offset sum. This holds even for non-greedy sets. -/
theorem truncatedWeight_eq_weight (n : ℕ) (S : Set ℕ) :
    truncatedWeight n S = weight n (offsetPrefix n S) := by
  classical
  have hinj : Set.InjOn (fun d : ℕ ↦ n-d) (truncatedOffsets n S) := by
    intro x hx y hy he
    have hxi := Finset.mem_Ico.mp (mem_truncatedOffsets.mp hx).1
    have hyi := Finset.mem_Ico.mp (mem_truncatedOffsets.mp hy).1
    change n-x = n-y at he
    omega
  unfold truncatedWeight weight
  rw [← truncatedOffsets_image n S, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro d hd
  have hi := Finset.mem_Ico.mp (mem_truncatedOffsets.mp hd).1
  rw [show n-(n-d) = d by omega]

/-- A proper offset is a positive selected offset whose absolute
translate is not rough at the offset cutoff. -/
def properOffsets (n : ℕ) (S : Set ℕ) : Set ℕ :=
  {d | d ∈ S ∧ ¬ Rough (offsetTranslate n d) d}

theorem offsetPrefix_properOffsets (n : ℕ) (S : Set ℕ) :
    offsetPrefix n (properOffsets n S) = offsetPrefix n S \ roughSet n := by
  classical
  ext m
  by_cases hm : m ∈ Finset.Ico 1 n
  · have hi := Finset.mem_Ico.mp hm
    have ht : offsetTranslate n (n-m) = m := by
      unfold offsetTranslate
      omega
    simp only [mem_offsetPrefix, properOffsets, Set.mem_setOf_eq, hm,
      true_and, Finset.mem_sdiff, roughSet, Finset.mem_filter, ht]
  · simp only [mem_offsetPrefix, hm, false_and, Finset.mem_sdiff]

theorem truncatedProperWeight_eq_properWeight (n : ℕ) (S : Set ℕ) :
    truncatedWeight n (properOffsets n S) = properWeight n (offsetPrefix n S) := by
  rw [truncatedWeight_eq_weight, offsetPrefix_properOffsets, properWeight]

/-- Unbounded proper reciprocal sums in the independently constructed
infinite offset rule, for arbitrarily large inputs in either convention.
This is a limsup result only. -/
theorem canonical_truncatedProper_unbounded (b : Bool) (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, C < truncatedWeight n (properOffsets n (canonicalOffsets b n)) := by
  obtain ⟨n,hn,h⟩ := greedy_proper_unbounded_above b C K
  refine ⟨n,hn,?_⟩
  rw [truncatedProperWeight_eq_properWeight]
  exact h _ (offsetPrefix_greedy (canonicalOffsets_rule b n))

/-- The original full truncated reciprocal sum is unbounded above.
No assertion of pointwise divergence is made. -/
theorem canonical_truncatedFull_unbounded (b : Bool) (C : ℝ) (K : ℕ) :
    ∃ n ≥ K, C < truncatedWeight n (canonicalOffsets b n) := by
  classical
  obtain ⟨n,hn,h⟩ := canonical_truncatedProper_unbounded b C K
  refine ⟨n,hn,lt_of_lt_of_le h ?_⟩
  unfold truncatedWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    have hd' := mem_truncatedOffsets.mp hd
    exact mem_truncatedOffsets.mpr ⟨hd'.1,hd'.2.1⟩
  · intro d _ _
    positivity

end Erdos460
