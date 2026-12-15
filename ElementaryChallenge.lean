module
public import Mathlib

@[expose] public section
open scoped BigOperators
open Filter
namespace Erdos460

/-! Independent statement-only challenge. The intentionally admitted
statements below are never imported by any solution module. -/

def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

noncomputable def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)

def offsetTranslate (n d : ℕ) : ℕ := (n-d)+(d-n)

def InfiniteOffsetRule (b : Bool) (n : ℕ) (S : Set ℕ) : Prop :=
  0 ∉ S ∧ ∀ d : ℕ, 0 < d →
    (d ∈ S ↔ (b = true → Nat.Coprime (offsetTranslate n d) n) ∧
      ∀ e : ℕ, e < d → e ∈ S →
        Nat.Coprime (offsetTranslate n d) (offsetTranslate n e))

noncomputable def truncatedOffsets (n : ℕ) (S : Set ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (fun d ↦ d ∈ S)

noncomputable def truncatedWeight (n : ℕ) (S : Set ℕ) : ℝ :=
  ∑ d ∈ truncatedOffsets n S, 1/(d:ℝ)

def properOffsets (n : ℕ) (S : Set ℕ) : Set ℕ :=
  {d | d ∈ S ∧ ¬ Rough (offsetTranslate n d) d}

def shift (b : Bool) : ℕ := if b then 2 else 0

theorem infiniteOffsetRule_exists_unique (b : Bool) (n : ℕ) :
    ∃! S : Set ℕ, InfiniteOffsetRule b n S := by
  sorry

namespace ElementaryMean

theorem proper_mean_42 (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) :
    (∑ n ∈ Finset.Icc 1 N, properWeight n (A n)) ≤ 42*(N:ℝ) := by
  sorry

end ElementaryMean

namespace ElementaryConsequences

theorem proper_dyadic_84 (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (m : ℕ) (hm : 0 < m) :
    ∃ n ∈ Finset.Ioc m (2*m), properWeight n (A n) ≤ 84 := by
  sorry

theorem proper_exception_count_42 (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n, Admissible n (A n)) (T : ℝ) (hT : 0 < T) :
    (((Finset.Icc 1 N).filter (fun n ↦ T < properWeight n (A n))).card:ℝ)
      ≤ 42*(N:ℝ)/T := by
  sorry

theorem proper_large_count (b : Bool) (H : ℝ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (A : ℕ → Finset ℕ),
      (∀ n, Greedy b n (A n)) → ∀ N : ℕ,
      (N-shift b)/M ≤
        ((Finset.Icc 1 N).filter (fun n ↦ H < properWeight n (A n))).card := by
  sorry

theorem offset_family_proper_mean_42 (b : Bool) (S : ℕ → Set ℕ)
    (hS : ∀ n, InfiniteOffsetRule b n (S n)) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, truncatedWeight n (properOffsets n (S n)))
      ≤ 42*(N:ℝ) := by
  sorry

theorem offset_family_proper_oscillation_84 (b : Bool) (S : ℕ → Set ℕ)
    (hS : ∀ n, InfiniteOffsetRule b n (S n)) (H : ℝ) (K : ℕ) :
    (∃ n ≥ K, truncatedWeight n (properOffsets n (S n)) ≤ 84) ∧
    (∃ n ≥ K, H < truncatedWeight n (properOffsets n (S n))) := by
  sorry

theorem offset_family_proper_not_tendsto (b : Bool) (S : ℕ → Set ℕ)
    (hS : ∀ n, InfiniteOffsetRule b n (S n)) :
    ¬ Tendsto (fun n ↦ truncatedWeight n (properOffsets n (S n))) atTop atTop := by
  sorry

end ElementaryConsequences
end Erdos460
