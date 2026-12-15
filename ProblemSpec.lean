module
public import Finite

@[expose] public section

open scoped BigOperators
namespace Erdos460.ProblemSpec

/-- The forced contribution is independent of the initial-zero convention
and of the choice of a greedy set. -/
noncomputable def forcedWeight (n : ℕ) : ℝ :=
  weight n (roughSet n)

/-- A pointwise eventual lower bound, not an average or an almost-all
statement. Quantification over all valid greedy sets avoids introducing
an arbitrary choice function. Greedy existence and uniqueness are in Finite. -/
def Diverges (b : Bool) (f : ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ C : ℝ, ∃ K : ℕ, ∀ n ≥ K, ∀ A : Finset ℕ,
    Greedy b n A → C < f n A

/-- Exact logical negation of divergence: arbitrarily late bounded inputs. -/
def BoundedSubsequence (b : Bool) (f : ℕ → Finset ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, ∃ A : Finset ℕ,
    Greedy b n A ∧ f n A ≤ C

/-- Full finite truncated question, separately for each convention. -/
def FullDiverges (b : Bool) : Prop := Diverges b weight

/-- The forced-rough question, stronger than full divergence. -/
def RoughDiverges (b : Bool) : Prop :=
  Diverges b (fun n _ => forcedWeight n)

/-- The proper-only subsidiary question. Not the full question. -/
def ProperDiverges (b : Bool) : Prop := Diverges b properWeight

/-- A single arbitrarily late input must bound BOTH contributions.
Separate subsequences are not enough. -/
def JointBoundedSubsequence (b : Bool) : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, ∃ A : Finset ℕ,
    Greedy b n A ∧ forcedWeight n ≤ C ∧ properWeight n A ≤ C

theorem not_diverges_iff_bounded (b : Bool) (f : ℕ → Finset ℕ → ℝ) :
    ¬ Diverges b f ↔ BoundedSubsequence b f := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro C
    by_contra hK
    apply hn
    refine ⟨C, ?_⟩
    intro K
    by_contra hlate
    apply hK
    refine ⟨K, ?_⟩
    intro n hnK A hG
    by_contra hle
    exact hlate ⟨n, hnK, A, hG, le_of_not_gt hle⟩
  · rintro ⟨C, hC⟩ h
    obtain ⟨K, hK⟩ := h C
    obtain ⟨n, hn, A, hG, hle⟩ := hC K
    exact (not_lt_of_ge hle) (hK n hn A hG)

theorem weight_nonneg (n : ℕ) (A : Finset ℕ) : 0 ≤ weight n A := by
  unfold weight
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem full_split {b : Bool} {n : ℕ} {A : Finset ℕ} (hG : Greedy b n A) :
    weight n A = forcedWeight n + properWeight n A := by
  classical
  have h : properWeight n A + weight n (roughSet n) = weight n A := by
    unfold properWeight weight
    exact Finset.sum_sdiff (rough_forced hG)
  unfold forcedWeight
  linarith

theorem full_yes_of_rough_yes (b : Bool) :
    RoughDiverges b → FullDiverges b := by
  intro h C
  obtain ⟨K,hK⟩ := h C
  refine ⟨K,?_⟩
  intro n hn A hG
  have hr := hK n hn A hG
  have hp : 0 ≤ properWeight n A := weight_nonneg n _
  rw [full_split hG]
  linarith

theorem full_yes_of_proper_yes (b : Bool) :
    ProperDiverges b → FullDiverges b := by
  intro h C
  obtain ⟨K,hK⟩ := h C
  refine ⟨K,?_⟩
  intro n hn A hG
  have hp := hK n hn A hG
  have hr : 0 ≤ forcedWeight n := weight_nonneg n _
  rw [full_split hG]
  linarith

/-- Necessary and sufficient certificate for a negative full answer. -/
theorem full_no_iff_joint_bound (b : Bool) :
    ¬ FullDiverges b ↔ JointBoundedSubsequence b := by
  change (¬ Diverges b weight) ↔ JointBoundedSubsequence b
  rw [not_diverges_iff_bounded]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,?_⟩
    intro K
    obtain ⟨n,hn,A,hG,hW⟩ := hC K
    have hr : 0 ≤ forcedWeight n := weight_nonneg n _
    have hp : 0 ≤ properWeight n A := weight_nonneg n _
    have hs := full_split hG
    exact ⟨n,hn,A,hG,by linarith,by linarith⟩
  · rintro ⟨C,hC⟩
    refine ⟨2*C,?_⟩
    intro K
    obtain ⟨n,hn,A,hG,hr,hp⟩ := hC K
    have hs := full_split hG
    exact ⟨n,hn,A,hG,by linarith⟩

/-- Direct offset definition, equivalent to the translated greedy rule:
only earlier positive offsets are tested, and the zero convention is
explicit. No asymptotic or probability input. -/
theorem offset_selected_iff {b : Bool} {n d : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hd : 0 < d) (hdn : d < n) :
    n-d ∈ A ↔ (b = true → Nat.Coprime (n-d) n) ∧
      (∀ e : ℕ, 0 < e → e < d → n-e ∈ A →
        Nat.Coprime (n-d) (n-e)) := by
  rw [greedy_mem_iff hG]
  have hi : n-d ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  simp only [hi,true_and]
  constructor
  · rintro ⟨hz,hprev⟩
    refine ⟨hz,?_⟩
    intro e he hed hmem
    exact hprev (n-e) hmem (by omega)
  · rintro ⟨hz,hprev⟩
    refine ⟨hz,?_⟩
    intro t ht hlt
    have hti := Finset.mem_Ico.mp (hG.1.1 ht)
    have he : n-(n-t) = t := by omega
    have hmem : n-(n-t) ∈ A := by rw [he]; exact ht
    have hh := hprev (n-t) (by omega) (by omega) hmem
    simpa only [he] using hh

end Erdos460.ProblemSpec

#print axioms Erdos460.ProblemSpec.not_diverges_iff_bounded
#print axioms Erdos460.ProblemSpec.weight_nonneg
#print axioms Erdos460.ProblemSpec.full_split
#print axioms Erdos460.ProblemSpec.full_yes_of_rough_yes
#print axioms Erdos460.ProblemSpec.full_yes_of_proper_yes
#print axioms Erdos460.ProblemSpec.full_no_iff_joint_bound
#print axioms Erdos460.ProblemSpec.offset_selected_iff
