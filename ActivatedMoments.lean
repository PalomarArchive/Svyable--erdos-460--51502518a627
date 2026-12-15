module
public import ConsolidatedSieve

@[expose] public section
open scoped BigOperators
namespace Erdos460.ActivatedMoments
open Erdos460.SieveCounts Erdos460.UnequalCutoff Erdos460.ConsolidatedSieve

/-- A single activated event, defined by the existing exact pair count
with the second test disabled. -/
def event (Q : Finset ℕ) (d : ℕ) (A : ℕ → Bool) : Finset (Q → ℕ) :=
  jointAssignments Q d d A (fun _ => false)

theorem allowed_single_subset (q d : ℕ) (a : Bool) :
    allowed q d d a false ⊆ Finset.range q := by
  intro x hx
  cases a <;> simp [allowed, oneAllowed, Finset.mem_erase] at hx ⊢ <;> tauto

theorem event_subset (Q : Finset ℕ) (d : ℕ) (A : ℕ → Bool) :
    event Q d A ⊆ assignments Q := by
  intro x hx
  change x ∈ Fintype.piFinset (fun q : Q => allowed q.val d d (A q.val) false) at hx
  apply Fintype.mem_piFinset.mpr
  intro q
  exact allowed_single_subset q.val d (A q.val) (Fintype.mem_piFinset.mp hx q)

/-- Activation flags may differ at every offset and every modulus. -/
theorem allowed_inter (q d e : ℕ) (a b : Bool) :
    allowed q d e a b = allowed q d d a false ∩ allowed q e e b false := by
  ext x
  cases a <;> cases b <;>
    simp [allowed, oneAllowed, twoAllowed, Finset.mem_erase]
  all_goals tauto

theorem joint_eq_inter (Q : Finset ℕ) (d e : ℕ) (A B : ℕ → Bool) :
    jointAssignments Q d e A B = event Q d A ∩ event Q e B := by
  ext x
  simp only [event, jointAssignments, Finset.mem_inter, Fintype.mem_piFinset]
  constructor
  · intro h
    constructor
    · intro q
      have hx := h q
      rw [allowed_inter] at hx
      exact (Finset.mem_inter.mp hx).1
    · intro q
      have hx := h q
      rw [allowed_inter] at hx
      exact (Finset.mem_inter.mp hx).2
  · rintro ⟨hd, he⟩ q
    rw [allowed_inter]
    exact Finset.mem_inter.mpr ⟨hd q, he q⟩

theorem filter_event (Q : Finset ℕ) (d : ℕ) (A : ℕ → Bool) :
    (assignments Q).filter (fun x => x ∈ event Q d A) = event Q d A := by
  classical
  ext x
  exact Finset.mem_filter.trans
    ⟨fun h => h.2, fun h => ⟨event_subset Q d A h, h⟩⟩

theorem filter_pair (Q : Finset ℕ) (d e : ℕ) (A B : ℕ → Bool) :
    (assignments Q).filter (fun x => x ∈ event Q d A ∧ x ∈ event Q e B) =
      jointAssignments Q d e A B := by
  classical
  rw [joint_eq_inter]
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h => h.2, fun h => ⟨event_subset Q d A h.1, h⟩⟩

theorem normalized_event (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q)
    (d : ℕ) (A : ℕ → Bool) :
    ((event Q d A).card : ℝ) / ((assignments Q).card : ℝ) =
      ∏ q ∈ Q, single q (A q) := by
  unfold event
  rw [normalized_jointAssignments Q hQ d d A (fun _ => false)]
  have he : (∏ q : Q, joint q.val d d (A q.val) false) =
      ∏ q ∈ Q, joint q d d (A q) false :=
    Finset.prod_coe_sort Q (fun q => joint q d d (A q) false)
  rw [he]
  apply Finset.prod_congr rfl
  intro q _
  cases A q <;> simp [joint, single]

/-- The diagonal counts the event once, not the square of its probability. -/
theorem diagonal_count (Q : Finset ℕ) (d : ℕ) (A : ℕ → Bool) :
    jointAssignments Q d d A A = event Q d A := by
  rw [joint_eq_inter]
  simp

noncomputable def survivorWeight (Q D : Finset ℕ) (w : ℕ → ℝ)
    (A : ℕ → ℕ → Bool) (x : Q → ℕ) : ℝ := by
  classical
  exact ∑ d ∈ D, if x ∈ event Q d (A d) then w d else 0

/-- Exact first moment for arbitrary activation and finite offsets. -/
theorem sum_survivorWeight (Q D : Finset ℕ) (w : ℕ → ℝ)
    (A : ℕ → ℕ → Bool) :
    (∑ x ∈ assignments Q, survivorWeight Q D w A x) =
      ∑ d ∈ D, (event Q d (A d)).card * w d := by
  classical
  unfold survivorWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, filter_event]
  simp [nsmul_eq_mul]

/-- Exact second moment, including the diagonal and both orientations.
No probabilistic independence hypothesis is used. -/
theorem sum_survivorWeight_sq (Q D : Finset ℕ) (w : ℕ → ℝ)
    (A : ℕ → ℕ → Bool) :
    (∑ x ∈ assignments Q, survivorWeight Q D w A x ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, (jointAssignments Q d e (A d) (A e)).card * (w d * w e) := by
  classical
  calc
    (∑ x ∈ assignments Q, survivorWeight Q D w A x ^ 2) =
        ∑ x ∈ assignments Q, ∑ d ∈ D, ∑ e ∈ D,
          (if x ∈ event Q d (A d) then w d else 0) *
          (if x ∈ event Q e (A e) then w e else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold survivorWeight
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      calc
        (∑ x ∈ assignments Q,
          (if x ∈ event Q d (A d) then w d else 0) *
          (if x ∈ event Q e (A e) then w e else 0)) =
            ∑ x ∈ assignments Q,
              if x ∈ event Q d (A d) ∧ x ∈ event Q e (A e)
              then w d * w e else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hd : x ∈ event Q d (A d) <;>
            by_cases he : x ∈ event Q e (A e) <;> simp [hd, he]
        _ = _ := by
          rw [← Finset.sum_filter, filter_pair]
          simp [nsmul_eq_mul]

theorem normalized_first_moment (Q D : Finset ℕ)
    (hQ : ∀ q ∈ Q, 2 ≤ q) (w : ℕ → ℝ) (A : ℕ → ℕ → Bool) :
    (∑ x ∈ assignments Q, survivorWeight Q D w A x) /
        ((assignments Q).card : ℝ) = ∑ d ∈ D, meanWeight Q w A d := by
  rw [sum_survivorWeight, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  unfold meanWeight
  rw [← normalized_event Q hQ d (A d)]
  ring

theorem normalized_diagonal (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 2 ≤ q) (w : ℕ → ℝ) (A : ℕ → ℕ → Bool) (d : ℕ) :
    (jointAssignments Q d d (A d) (A d)).card * (w d * w d) /
      ((assignments Q).card : ℝ) = w d * meanWeight Q w A d := by
  rw [diagonal_count]
  unfold meanWeight
  rw [← normalized_event Q hQ d (A d)]
  ring

end Erdos460.ActivatedMoments

#print axioms Erdos460.ActivatedMoments.allowed_single_subset
#print axioms Erdos460.ActivatedMoments.event_subset
#print axioms Erdos460.ActivatedMoments.allowed_inter
#print axioms Erdos460.ActivatedMoments.joint_eq_inter
#print axioms Erdos460.ActivatedMoments.filter_event
#print axioms Erdos460.ActivatedMoments.filter_pair
#print axioms Erdos460.ActivatedMoments.normalized_event
#print axioms Erdos460.ActivatedMoments.diagonal_count
#print axioms Erdos460.ActivatedMoments.sum_survivorWeight
#print axioms Erdos460.ActivatedMoments.sum_survivorWeight_sq
#print axioms Erdos460.ActivatedMoments.normalized_first_moment
#print axioms Erdos460.ActivatedMoments.normalized_diagonal
