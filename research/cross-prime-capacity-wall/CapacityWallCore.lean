/- Arithmetic core for the cross-prime capacity wall.
   This file formalizes only finite incidence arithmetic: demand versus
   per-blocker capacity, sharpness of rectangular reuse, and the
   boundary at which within-target distinctness can fail.
   It does not formalize the greedy scan, any sieve estimate, or
   Erdos 460 itself. -/
namespace CrossPrimeCapacityWall460

/-- If `s * g` demanded slots are all assigned to blockers, and the
    total assigned slots are at most `c * q` (`c` slots per blocker,
    `q` blockers), then demand is at most capacity. -/
theorem demand_le_capacity {s g t c q : Nat}
    (h1 : s * g ≤ t) (h2 : t ≤ c * q) :
    s * g ≤ c * q :=
  Nat.le_trans h1 h2

/-- Contrapositive threshold: capacity strictly below demand cannot
    cover all demanded slots. -/
theorem capacity_below_demand {s g c q : Nat}
    (h : c * q < s * g) :
    ¬ s * g ≤ c * q := by
  omega

/-- Rectangular reuse is sharp: `g` targets each using the same `s`
    blockers need per-blocker capacity exactly `g`; capacity `g - 1`
    per blocker is insufficient, although blockers are distinct
    within each target. -/
theorem rectangular_capacity_sharp {s g : Nat}
    (hs : 0 < s) (hg : 0 < g) :
    s * g ≤ g * s ∧ (g - 1) * s < s * g := by
  constructor
  · rw [Nat.mul_comm s g]
    exact Nat.le_refl _
  · have h : (g - 1) * s + s = g * s := by
      cases g with
      | zero => omega
      | succ g' =>
        simp [Nat.succ_mul]
    rw [Nat.mul_comm s g]
    omega

/-- An explicit rectangular assignment: blocker labels are distinct
    within every target, yet the same label is reused by every target.
    Within-target distinctness therefore gives no global injection. -/
theorem rectangular_assignment (s _g : Nat) :
    ∃ f : Nat → Nat → Nat,
      (∀ p j, j < s → f p j < s) ∧
      (∀ p j1 j2, j1 < s → j2 < s → f p j1 = f p j2 → j1 = j2) ∧
      (∀ p1 p2 j, f p1 j = f p2 j) := by
  refine ⟨fun _ j => j, ?_, ?_, ?_⟩
  · intro p j hj
    exact hj
  · intro p j1 j2 _ _ h
    exact h
  · intro p1 p2 j
    rfl

/-- Boundary control: a blocker `q ≤ J` can divide two cofactors in
    the same length-`J` slot window (here `q = 3`, slots `0` and `3`,
    cofactor base `12`). The hypothesis `J < q` in the distinct-slot
    lemma of PR #136 is therefore necessary. -/
theorem small_blocker_repeats :
    3 ∣ (12 - 0) ∧ 3 ∣ (12 - 3) ∧ 3 ≤ 5 := by
  decide

/-- Positive control at the sharp threshold: capacity exactly equal
    to demand covers, one unit below does not. -/
theorem threshold_control :
    7 * 11 ≤ 11 * 7 ∧ ¬ 7 * 11 ≤ 10 * 7 := by
  decide

#print axioms demand_le_capacity
#print axioms capacity_below_demand
#print axioms rectangular_capacity_sharp
#print axioms rectangular_assignment
#print axioms small_blocker_repeats
#print axioms threshold_control

end CrossPrimeCapacityWall460
