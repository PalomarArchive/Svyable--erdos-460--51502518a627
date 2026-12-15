import research.PackedChallenge

namespace Erdos460.Packed
open Erdos460.Acquisition
open Classical

/-- The test and the price depend just on n,b,p. No competitor or scan. -/
def Active (n b p : Nat) := Prime p ∧ p ∣ n-b ∧ b+p < scale p.log2

noncomputable def price (n b p : Nat) : Rat :=
  if Active n b p then w (b+p) else 0

noncomputable def pressure (n b : Nat) : Rat := total n (price n b)

noncomputable def loss (n b : Nat) : Rat := max 0 (pressure n b - w b)

noncomputable def charge (n : Nat) (T : Nat → Prop) (b d p : Nat) : Rat :=
  if T d ∧ Short n d ∧ Hits n b d ∧ Active n b p ∧ p ∣ n-d then w d else 0

theorem price_nn (n b p : Nat) : 0 ≤ price n b p := by
  unfold price
  split
  · next h =>
      have := h.1.1
      exact Rat.le_of_lt (wpos (by omega))
  · exact Rat.le_refl

theorem charge_covers {n b : Nat} {T : Nat → Prop} (ht : Packing n T)
    (hb : ¬T b) (d : Nat) : claim n T b d ≤ total n (charge n T b d) := by
  have nn : ∀ p, p < n → 0 ≤ charge n T b d p := by
    intro p _
    unfold charge
    split
    · next h => exact Rat.le_of_lt (wpos (ht.valid d h.1).1)
    · exact Rat.le_refl
  by_cases h : T d ∧ Short n d ∧ Hits n b d
  · obtain ⟨hd,hs,hh⟩ := h
    obtain ⟨hdp,hdn,_⟩ := ht.valid d hd
    obtain ⟨p,k,hp,hpb,hpd,hk,hpos,_⟩ := short_gap hdn hs hh
    have hi := hs p hp hpd
    have hm := Nat.le_mul_of_pos_right p hpos
    have ha : Active n b p := ⟨hp,hpb,by omega⟩
    have hl := Nat.le_of_dvd (by omega : 0 < n-d) hpd
    have hr := one_le (show p < n by omega) nn
    simpa only [charge, claim, points, hd, hs, hh, ha, hpd, and_self, ite_true, or_true]
      using hr
  · have he : claim n T b d = 0 := by
      unfold claim points
      split
      · next e =>
          split
          · next t =>
              rcases e with rfl | hit
              · exact (hb t.1).elim
              · exact (h ⟨t.1,t.2,hit⟩).elim
          · rfl
      · rfl
    rw [he]
    exact nonneg nn

/-- Disjointness of competitor marks is essential here. -/
theorem charge_once {n b : Nat} {T : Nat → Prop} (ht : Packing n T) (p : Nat) :
    total n (fun d => charge n T b d p) ≤ price n b p := by
  by_cases h : ∃ d, T d ∧ Short n d ∧ Hits n b d ∧ Active n b p ∧ p ∣ n-d
  · obtain ⟨d,hd,hs,hh,ha,hpd⟩ := h
    have hp := ha.1.1
    have hlt := (ht.valid d hd).2.1
    rw [single hlt]
    · have hdiv := Nat.dvd_sub ha.2.1 hpd
      have hbd := hh.1
      rw [show n-b-(n-d) = d-b by omega] at hdiv
      have := Nat.le_of_dvd (by omega : 0 < d-b) hdiv
      simp only [charge, price, hd, hs, hh, ha, hpd, and_self, ite_true]
      exact wmono (by omega) (by omega)
    · intro j _ hj
      unfold charge
      split
      · next e =>
          exact (Nat.not_coprime_of_dvd_of_dvd hp e.2.2.2.2 hpd
            (ht.apart j d e.1 hd hj)).elim
      · rfl
  · have he : ∀ d, charge n T b d p = 0 := by
      intro d
      exact ite_eq_right (fun he => h ⟨d,he⟩)
    simp only [he, zeros]
    exact price_nn n b p

theorem load_le_pressure {n b : Nat} {T : Nat → Prop} (ht : Packing n T)
    (hb : ¬T b) : load n T b ≤ pressure n b := by
  have h := mono (n := n) (f := claim n T b)
    (g := fun d => total n (charge n T b d)) fun d _ => charge_covers ht hb d
  rw [swap] at h
  exact Rat.le_trans h (mono fun p _ => charge_once ht p)

theorem loss_nn (n b : Nat) : 0 ≤ loss n b := by
  rw [loss, Rat.max_def]
  split <;> grind

/-- A positive penalty requires at least two distinct active primes. -/
theorem two_primes {n b : Nat} (hb : 0 < b) (hl : 0 < loss n b) :
    ∃ p q, Active n b p ∧ Active n b q ∧ p ≠ q := by
  have h : w b < total n (price n b) := by
    rw [loss, Rat.max_def, pressure] at hl
    split at hl <;> grind
  have hex : ∃ p, p < n ∧ Active n b p := by
    apply Classical.byContradiction
    intro he
    have hz : total n (price n b) = 0 := by
      rw [eqsum (f := price n b) (g := fun _ => 0) (fun p hp => ite_eq_right (fun ha => he ⟨p,hp,ha⟩)),zeros]
    have := wpos hb
    grind
  obtain ⟨p,hp,ha⟩ := hex
  apply Classical.byContradiction
  intro he
  rw [single hp] at h
  · rw [price, ite_eq_left ha] at h
    exact (Rat.not_le.mpr h) (wmono hb (by omega))
  · intro q _ hne
    exact ite_eq_right (fun hq => he ⟨p,q,ha,hq,Ne.symm hne⟩)

/-- The total loss bound may use *any* compatible subset of the open centers. -/
def Cap (n : Nat) (T U : Nat → Prop) (E : Rat) : Prop :=
  ∀ B : Nat → Prop, Packing n B → (∀ b, B b → ¬ T b ∧ U b) →
    total n (fun b => if B b then loss n b else 0) ≤ E

theorem budget_of_cap {n : Nat} {T U : Nat → Prop} {E : Rat}
    (ht : Packing n T) (hc : Cap n T U E) : Budget n T U (loss n) E := by
  refine ⟨?_,hc⟩
  intro b _ hb _
  have h := load_le_pressure ht hb
  rw [loss, Rat.max_def]
  split <;> grind

theorem comparison {n : Nat} {S T U : Nat → Prop} {E : Rat}
    (hs : Greedy n S) (ht : Packing n T) (hu : Closed n T U) (hc : Cap n T U E) :
    total n (bill T) ≤ greedyCost n S + E + 1 :=
  Rat.le_trans (truncate ht)
    (Rat.add_le_add_right.mpr (transfer hs ht hu (budget_of_cap ht hc)))

/-- No scan data in the error term, even for a maximum-weight competitor. -/
theorem universal_comparison {n : Nat} {S T : Nat → Prop}
    (hs : Greedy n S) (ht : Packing n T) :
    total n (bill T) ≤ greedyCost n S + total n (loss n) + 1 := by
  apply comparison (U := fun _ => True) hs ht (fun _ _ _ _ => trivial)
  intro B _ _
  apply mono
  intro b _
  split
  · exact Rat.le_refl
  · exact loss_nn n b

def Target : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n →
    ∃ (T U : Nat → Prop) (E : Rat), Packing n T ∧ Closed n T U ∧ Cap n T U E ∧
      (C : Rat) + E ≤ total n (bill T)

theorem apex : GreedyDivergence ↔ Target := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn
    have hs := selected_greedy n
    refine ⟨positive (selected n), fun _ => False, 0, packed hs, closed_empty hs, ?_, ?_⟩
    · intro B _ ho
      have he : ∀ b, ¬B b := fun b hb => (ho b hb).2
      simp only [he, ite_false, zeros]
      exact Rat.le_refl
    · rw [Rat.add_zero, actual_cost]
      exact hN n hn _ hs
  · intro h C
    obtain ⟨N,hN⟩ := h (C+1)
    refine ⟨N,?_⟩
    intro n hn S hs
    obtain ⟨T,U,E,ht,hu,hc,hx⟩ := hN n hn
    have hi := Rat.le_trans hx (comparison hs ht hu hc)
    rw [Rat.natCast_add] at hi
    change (C : Rat) + 1 + E ≤ _ at hi
    change (C : Rat) ≤ _
    grind

#print axioms load_le_pressure
#print axioms two_primes
#print axioms comparison
#print axioms universal_comparison
#print axioms apex
end Erdos460.Packed
