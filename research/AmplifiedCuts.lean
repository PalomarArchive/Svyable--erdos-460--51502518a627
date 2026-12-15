
import research.LateHall

/-! Exact layer-cake amplification of simultaneous owner cuts.
Every row pays only for its largest incident tag height, not their sum. -/
namespace Erdos460.Packed.Reuse.Cut
open Erdos460.Acquisition
open Classical

variable {n B : Nat} {S T U : SetN}

def level (A : SetN) (f : Nat → Nat) (i : Nat) : SetN :=
  fun a => A a ∧ i < f a

theorem layer_potential (n H : Nat) (c : Weight) (A : SetN) (f : Nat → Nat)
    (hf : ∀ a, a < n → A a → f a ≤ H) :
    total H (fun i => pay n c (level A f i)) =
      pay n (fun a => (f a : Rat)*c a) A := by
  unfold pay
  rw [swap]
  apply eqsum
  intro a ha
  by_cases h : A a
  · simp only [level,h,true_and,ite_true]
    exact prefix_sum H (f a) (hf a ha h) _
  · simp [level,h]

/-- Amplify arbitrary owner potentials; the row capacity is paid once. -/
theorem amplified_cut (h : Joint n B S T U) (A : SetN)
    (ha : sub A (owners n S U)) (f K : Nat → Nat) (H : Nat)
    (hf : ∀ a, a<n → A a → f a≤H)
    (hK : ∀ d, d<n → touched n S U A d → K d≤H)
    (he : ∀ a d, A a → U d → edge n S a d → f a≤K d) :
    pay n (fun a => (f a:Rat)*price n B S a) A ≤
      pay n (fun d => (K d:Rat)*w d) (touched n S U A) := by
  have hl := mono (n := H) (fun i _ => h.groups (level A f i)
    (fun a hi => ha a hi.1))
  rw [layer_potential n H _ _ _ hf] at hl
  apply Rat.le_trans hl
  unfold mass pay
  rw [swap]
  apply mono
  intro d hd
  by_cases ht : touched n S U A d
  · rw [ite_eq_left ht]
    have hb := mono (n := H) (f := fun i => bill (touched n S U (level A f i)) d)
      (g := fun i => if i<K d then w d else 0) (by
        intro i _
        by_cases h' : touched n S U (level A f i) d
        · obtain ⟨hu,a,⟨haa,haf⟩,hedge⟩ := h'
          have hk := he a d haa hu hedge
          rw [bill,ite_eq_left (show touched n S U (level A f i) d from
            ⟨hu,a,⟨haa,haf⟩,hedge⟩),ite_eq_left (by omega : i<K d)]
          exact Rat.le_refl
        · rw [bill,ite_eq_right h']
          split
          · exact wn _
          · exact Rat.le_refl)
    rw [prefix_sum H (K d) (hK d hd ht)] at hb
    exact hb
  · have hz : ∀ i, ¬ touched n S U (level A f i) d := by
      rintro i ⟨hu,a,ha',he'⟩
      exact ht ⟨hu,a,ha'.1,he'⟩
    simp only [bill,hz,ht,ite_false,zeros]
    exact Rat.le_refl

/-- The maximum potential on actual incident owners below n. -/
noncomputable def maxTag (P : SetN) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => max (maxTag P f n) (if P n then f n else 0)

theorem maxTag_bound (P : SetN) (f : Nat → Nat) (n H : Nat)
    (h : ∀ a, a<n → P a → f a≤H) : maxTag P f n≤H := by
  induction n with
  | zero => simp [maxTag]
  | succ n ih =>
    rw [maxTag]
    apply Nat.max_le.mpr
    refine ⟨ih (fun a ha => h a (by omega)),?_⟩
    split
    · next hp => exact h n (by omega) hp
    · omega

theorem maxTag_ge (P : SetN) (f : Nat → Nat) (n a : Nat)
    (ha : a<n) (hp : P a) : f a≤maxTag P f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxTag]
    by_cases e : a=n
    · subst a
      rw [ite_eq_left hp]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem maxTag_witness (P : SetN) (f : Nat → Nat) (n i : Nat)
    (hi : i<maxTag P f n) : ∃ a<n, P a ∧ i<f a := by
  induction n with
  | zero => simp [maxTag] at hi
  | succ n ih =>
    rw [maxTag] at hi
    by_cases h : i<maxTag P f n
    · obtain ⟨a,ha,hp,hf⟩ := ih h
      exact ⟨a,by omega,hp,hf⟩
    · have h' : i<(if P n then f n else 0) := by omega
      split at h'
      · next hp => exact ⟨n,by omega,hp,h'⟩
      · omega

noncomputable def rowTag (n : Nat) (S A : SetN) (f : Nat → Nat) (d : Nat) : Nat :=
  maxTag (fun a => A a ∧ edge n S a d) f n

/-- Exact per-row multiplicity: all levels see the same actual history. -/
theorem row_layers (A : SetN) (f : Nat → Nat) {d i : Nat} (hd : d<n) :
    touched n S U (level A f i) d ↔ U d ∧ i<rowTag n S A f d := by
  constructor
  · rintro ⟨hu,a,⟨ha,hf⟩,he⟩
    have han : a<n := by have := he.2.1; omega
    exact ⟨hu,Nat.lt_of_lt_of_le hf (maxTag_ge _ _ _ _ han ⟨ha,he⟩)⟩
  · rintro ⟨hu,hi⟩
    obtain ⟨a,_,⟨ha,he⟩,hf⟩ := maxTag_witness _ _ _ _ hi
    exact ⟨hu,a,⟨ha,hf⟩,he⟩

/-- The exact maximum-height dual, not a union-bound relaxation. -/
theorem exact_amplification (h : Joint n B S T U) (A : SetN)
    (ha : sub A (owners n S U)) (f : Nat → Nat) (H : Nat)
    (hf : ∀ a, a<n → A a → f a≤H) :
    pay n (fun a => (f a:Rat)*price n B S a) A ≤
      pay n (fun d => (rowTag n S A f d:Rat)*w d) U := by
  have hl := mono (n := H) (fun i _ => h.groups (level A f i)
    (fun a hi => ha a hi.1))
  rw [layer_potential n H _ _ _ hf] at hl
  apply Rat.le_trans hl
  unfold mass pay
  rw [swap]
  apply mono
  intro d hd
  by_cases hu : U d
  · rw [ite_eq_left hu]
    have heq : total H (fun i => bill (touched n S U (level A f i)) d) =
        total H (fun i => if i<rowTag n S A f d then w d else 0) := by
      apply eqsum
      intro i _
      rw [bill,row_layers (S := S) (U := U) A f hd]
      simp [hu]
    have htag : rowTag n S A f d≤H :=
      maxTag_bound (fun a => A a ∧ edge n S a d) f n H (fun a ha h' => hf a ha h'.1)
    rw [heq,prefix_sum H _ htag]
    exact Rat.le_refl
  · have hz : ∀ i, ¬touched n S U (level A f i) d := fun i h' => hu h'.1
    simp only [bill,hz,hu,ite_false,zeros]
    exact Rat.le_refl

/-- Chronological improvement: replace each row's former unit capacity by
the largest actual owner offset divided by that row's offset. -/
theorem actual_owner_height (h : Joint n B S T U) (A : SetN)
    (ha : sub A (owners n S U)) :
    pay n (fun a => (a:Rat)*price n B S a) A ≤
      pay n (fun d => (rowTag n S A id d:Rat)*w d) U :=
  exact_amplification h A ha id n (by intro a han _; exact Nat.le_of_lt han)

theorem owner_height_cap (A : SetN) (d : Nat) :
    rowTag n S A id d ≤ d-1 := by
  apply maxTag_bound
  intro a _ h
  have := h.2.2.1
  change a≤d-1
  omega

#print axioms layer_potential
#print axioms amplified_cut
#print axioms row_layers
#print axioms exact_amplification
#print axioms actual_owner_height
#print axioms owner_height_cap

end Erdos460.Packed.Reuse.Cut
