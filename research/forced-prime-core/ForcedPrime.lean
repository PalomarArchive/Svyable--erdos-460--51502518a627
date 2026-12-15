import Init

/-! Exact finite cover reduction for prime-charge excess. Rows partition
prime identifiers by actual owner in the intended application.
Natural weights represent finite rational weights after common scaling.
No asymptotic assertion or greedy-to-incidence transport is claimed. -/
namespace Erdos460ForcedPrime

def Covers (hard : List (List Nat)) (S : List Nat) : Prop :=
  ∀ d ∈ hard, ∃ p ∈ d, p ∈ S

def forced : List (List Nat) → List Nat
  | [] => []
  | [p] :: ds => p :: forced ds
  | _ :: ds => forced ds

theorem mem_forced_iff (hard : List (List Nat)) (p : Nat) :
    p ∈ forced hard ↔ [p] ∈ hard := by
  induction hard with
  | nil => simp [forced]
  | cons d ds ih =>
    cases d with
    | nil => simp [forced, ih]
    | cons a t =>
      cases t with
      | nil => simp [forced, ih]
      | cons b u => simp [forced, ih]

theorem forced_subset {hard : List (List Nat)} {S : List Nat}
    (hS : Covers hard S) : forced hard ⊆ S := by
  intro p hp
  obtain ⟨q, hq, hqS⟩ := hS [p] ((mem_forced_iff hard p).mp hp)
  have he : q = p := by simpa using hq
  simpa [he] using hqS

def hit (S d : List Nat) : Bool := d.any fun p => decide (p ∈ S)

theorem hit_iff (S d : List Nat) :
    hit S d = true ↔ ∃ p ∈ d, p ∈ S := by
  simp [hit, List.any_eq_true]

def residual (hard : List (List Nat)) (M : List Nat) : List (List Nat) :=
  hard.filter fun d => !(hit M d)

def pool (hard : List (List Nat)) (M : List Nat) : List Nat :=
  (residual hard M).flatten

theorem residual_cover_iff (hard : List (List Nat)) (M R : List Nat) :
    Covers hard (M ++ R) ↔ Covers (residual hard M) R := by
  constructor
  · intro h d hd
    have hd' := List.mem_filter.mp hd
    have hmiss : hit M d = false := by simpa using hd'.2
    obtain ⟨p, hp, hpr⟩ := h d hd'.1
    rcases List.mem_append.mp hpr with hpm | hpr
    · have ht := (hit_iff M d).mpr ⟨p, hp, hpm⟩
      simp [hmiss] at ht
    · exact ⟨p, hp, hpr⟩
  · intro h d hd
    by_cases ht : hit M d = true
    · obtain ⟨p, hp, hm⟩ := (hit_iff M d).mp ht
      exact ⟨p, hp, List.mem_append_left _ hm⟩
    · have hd' : d ∈ residual hard M := by
        apply List.mem_filter.mpr
        exact ⟨hd, by simp [ht]⟩
      obtain ⟨p, hp, hr⟩ := h d hd'
      exact ⟨p, hp, List.mem_append_right _ hr⟩

theorem pool_covers {hard : List (List Nat)} (M : List Nat)
    (hne : ∀ d ∈ hard, d ≠ []) : Covers hard (M ++ pool hard M) := by
  apply (residual_cover_iff hard M (pool hard M)).mpr
  intro d hd
  have hn := hne d (List.mem_filter.mp hd).1
  cases d with
  | nil => exact False.elim (hn rfl)
  | cons p t =>
    refine ⟨p, by simp, ?_⟩
    exact List.mem_flatten.mpr ⟨p :: t, hd, by simp⟩

def rowMass (w : Nat → Nat) (S : List Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => (if p ∈ S then w p else 0) + rowMass w S ps

theorem rowMass_mono (w : Nat → Nat) {S T : List Nat}
    (hsub : S ⊆ T) (row : List Nat) :
    rowMass w S row ≤ rowMass w T row := by
  induction row with
  | nil => simp [rowMass]
  | cons p ps ih =>
    by_cases hs : p ∈ S
    · have ht := hsub hs
      simp [rowMass, hs, ht, ih]
    · by_cases ht : p ∈ T
      · simp only [rowMass, hs, ht, ite_false, ite_true, Nat.zero_add]
        omega
      · simpa [rowMass, hs, ht] using ih

theorem rowMass_union_le (w : Nat → Nat) (M R row : List Nat) :
    rowMass w (M ++ R) row ≤ rowMass w M row + rowMass w R row := by
  induction row with
  | nil => simp [rowMass]
  | cons p ps ih =>
    by_cases hm : p ∈ M <;> by_cases hr : p ∈ R <;>
      simp only [rowMass, List.mem_append, hm, hr, true_or, false_or,
        ite_true, ite_false, Nat.zero_add] <;> omega

/-- Each row consists of (owner budget, list of its prime identifiers). -/
def cost (w : Nat → Nat) (S : List Nat) : List (Nat × List Nat) → Nat
  | [] => 0
  | (cap, row) :: rows => (rowMass w S row - cap) + cost w S rows

def totalMass (w : Nat → Nat) (S : List Nat) : List (Nat × List Nat) → Nat
  | [] => 0
  | (_, row) :: rows => rowMass w S row + totalMass w S rows

theorem cost_mono (w : Nat → Nat) {S T : List Nat}
    (hsub : S ⊆ T) (rows : List (Nat × List Nat)) :
    cost w S rows ≤ cost w T rows := by
  induction rows with
  | nil => simp [cost]
  | cons r rows ih =>
    obtain ⟨cap, row⟩ := r
    have hm := rowMass_mono w hsub row
    simp only [cost]
    omega

theorem cost_union_le (w : Nat → Nat) (M R : List Nat)
    (rows : List (Nat × List Nat)) :
    cost w (M ++ R) rows ≤ cost w M rows + totalMass w R rows := by
  induction rows with
  | nil => simp [cost, totalMass]
  | cons r rows ih =>
    obtain ⟨cap, row⟩ := r
    have hm := rowMass_union_le w M R row
    simp only [cost, totalMass]
    omega

/-- Forced singleton lower bound, explicit residual-pool upper cover. -/
theorem forced_squeeze (hard : List (List Nat)) (w : Nat → Nat)
    (rows : List (Nat × List Nat)) (S : List Nat)
    (hS : Covers hard S) (hne : ∀ d ∈ hard, d ≠ []) :
    Covers hard (forced hard ++ pool hard (forced hard)) ∧
    cost w (forced hard) rows ≤ cost w S rows ∧
    cost w (forced hard ++ pool hard (forced hard)) rows ≤
      cost w (forced hard) rows + totalMass w (pool hard (forced hard)) rows :=
  ⟨pool_covers (forced hard) hne, cost_mono w (forced_subset hS) rows,
    cost_union_le w (forced hard) (pool hard (forced hard)) rows⟩

/-- If singleton primes already cover, there is no optimization freedom
in the minimum excess. Extra primes can only increase it. -/
theorem forced_optimal (hard : List (List Nat)) (w : Nat → Nat)
    (rows : List (Nat × List Nat)) (hM : Covers hard (forced hard)) :
    ∃ M : List Nat, Covers hard M ∧
      ∀ S : List Nat, Covers hard S → cost w M rows ≤ cost w S rows :=
  ⟨forced hard, hM, fun _ hS => cost_mono w (forced_subset hS) rows⟩

/-- Residual prime pool is disjoint from the already selected prime list. -/
theorem pool_disjoint (hard : List (List Nat)) (M : List Nat) :
    ∀ p ∈ M, p ∉ pool hard M := by
  intro p hp hpool
  obtain ⟨d, hd, hpd⟩ := List.mem_flatten.mp hpool
  have hmiss : hit M d = false := by
    have hh := (List.mem_filter.mp hd).2
    simpa using hh
  have hh := (hit_iff M d).mpr ⟨p, hpd, hp⟩
  simp [hmiss] at hh

theorem rowMass_union_eq (w : Nat → Nat) (M R row : List Nat)
    (hd : ∀ p ∈ M, p ∉ R) :
    rowMass w (M ++ R) row = rowMass w M row + rowMass w R row := by
  induction row with
  | nil => simp [rowMass]
  | cons p ps ih =>
    by_cases hm : p ∈ M
    · have hr := hd p hm
      simp only [rowMass, List.mem_append, hm, hr, true_or,
        ite_true, ite_false, Nat.zero_add]
      omega
    · by_cases hr : p ∈ R <;>
        simp only [rowMass, List.mem_append, hm, hr, false_or,
          ite_true, ite_false, Nat.zero_add] <;> omega

/-- Residual mass is charged only after spending the owner's unused budget. -/
def headroomCharge (w : Nat → Nat) (M R : List Nat) :
    List (Nat × List Nat) → Nat
  | [] => 0
  | (cap, row) :: rows =>
      (rowMass w R row - (cap - rowMass w M row)) +
        headroomCharge w M R rows

theorem cost_union_headroom (w : Nat → Nat) (M R : List Nat)
    (rows : List (Nat × List Nat)) (hd : ∀ p ∈ M, p ∉ R) :
    cost w (M ++ R) rows = cost w M rows + headroomCharge w M R rows := by
  induction rows with
  | nil => simp [cost, headroomCharge]
  | cons r rows ih =>
    obtain ⟨cap, row⟩ := r
    have he := rowMass_union_eq w M R row hd
    simp only [cost, headroomCharge]
    omega

theorem forced_headroom_squeeze (hard : List (List Nat)) (w : Nat → Nat)
    (rows : List (Nat × List Nat)) (S : List Nat)
    (hS : Covers hard S) (hne : ∀ d ∈ hard, d ≠ []) :
    Covers hard (forced hard ++ pool hard (forced hard)) ∧
    cost w (forced hard) rows ≤ cost w S rows ∧
    cost w (forced hard ++ pool hard (forced hard)) rows =
      cost w (forced hard) rows +
        headroomCharge w (forced hard) (pool hard (forced hard)) rows :=
  ⟨pool_covers (forced hard) hne, cost_mono w (forced_subset hS) rows,
    cost_union_headroom w (forced hard) (pool hard (forced hard)) rows
      (pool_disjoint hard (forced hard))⟩

/-- A residual extension with zero headroom charge attains the exact optimum. -/
theorem free_extension_optimal (hard : List (List Nat)) (w : Nat → Nat)
    (rows : List (Nat × List Nat)) (R : List Nat)
    (hC : Covers hard (forced hard ++ R))
    (hd : ∀ p ∈ forced hard, p ∉ R)
    (hzero : headroomCharge w (forced hard) R rows = 0) :
    Covers hard (forced hard ++ R) ∧
    ∀ S : List Nat, Covers hard S →
      cost w (forced hard ++ R) rows ≤ cost w S rows := by
  refine ⟨hC, ?_⟩
  intro S hS
  have he := cost_union_headroom w (forced hard) R rows hd
  rw [hzero, Nat.add_zero] at he
  rw [he]
  exact cost_mono w (forced_subset hS) rows

/-- A witness row contains actual prime labels and flags: true means
this use activates the charged prime, false means it is free. -/
def hardDemands (rows : List (List (Nat × Bool))) : List (List Nat) :=
  (rows.filter fun d => !(d.any fun e => !e.2)).map (List.map Prod.fst)

/-- Exact paid/free projection: cover of the hard rows is equivalent
to an allowed witness at each original demand, without unique blockers. -/
theorem hard_cover_iff (rows : List (List (Nat × Bool))) (S : List Nat) :
    Covers (hardDemands rows) S ↔
      ∀ d ∈ rows, ∃ e ∈ d, e.2 = false ∨ e.1 ∈ S := by
  constructor
  · intro h d hd
    by_cases hf : (d.any fun e => !e.2) = true
    · obtain ⟨e, he, hflag⟩ := List.any_eq_true.mp hf
      exact ⟨e, he, Or.inl (by simpa using hflag)⟩
    · have hmem : d.map Prod.fst ∈ hardDemands rows := by
        apply List.mem_map.mpr
        refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, rfl⟩
        simp [hf]
      obtain ⟨p, hp, hps⟩ := h _ hmem
      obtain ⟨e, he, hep⟩ := List.mem_map.mp hp
      exact ⟨e, he, Or.inr (hep ▸ hps)⟩
  · intro h d hd
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hd
    have hr' := List.mem_filter.mp hr
    obtain ⟨e, he, hfree | hpaid⟩ := h row hr'.1
    · have ht : (row.any fun e => !e.2) = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [hfree]⟩
      simp [ht] at hr'
    · exact ⟨e.1, List.mem_map.mpr ⟨e, he, rfl⟩, hpaid⟩

#print axioms hard_cover_iff
#print axioms pool_disjoint
#print axioms rowMass_union_eq
#print axioms cost_union_headroom
#print axioms forced_headroom_squeeze
#print axioms free_extension_optimal
#print axioms mem_forced_iff
#print axioms forced_subset
#print axioms hit_iff
#print axioms residual_cover_iff
#print axioms pool_covers
#print axioms rowMass_mono
#print axioms rowMass_union_le
#print axioms cost_mono
#print axioms cost_union_le
#print axioms forced_squeeze
#print axioms forced_optimal

end Erdos460ForcedPrime
