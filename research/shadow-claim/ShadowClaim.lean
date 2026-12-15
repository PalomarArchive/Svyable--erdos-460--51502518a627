/-!
# Erdős #460 — claim-shadow height and claim-potential ledger (finite core)

Candidate mechanism, prior-art unaudited.  This file is core-only Lean
(no Mathlib import) and proves the finite accounting identities for an
abstract greedy claim process.  The intended instantiation for Erdős #460
(written, not formalised here) is:

* hyperedge `E_a` = list of prime divisors of `n - a`, scanned in
  increasing offset order `a = 1, …, Y`;
* initial claimed list = prime divisors of `n` (the anchor offset `0`);
* a hyperedge is selected iff it is disjoint from everything claimed so
  far, which is the hypergraph form of `gcd(n-a, n-b) = 1` for every
  earlier selected `b` including `0`;
* selecting `E_a` claims all of its primes forever.

New definitions (candidate):

* **Shadow-cover height** `height C E`: for the final claimed list `C`,
  the number of primes of `E` that are claimed (by the end of the scan).
  Selected hyperedges have height equal to their full size; unselected
  hyperedges have height at least `1`; the excess `height - 1` measures
  over-cover (a blocked offset whose value shares several claimed
  primes).
* **Claim potential** for a weight `w`: the sum of `w p` over claimed
  primes.  In the #460 instantiation `w p` is meant to be read
  analytically as `-log (1 - 1/p)`, so the potential is
  `Φ = -∑_{claimed p} log (1 - 1/p)` and `exp (-Φ)` is the predicted
  surviving density; here `w : Nat → Nat` is abstract so the identity is
  exact and core-only.
* **Occurrence count** `occ p Es`: how many scanned hyperedges contain
  `p`.  In the instantiation this is `#{a ≤ Y : p ∣ n - a}`.

Main proved identity (`shadow_excess_identity`): with `C` the final
claimed list,

  excess + ∑_{selected E} |E| + #unselected = ∑_{p ∈ C} occ p Es,

where `excess = ∑_{unselected E} (height C E - 1)`.  Together with
`potential_identity` (potential increments exactly by the selected
hyperedges' weights), `selected_pairwise_disjoint`, and
`unselected_meets_claimed`, this is the finite ledger on which the
attack formulation rests.  It does **not** prove divergence of `S(n)`;
see the accompanying README for the exact wall / next flip lemma.
-/

namespace ShadowClaim

/-- A hyperedge is fresh when none of its primes is already claimed. -/
def fresh (claimed : List Nat) (E : List Nat) : Bool :=
  E.all fun p => !(claimed.contains p)

/-- Result of a greedy claim scan. -/
structure Result where
  selected : List (List Nat)
  unselected : List (List Nat)
  claimed : List Nat
deriving Repr

/-- Greedy scan: select a hyperedge iff it is fresh, claiming its
primes; otherwise record it as unselected. -/
def scan : List Nat → List (List Nat) → Result
  | claimed, [] => ⟨[], [], claimed⟩
  | claimed, E :: Es =>
      if fresh claimed E then
        let r := scan (claimed ++ E) Es
        ⟨E :: r.selected, r.unselected, r.claimed⟩
      else
        let r := scan claimed Es
        ⟨r.selected, E :: r.unselected, r.claimed⟩

/-- Shadow-cover height of `E` against a claimed list `C`: the number
of primes of `E` lying in `C`, counted with the multiplicity of `E`. -/
def height (C E : List Nat) : Nat :=
  (E.map fun p => if C.contains p then 1 else 0).sum

/-- How many hyperedges in `Es` contain `p`. -/
def occ (p : Nat) (Es : List (List Nat)) : Nat :=
  (Es.map fun E => if E.contains p then 1 else 0).sum

/-- Disjointness of prime lists. -/
def Disjoint (xs ys : List Nat) : Prop :=
  ∀ p ∈ xs, p ∉ ys

/-! ## Small list lemmas (core only) -/

theorem sum_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sum_const_zero {α : Type} (l : List α) :
    (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sum_indicator_mem {C : List Nat} (hC : C.Nodup) (x : Nat) :
    (C.map fun p => if p = x then 1 else 0).sum =
      if C.contains x then 1 else 0 := by
  induction C with
  | nil => rfl
  | cons q C ih =>
      rw [List.nodup_cons] at hC
      simp only [List.map_cons, List.sum_cons, List.contains_cons]
      by_cases hqx : q = x
      · subst hqx
        have hxC : ¬ (C.contains q = true) := by simpa using hC.1
        simp [hC.1, ih hC.2]
      · have hbeq : (x == q) = false := by simp [Ne.symm hqx]
        simp [hqx, hbeq, ih hC.2]

theorem nodup_append_of_disjoint {l₁ l₂ : List Nat}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : Disjoint l₁ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
      rw [List.nodup_cons] at h₁
      simp only [List.cons_append, List.nodup_cons]
      constructor
      · intro hmem
        rw [List.mem_append] at hmem
        cases hmem with
        | inl h => exact h₁.1 h
        | inr h => exact hd x (by simp) h
      · exact ih h₁.2 (fun p hp => hd p (by simp [hp]))

theorem fresh_true_iff {claimed E : List Nat} :
    fresh claimed E = true ↔ Disjoint E claimed := by
  unfold fresh Disjoint
  rw [List.all_eq_true]
  constructor
  · intro h p hp hpc
    have h1 := h p hp
    simp at h1
    exact h1 hpc
  · intro h p hp
    have hpc : p ∉ claimed := h p hp
    simp [hpc]

theorem exists_mem_of_fresh_false {claimed E : List Nat}
    (h : fresh claimed E = false) : ∃ p ∈ E, p ∈ claimed := by
  by_cases hex : ∃ p ∈ E, p ∈ claimed
  · exact hex
  · exfalso
    have hdis : Disjoint E claimed := by
      intro p hp hpc
      exact hex ⟨p, hp, hpc⟩
    rw [fresh_true_iff.mpr hdis] at h
    exact Bool.noConfusion h

theorem height_eq_length_of_subset {C E : List Nat}
    (h : ∀ p ∈ E, p ∈ C) : height C E = E.length := by
  unfold height
  induction E with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ite_eq_left (List.contains_iff_mem.mpr (h x (by simp))),
        ih (fun p hp => h p (by simp [hp]))]
      omega

theorem height_pos_of_mem {C E : List Nat} {p : Nat}
    (hpE : p ∈ E) (hpC : p ∈ C) : 1 ≤ height C E := by
  unfold height
  induction E with
  | nil => simp at hpE
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hx : x = p
      · subst hx
        rw [ite_eq_left (List.contains_iff_mem.mpr hpC)]
        omega
      · have hp' : p ∈ xs := by
          cases List.mem_cons.mp hpE with
          | inl h => exact absurd h.symm hx
          | inr h => exact h
        have := ih hp'
        omega

/-- Height as an indicator sum over the claimed list.  This is the
double-counting pivot: it needs both lists duplicate-free. -/
theorem height_eq_indicator_sum {C E : List Nat}
    (hC : C.Nodup) (hE : E.Nodup) :
    height C E = (C.map fun p => if E.contains p then 1 else 0).sum := by
  induction E generalizing C with
  | nil =>
      unfold height
      simp only [List.map_nil, List.sum_nil]
      rw [sum_map_congr (l := C)
        (f := fun p => if (List.nil : List Nat).contains p then 1 else 0)
        (g := fun _ => 0) (fun p _ => rfl)]
      exact (sum_const_zero C).symm
  | cons x xs ih =>
      rw [List.nodup_cons] at hE
      have hpoint : ∀ p ∈ C,
          (if (x :: xs).contains p then 1 else 0) =
            (if p = x then 1 else 0) +
              (if xs.contains p then 1 else 0) := by
        intro p _
        by_cases hpx : p = x
        · subst hpx
          have hxs : ¬ (xs.contains p = true) := by simpa using hE.1
          simp [hE.1]
        · have hbeq : (p == x) = false := by simp [hpx]
          simp [hpx]
      calc height C (x :: xs)
          = (if C.contains x then 1 else 0) + height C xs := rfl
        _ = (C.map fun p => if p = x then 1 else 0).sum +
              (C.map fun p => if xs.contains p then 1 else 0).sum := by
            rw [sum_indicator_mem hC x, ih hC hE.2]
        _ = (C.map fun p => if (x :: xs).contains p then 1 else 0).sum := by
            rw [← sum_map_add]
            exact (sum_map_congr hpoint).symm

/-- Incidence double counting: total shadow height over all hyperedges
equals total occurrence count over claimed primes. -/
theorem incidence_identity {C : List Nat} {Es : List (List Nat)}
    (hC : C.Nodup) (hEs : ∀ E ∈ Es, E.Nodup) :
    (Es.map fun E => height C E).sum =
      (C.map fun p => occ p Es).sum := by
  induction Es with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      rw [sum_map_congr (l := C) (f := fun p => occ p [])
        (g := fun _ => 0) (fun p _ => rfl)]
      exact (sum_const_zero C).symm
  | cons E Es ih =>
      have hE : E.Nodup := hEs E (by simp)
      have ih' := ih (fun F hF => hEs F (by simp [hF]))
      have hpoint : ∀ p ∈ C, occ p (E :: Es) =
          (if E.contains p then 1 else 0) + occ p Es := by
        intro p _
        rfl
      calc (List.map (fun F => height C F) (E :: Es)).sum
          = height C E + (Es.map fun F => height C F).sum := rfl
        _ = (C.map fun p => if E.contains p then 1 else 0).sum +
              (C.map fun p => occ p Es).sum := by
            rw [height_eq_indicator_sum hC hE, ih']
        _ = (C.map fun p => occ p (E :: Es)).sum := by
            rw [← sum_map_add]
            exact (sum_map_congr (fun p hp => (hpoint p hp).symm)).symm

/-! ## Scan invariants -/

theorem scan_claimed (claimed : List Nat) (Es : List (List Nat)) :
    (scan claimed Es).claimed =
      claimed ++ (scan claimed Es).selected.flatten := by
  induction Es generalizing claimed with
  | nil => simp [scan]
  | cons E Es ih =>
      by_cases hf : fresh claimed E = true
      · simp only [scan, hf, ↓reduceIte]
        have := ih (claimed := claimed ++ E)
        simp only [List.flatten_cons]
        rw [this, List.append_assoc]
      · have hf' : fresh claimed E = false := by
          cases h : fresh claimed E with
          | true => exact absurd h hf
          | false => rfl
        simp only [scan, hf', Bool.false_eq_true, ↓reduceIte]
        exact ih claimed

theorem selected_disjoint_claimed (claimed : List Nat)
    (Es : List (List Nat)) :
    ∀ E ∈ (scan claimed Es).selected, Disjoint E claimed := by
  induction Es generalizing claimed with
  | nil => intro E hE; simp only [scan] at hE; simp at hE
  | cons F Es ih =>
      by_cases hf : fresh claimed F = true
      · simp only [scan, hf, ↓reduceIte]
        intro E hE
        cases List.mem_cons.mp hE with
        | inl h =>
            subst h
            exact fresh_true_iff.mp hf
        | inr h =>
            have hd := ih (claimed := claimed ++ F) E h
            intro p hp hpc
            exact hd p hp (List.mem_append.mpr (Or.inl hpc))
      · have hf' : fresh claimed F = false := by
          cases h : fresh claimed F with
          | true => exact absurd h hf
          | false => rfl
        simp only [scan, hf', Bool.false_eq_true, ↓reduceIte]
        exact ih claimed

theorem selected_pairwise_disjoint (claimed : List Nat)
    (Es : List (List Nat)) :
    (scan claimed Es).selected.Pairwise Disjoint := by
  induction Es generalizing claimed with
  | nil => simp only [scan]; exact List.Pairwise.nil
  | cons F Es ih =>
      by_cases hf : fresh claimed F = true
      · simp only [scan, hf, ↓reduceIte]
        rw [List.pairwise_cons]
        constructor
        · intro E hE p hpF hpE
          have hd := selected_disjoint_claimed (claimed ++ F) Es E hE
          exact hd p hpE (List.mem_append.mpr (Or.inr hpF))
        · exact ih (claimed := claimed ++ F)
      · have hf' : fresh claimed F = false := by
          cases h : fresh claimed F with
          | true => exact absurd h hf
          | false => rfl
        simp only [scan, hf', Bool.false_eq_true, ↓reduceIte]
        exact ih claimed

theorem unselected_meets_claimed (claimed : List Nat)
    (Es : List (List Nat)) :
    ∀ E ∈ (scan claimed Es).unselected,
      ∃ p ∈ E, p ∈ (scan claimed Es).claimed := by
  induction Es generalizing claimed with
  | nil => intro E hE; simp only [scan] at hE; simp at hE
  | cons F Es ih =>
      by_cases hf : fresh claimed F = true
      · simp only [scan, hf, ↓reduceIte]
        exact ih (claimed := claimed ++ F)
      · have hf' : fresh claimed F = false := by
          cases h : fresh claimed F with
          | true => exact absurd h hf
          | false => rfl
        simp only [scan, hf', Bool.false_eq_true, ↓reduceIte]
        intro E hE
        cases List.mem_cons.mp hE with
        | inl h =>
            subst h
            obtain ⟨p, hpF, hpc⟩ := exists_mem_of_fresh_false hf'
            refine ⟨p, hpF, ?_⟩
            rw [scan_claimed]
            exact List.mem_append.mpr (Or.inl hpc)
        | inr h => exact ih claimed E h

theorem selected_subset_claimed (claimed : List Nat)
    (Es : List (List Nat)) :
    ∀ E ∈ (scan claimed Es).selected,
      ∀ p ∈ E, p ∈ (scan claimed Es).claimed := by
  intro E hE p hp
  rw [scan_claimed]
  apply List.mem_append.mpr
  right
  rw [List.mem_flatten]
  exact ⟨E, hE, hp⟩

theorem scan_claimed_nodup {claimed : List Nat} {Es : List (List Nat)}
    (hclaimed : claimed.Nodup) (hEs : ∀ E ∈ Es, E.Nodup) :
    (scan claimed Es).claimed.Nodup := by
  induction Es generalizing claimed with
  | nil => simpa only [scan] using hclaimed
  | cons F Es ih =>
      by_cases hf : fresh claimed F = true
      · simp only [scan, hf, ↓reduceIte]
        apply ih _ (fun E hE => hEs E (by simp [hE]))
        exact nodup_append_of_disjoint hclaimed (hEs F (by simp))
          (fun p hp hpF => fresh_true_iff.mp hf p hpF hp)
      · have hf' : fresh claimed F = false := by
          cases h : fresh claimed F with
          | true => exact absurd h hf
          | false => rfl
        simp only [scan, hf', Bool.false_eq_true, ↓reduceIte]
        exact ih hclaimed (fun E hE => hEs E (by simp [hE]))

theorem scan_sum_partition (claimed : List Nat) (Es : List (List Nat))
    (f : List Nat → Nat) :
    (Es.map f).sum =
      ((scan claimed Es).selected.map f).sum +
        ((scan claimed Es).unselected.map f).sum := by
  induction Es generalizing claimed with
  | nil => rfl
  | cons F Es ih =>
      by_cases hf : fresh claimed F = true
      · simp only [scan, hf, ↓reduceIte, List.map_cons, List.sum_cons]
        have := ih (claimed := claimed ++ F)
        omega
      · have hf' : fresh claimed F = false := by
          cases h : fresh claimed F with
          | true => exact absurd h hf
          | false => rfl
        simp only [scan, hf', Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons]
        have := ih (claimed := claimed)
        omega

/-! ## Main identities -/

theorem sum_height_eq_excess_add_length (C : List Nat)
    (l : List (List Nat)) (h : ∀ E ∈ l, 1 ≤ height C E) :
    (l.map fun E => height C E).sum =
      (l.map fun E => height C E - 1).sum + l.length := by
  induction l with
  | nil => rfl
  | cons E Es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hpos := h E (by simp)
      have ih' := ih (fun F hF => h F (by simp [hF]))
      omega

/-- **Shadow excess identity.**  Total occurrence count of claimed
primes decomposes exactly into selected hyperedge sizes, one unit per
unselected hyperedge, and the over-cover excess. -/
theorem shadow_excess_identity {claimed : List Nat}
    {Es : List (List Nat)}
    (hclaimed : claimed.Nodup) (hEs : ∀ E ∈ Es, E.Nodup) :
    ((scan claimed Es).unselected.map
        fun E => height (scan claimed Es).claimed E - 1).sum +
        ((scan claimed Es).selected.map List.length).sum +
        (scan claimed Es).unselected.length =
      ((scan claimed Es).claimed.map fun p => occ p Es).sum := by
  have hC : (scan claimed Es).claimed.Nodup :=
    scan_claimed_nodup hclaimed hEs
  have hinc := incidence_identity (C := (scan claimed Es).claimed)
    (Es := Es) hC hEs
  have hpart := scan_sum_partition claimed Es
    (fun E => height (scan claimed Es).claimed E)
  have hsel : ((scan claimed Es).selected.map
        fun E => height (scan claimed Es).claimed E).sum =
      ((scan claimed Es).selected.map List.length).sum := by
    apply sum_map_congr
    intro E hE
    exact height_eq_length_of_subset
      (selected_subset_claimed claimed Es E hE)
  have huns := sum_height_eq_excess_add_length
    (scan claimed Es).claimed (scan claimed Es).unselected (by
      intro E hE
      obtain ⟨p, hpE, hpC⟩ := unselected_meets_claimed claimed Es E hE
      exact height_pos_of_mem hpE hpC)
  omega

/-- **Claim-potential identity.**  For any abstract weight `w`, the
final potential is the initial potential plus the weights of the
selected hyperedges.  With pairwise disjointness and duplicate-free
claimed lists this is a sum over a set of primes, each claimed once. -/
theorem potential_identity (claimed : List Nat) (Es : List (List Nat))
    (w : Nat → Nat) :
    ((scan claimed Es).claimed.map w).sum =
      (claimed.map w).sum +
        ((scan claimed Es).selected.map fun E => (E.map w).sum).sum := by
  rw [scan_claimed, List.map_append, List.sum_append]
  congr 1
  induction (scan claimed Es).selected with
  | nil => rfl
  | cons E Es ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      omega

/-- Counting corollary: every unselected hyperedge consumes at least
one claimed-prime occurrence. -/
theorem unselected_le_occ_sum {claimed : List Nat}
    {Es : List (List Nat)}
    (hclaimed : claimed.Nodup) (hEs : ∀ E ∈ Es, E.Nodup) :
    (scan claimed Es).unselected.length ≤
      ((scan claimed Es).claimed.map fun p => occ p Es).sum := by
  have h := shadow_excess_identity hclaimed hEs
  omega

end ShadowClaim

#print axioms ShadowClaim.shadow_excess_identity
#print axioms ShadowClaim.potential_identity
#print axioms ShadowClaim.selected_pairwise_disjoint
#print axioms ShadowClaim.unselected_meets_claimed
#print axioms ShadowClaim.unselected_le_occ_sum
