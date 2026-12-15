/-!
# Erdős #460 — flip-lemma falsifier: the claim-time deficit ledger

Candidate correction to the shadow-claim flip lemma (PR #226 formulation),
prior-art unaudited.  Core-only Lean (no Mathlib import), pinned v4.36.0.

The PR #226 flip lemma asserted, for every `n` and scan limit `Y < n`,

  `ExcRecip_Y ≥ (∑_{p ∈ C_Y} 1/p - 1 - δ_Y) log Y - C·Φ_Y - C`

with absolute `C`.  This file formalises the exact finite algebra showing
what that assertion is equivalent to, and the accompanying README proves
(written, via Mertens) that it is **false as stated**: on the primorial
shell `n = ∏_{p ≤ z} p`, `Y = z`, the only selected offset is `a = 1`,
`S_Y = 1`, `δ_Y·H_Y = O(1)`, `Φ_Y = log log z + O(1)`, but the
**claim-time deficit**

  `D_Y = ∑_{p ∈ C_Y} (H_Y / p - Q_p)`,
  `Q_p = R_p - (1/τ(p) if p was claimed by a selected offset, else 0)`,
  `R_p = ∑_{a ≤ Y, p ∣ n - a} 1/a`,

satisfies `D_Y ≥ log z - O(log log z)`.  The deficit is the part of the
naive `(log Y)/p` occurrence budget that an anchor prime `p ≤ z` does
*not* realise inside the shell: its occurrences are exactly the multiples
of `p`, so `Q_p = H_{⌊z/p⌋}/p`, short of `H_z/p` by about `(log p)/p`,
and `∑_{p ≤ z} (log p)/p ~ log z` (Mertens).  An `O(Φ_Y)` error cannot
pay a `log Y` deficit.  This does **not** disprove divergence of `S(n)`,
nor a restricted flip lemma at `Y = n^θ`; it kills the uniform-in-`Y`
formulation and isolates the exact remaining obligation: a joint bound
`D_Y ≤ S_Y + δ_Y·H_Y + E_Y` at the chosen scale, where claiming many
small primes (large deficit) must be paid for by survivor mass `S_Y`,
potential growth, or density collapse at the *same* `n`.

What is proved here (PURE, finite, core-only):

1. `weighted_ledger` — the reciprocal-weighted shadow identity with an
   abstract Nat weight `w` (instantiate `w a = L / a` for a common
   denominator `L`, written): with `C` the final claimed list,
   `excWeight + H_w = S_w + ∑_{p ∈ C} Q_p^w`, where `Q_p^w` is the
   residual occurrence weight of `p` over unselected items.  This is the
   weighted form PR #226 left written.
2. `flip_iff_deficit_le` — exact Int algebra: given the ledger, the flip
   inequality with error `E` is *equivalent* to
   `deficit ≤ S + δH + E`.  No equidistribution is hidden in the
   equivalence; the deficit is the whole content.
3. `residualQ_eq_zero_of_unique_occurrence` — a claimed prime whose only
   possible occurrence offset is its claiming offset `τ` (e.g. `p > Y`,
   written) has zero residual `Q_p = 0`: large claimed primes contribute
   their full `H_Y/p` to the deficit and nothing to excess.
4. `not_fresh_of_mem_mem` — an item whose hyperedge meets the anchor
   claimed list is blocked (the shell mechanism: every `2 ≤ a ≤ z` has a
   prime factor `≤ z`, written instantiation).
5. `sumInt_le_of_forall` + `deficit_le_budget_sub_lower` — pointwise
   residual lower bounds `Q_p ≥ L_p` (the elementary arithmetic-progression
   bound `Q_p ≥ (H_{⌊Y/p⌋} - 1)/p`, written) sum to a deficit budget.
-/

namespace FlipFalsifier

/-- A scanned item: offset `a` together with its hyperedge `E_a`
(prime divisors of `n - a` in the #460 instantiation, written). -/
abbrev Item := Nat × List Nat

/-- Shadow-cover height of `E` against the final claimed list `C`. -/
def height (C E : List Nat) : Nat :=
  (E.map fun p => if C.contains p then 1 else 0).sum

/-- Total weight of a list of items under an abstract Nat weight `w`
on offsets.  Reciprocal instantiation: `w a = L / a`, written. -/
def weightSum (w : Nat → Nat) (items : List Item) : Nat :=
  (items.map fun it => w it.1).sum

/-- Weighted over-cover excess over unselected items:
`∑ (height C E - 1) * w a`. -/
def excWeight (w : Nat → Nat) (C : List Nat) (uns : List Item) : Nat :=
  (uns.map fun it => (height C it.2 - 1) * w it.1).sum

/-- Weighted total height over unselected items. -/
def heightWeight (w : Nat → Nat) (C : List Nat) (uns : List Item) : Nat :=
  (uns.map fun it => height C it.2 * w it.1).sum

/-- Residual occurrence weight of prime `p`: total weight of unselected
items whose hyperedge contains `p`.  In the reciprocal instantiation
this is `Q_p = R_p - 1/τ(p)` for non-anchor claimed `p` and `R_p` for
anchor `p` (written double-counting: the claiming selected item is the
only selected occurrence, since selected hyperedges are disjoint). -/
def residualQ (w : Nat → Nat) (p : Nat) (uns : List Item) : Nat :=
  ((uns.filter fun it => it.2.contains p).map fun it => w it.1).sum

/-- Total residual over the final claimed list. -/
def sumQ (w : Nat → Nat) (C : List Nat) (uns : List Item) : Nat :=
  (C.map fun p => residualQ w p uns).sum

/-- Freshness against a claimed list (greedy selection predicate). -/
def fresh (claimed E : List Nat) : Bool :=
  E.all fun p => !(claimed.contains p)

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

theorem sum_mul_right (l : List Nat) (w : Nat) :
    (l.map fun x => x * w).sum = l.sum * w := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Nat.add_mul]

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

/-- Height as an indicator sum over the claimed list; both lists must be
duplicate-free (the duplicate-claimed falsifier in the checker shows the
hypothesis is load-bearing). -/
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

/-! ## Weighted incidence: residual sum = height weight -/

theorem residualQ_cons (w : Nat → Nat) (p : Nat) (it : Item)
    (uns : List Item) :
    residualQ w p (it :: uns) =
      (if it.2.contains p then w it.1 else 0) + residualQ w p uns := by
  unfold residualQ
  by_cases h : p ∈ it.2
  · simp [h]
  · simp [h]

/-- Weighted double counting: total residual over claimed primes equals
total weighted shadow height over unselected items. -/
theorem sumQ_eq_heightWeight {w : Nat → Nat} {C : List Nat}
    (hC : C.Nodup) :
    ∀ uns : List Item, (∀ it ∈ uns, it.2.Nodup) →
      sumQ w C uns = heightWeight w C uns := by
  intro uns
  induction uns with
  | nil =>
      intro _
      unfold sumQ heightWeight residualQ
      simp only [List.filter_nil, List.map_nil, List.sum_nil]
      exact sum_const_zero C
  | cons it uns ih =>
      intro huns
      have hit : it.2.Nodup := huns it (by simp)
      have ih' := ih (fun jt hjt => huns jt (by simp [hjt]))
      have hpoint : ∀ p ∈ C, residualQ w p (it :: uns) =
          (if it.2.contains p then w it.1 else 0) + residualQ w p uns :=
        fun p _ => residualQ_cons w p it uns
      have hheight : (C.map fun p =>
            if it.2.contains p then w it.1 else 0).sum =
          height C it.2 * w it.1 := by
        rw [height_eq_indicator_sum hC hit, ← sum_mul_right, List.map_map]
        apply sum_map_congr
        intro p _
        by_cases hp : p ∈ it.2
        · simp [hp]
        · simp [hp]
      unfold sumQ heightWeight at ih' ⊢
      simp only [List.map_cons, List.sum_cons]
      calc (C.map fun p => residualQ w p (it :: uns)).sum
          = (C.map fun p =>
              (if it.2.contains p then w it.1 else 0) +
                residualQ w p uns).sum := sum_map_congr hpoint
        _ = (C.map fun p =>
              if it.2.contains p then w it.1 else 0).sum +
              (C.map fun p => residualQ w p uns).sum := sum_map_add C _ _
        _ = height C it.2 * w it.1 +
              (uns.map fun jt => height C jt.2 * w jt.1).sum := by
            rw [hheight, ih']

/-! ## The weighted ledger -/

theorem exc_add_weight {w : Nat → Nat} {C : List Nat} :
    ∀ uns : List Item, (∀ it ∈ uns, 1 ≤ height C it.2) →
      excWeight w C uns + weightSum w uns = heightWeight w C uns := by
  intro uns
  induction uns with
  | nil => intro _; rfl
  | cons it uns ih =>
      intro huns
      have hit : 1 ≤ height C it.2 := huns it (by simp)
      have ih' := ih (fun jt hjt => huns jt (by simp [hjt]))
      have hmul : (height C it.2 - 1) * w it.1 + w it.1 =
          height C it.2 * w it.1 := by
        cases h : height C it.2 with
        | zero => omega
        | succ h' => simp [Nat.succ_mul]
      unfold excWeight weightSum heightWeight at ih' ⊢
      simp only [List.map_cons, List.sum_cons]
      omega

theorem weightSum_append (w : Nat → Nat) (xs ys : List Item) :
    weightSum w (xs ++ ys) = weightSum w xs + weightSum w ys := by
  unfold weightSum
  rw [List.map_append, List.sum_append]

/-- **Weighted shadow ledger (PURE).**  If `all = sel ++ uns`, every
unselected item has height at least `1` against the final claimed list
`C`, and all hyperedges and `C` are duplicate-free, then

  `excWeight + H_w = S_w + ∑_{p ∈ C} Q_p^w`.

Reciprocal instantiation (written): `w a = L / a` for a common
denominator `L` gives `L · (ExcRecip_Y + H_Y) = L · (S_Y + ∑_p Q_p)`. -/
theorem weighted_ledger {w : Nat → Nat} {C : List Nat}
    {all sel uns : List Item}
    (hC : C.Nodup)
    (hall : all = sel ++ uns)
    (hheight : ∀ it ∈ uns, 1 ≤ height C it.2)
    (hnodup : ∀ it ∈ uns, it.2.Nodup) :
    excWeight w C uns + weightSum w all =
      weightSum w sel + sumQ w C uns := by
  have h1 := exc_add_weight (w := w) (C := C) uns hheight
  have h2 := sumQ_eq_heightWeight (w := w) hC uns hnodup
  rw [hall, weightSum_append]
  omega

/-! ## Zero residual: large claimed primes pay full deficit -/

theorem residualQ_eq_zero_of_not_mem {w : Nat → Nat} {p : Nat}
    {uns : List Item} (h : ∀ it ∈ uns, p ∉ it.2) :
    residualQ w p uns = 0 := by
  induction uns with
  | nil => rfl
  | cons it uns ih =>
      have hit : p ∉ it.2 := h it (by simp)
      have ih' := ih (fun jt hjt => h jt (by simp [hjt]))
      rw [residualQ_cons, ih']
      simp [hit]

/-- If every unselected occurrence of `p` would have to sit at the
claiming offset `τ`, and no unselected item sits at `τ`, the residual
is zero.  Instantiation (written): `p > Y` claimed at `τ ≤ Y` has the
unique occurrence `a = τ` in `[1, Y]`, since another occurrence `a`
gives `p ∣ a - τ` with `|a - τ| < p`. -/
theorem residualQ_eq_zero_of_unique_occurrence {w : Nat → Nat}
    {p τ : Nat} {uns : List Item}
    (hocc : ∀ it ∈ uns, p ∈ it.2 → it.1 = τ)
    (hτ : ∀ it ∈ uns, it.1 ≠ τ) :
    residualQ w p uns = 0 := by
  apply residualQ_eq_zero_of_not_mem
  intro it hit hp
  exact hτ it hit (hocc it hit hp)

/-! ## Shell blocking -/

/-- An item whose hyperedge meets the claimed list is not fresh.
Shell instantiation (written): for primorial `n = ∏_{p ≤ z} p` and
`2 ≤ a ≤ z`, some prime factor of `a` lies in the anchor list and in
`E_a`, so every such `a` is blocked and `a = 1` is the only selection. -/
theorem not_fresh_of_mem_mem {claimed E : List Nat} {p : Nat}
    (hpE : p ∈ E) (hpc : p ∈ claimed) :
    fresh claimed E = false := by
  unfold fresh
  cases h : E.all (fun q => !(claimed.contains q)) with
  | false => rfl
  | true =>
      exfalso
      rw [List.all_eq_true] at h
      have h1 := h p hpE
      rw [List.contains_iff_mem.mpr hpc] at h1
      exact Bool.noConfusion h1

/-! ## Deficit algebra: the flip lemma is exactly a deficit bound -/

/-- **Flip ⟺ deficit bound (PURE Int algebra).**  Read
`SigmaH = H_Y · ∑_{p ∈ C} 1/p`, `deltaH = δ_Y · H_Y`, `deficit = D_Y`,
`E` the allowed error, with the ledger `Exc + H = S + ∑ Q` and
`D = SigmaH - ∑ Q` as hypotheses.  Then the flip inequality
`Exc ≥ SigmaH - H - deltaH - E` holds iff `D ≤ S + deltaH + E`.
The primorial shell has `D ~ log Y` while `S + deltaH = O(1)`, so no
error `E = O(Φ_Y) = O(log log Y)` can save the uniform flip lemma
(written asymptotics in the README). -/
theorem flip_iff_deficit_le {Exc H S SigmaH sumQ deficit deltaH E : Int}
    (hledger : Exc + H = S + sumQ)
    (hdef : deficit = SigmaH - sumQ) :
    (SigmaH - H - deltaH - E ≤ Exc) ↔ deficit ≤ S + deltaH + E := by
  omega

/-- Survivor mass in deficit form: `S = Exc + H - SigmaH + D`. -/
theorem survivor_eq_of_deficit {Exc H S SigmaH sumQ deficit : Int}
    (hledger : Exc + H = S + sumQ)
    (hdef : deficit = SigmaH - sumQ) :
    S = Exc + H - SigmaH + deficit := by
  omega

/-- A deficit exceeding survivor mass plus density term plus error
refutes the flip inequality at that scale, with no further input. -/
theorem flip_fails_of_deficit_gt {Exc H S SigmaH sumQ deficit deltaH E : Int}
    (hledger : Exc + H = S + sumQ)
    (hdef : deficit = SigmaH - sumQ)
    (hgt : S + deltaH + E < deficit) :
    ¬ (SigmaH - H - deltaH - E ≤ Exc) := by
  omega

/-! ## Summing pointwise residual lower bounds into a deficit budget -/

theorem sumInt_le_of_forall {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x (by simp)
      have ih' := ih (fun y hy => h y (by simp [hy]))
      omega

/-- Pointwise: a residual lower bound `Q ≥ L` caps the deficit
contribution `budget - Q ≤ budget - L`.  Instantiation (written):
`budget_p = H_Y / p`, `L_p = (H_{⌊Y/p⌋} - 1)₊ / p` for `p ≤ Y` by the
elementary arithmetic-progression reciprocal bound, and `L_p = 0`,
`Q_p = 0` for `p > Y`; hence
`D_Y ≤ ∑_{p ∈ C, p ≤ Y} (log p + O(1))/p + H_Y ∑_{p ∈ C, p > Y} 1/p`,
a budget that is `~ log Y` already on the primorial shell. -/
theorem deficit_le_budget_sub_lower {budget Q L : Int} (hQ : L ≤ Q) :
    budget - Q ≤ budget - L := by
  omega

/-! ## Controls (decide): positive, falsifier, boundary shapes -/

/-- Positive control: weighted ledger on a toy scan with excess.
`w a = 60 / a`, `C = [2,3,5,29]`, selected `a = 1` claiming `29`,
unselected `a = 2,3,4,5,6` with heights `1,1,1,1,2`.
`excWeight = 10`, `H_w = 147`, `S_w = 60`, `sumQ = 97`. -/
example :
    excWeight (fun a => 60 / a) [2, 3, 5, 29]
        [(2, [2, 7]), (3, [3]), (4, [2, 13]), (5, [5]), (6, [2, 3])] = 10 ∧
    weightSum (fun a => 60 / a)
        ([(1, [29])] ++ [(2, [2, 7]), (3, [3]), (4, [2, 13]), (5, [5]),
          (6, [2, 3])]) = 147 ∧
    sumQ (fun a => 60 / a) [2, 3, 5, 29]
        [(2, [2, 7]), (3, [3]), (4, [2, 13]), (5, [5]), (6, [2, 3])] = 97 := by
  decide

/-- Falsifier-shape control (scaled ×100, rounded shell values at
`z = 10^6` from the checker; exact values there): deficit `1248`
exceeds `S + deltaH + E = 100 + 58 + 320`, so the flip inequality
fails.  This is an arithmetic shape control, not an exact primorial
computation in Lean. -/
example :
    ¬ ((4156 : Int) - 1439 - 58 - 320 ≤ 1569) ∧
    (100 : Int) + 58 + 320 < 1248 := by
  decide

/-- Boundary control: empty scan has zero excess, weight, and residual. -/
example :
    excWeight (fun a => 60 / a) [2, 3, 5] [] = 0 ∧
    weightSum (fun a => 60 / a) [] = 0 ∧
    sumQ (fun a => 60 / a) [2, 3, 5] [] = 0 := by
  decide

#print axioms weighted_ledger
#print axioms sumQ_eq_heightWeight
#print axioms flip_iff_deficit_le
#print axioms survivor_eq_of_deficit
#print axioms flip_fails_of_deficit_gt
#print axioms residualQ_eq_zero_of_unique_occurrence
#print axioms not_fresh_of_mem_mem
#print axioms sumInt_le_of_forall
#print axioms deficit_le_budget_sub_lower

end FlipFalsifier
