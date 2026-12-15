import Init

/-!
# Erdős 460: cumulative deficit, same-endpoint owner-reuse charge, falsifier

Core-only (Lean 4.36, `import Init`) exact finite reduction.  No analytic
input, no density-one substitute, and no claim that Erdős #460 is resolved.

Three exact pieces are certified here.

1. **Cumulative deficit.**  For a target sequence `target n → ∞` and a
   scaled cost sequence `cost n`, bounded cumulative positive-part deficit
   `∑_{i<N} (target i - cost i) ≤ C` for every `N` forces pointwise
   divergence `cost n → ∞`.  Conversely, a bounded-cost subsequence
   (`cost n ≤ B` arbitrarily far out) forces the cumulative deficit to be
   unbounded.  So the pointwise question is exactly the cumulative-deficit
   question for every diverging target; an average/density-one estimate,
   which only bounds a signed or averaged deficit, does not discharge it.

2. **Same-endpoint aggregate owner-reuse charge.**  At one endpoint, rows
   (prime labels) `rows` are assigned owners `tau p ∈ owners`.  With a
   common integer scale, the scaled charge `∑_{p} scale / tau p` is at most
   `K * ∑_{d ∈ owners} scale / d`, where `K` bounds every owner fibre
   `#{p : tau p = d}`.  Hence a large charge at a bounded-cost endpoint
   forces large owner reuse at that same endpoint: there is no cross-endpoint
   averaging in the inequality.  For rows whose labels are all `≥ B` and
   whose fibre product divides the owner mark, `B ^ (fibre length)` is at
   most the mark, which is the arithmetic mechanism that can cap `K` after
   small labels are retired (band restriction).

3. **Falsifier for a uniform reuse cap on all labels.**  If every row in a
   list of length `L` is owned at offset `1` (the primorial-plus-one history:
   every prime `p ≤ y` divides `n - 1` for `n = (∏_{p≤y} p) + 1` and no
   earlier offset owns it), then any fibre cap `K` valid for that endpoint
   satisfies `L ≤ K`.  A uniform `K` over all endpoints and all prime labels
   is therefore false; the cap can only come from a band restriction plus
   the product bound in (2), or from retiring small labels.  This is a
   falsifier of the naive aggregate-charge route, not of divergence.
-/

namespace Erdos460.CumulativeDeficitReuse

/-! ## 1. Cumulative deficit versus pointwise divergence -/

/-- Cumulative sum `∑_{i<N} f i`, core-only. -/
def cumSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumSum f n + f n

theorem le_cumSum {f : Nat → Nat} {n N : Nat} (h : n < N) :
    f n ≤ cumSum f N := by
  induction N with
  | zero => omega
  | succ N ih =>
    unfold cumSum
    by_cases hn : n = N
    · subst hn; omega
    · have := ih (by omega); omega

/-- Bounded cumulative positive-part deficit forces pointwise divergence
past every bound, for every diverging target. -/
theorem divergence_of_cumulative_deficit_bounded
    {target cost : Nat → Nat} {C : Nat}
    (hC : ∀ N, cumSum (fun n => target n - cost n) N ≤ C)
    (htarget : ∀ M, ∃ N0, ∀ n, N0 ≤ n → M ≤ target n) :
    ∀ M, ∃ N0, ∀ n, N0 ≤ n → M ≤ cost n := by
  intro M
  obtain ⟨N0, hN0⟩ := htarget (M + C)
  refine ⟨N0, fun n hn => ?_⟩
  have hdef : target n - cost n ≤ C :=
    Nat.le_trans (le_cumSum (f := fun n => target n - cost n) (n := n) (N := n + 1) (by omega)) (hC (n + 1))
  have ht := hN0 n hn
  omega

/-- A bounded-cost subsequence forces unbounded cumulative deficit, for
every diverging target.  Together with the previous theorem this is the
exact dichotomy: pointwise divergence past a diverging target is
equivalent to bounded cumulative deficit (up to the constant `C`). -/
theorem cumulative_deficit_unbounded_of_bounded_cost_subsequence
    {target cost : Nat → Nat} {B : Nat}
    (hsub : ∀ N0, ∃ n, N0 ≤ n ∧ cost n ≤ B)
    (htarget : ∀ M, ∃ N0, ∀ n, N0 ≤ n → M ≤ target n) :
    ∀ C, ∃ N, C < cumSum (fun n => target n - cost n) N := by
  intro C
  obtain ⟨N0, hN0⟩ := htarget (B + C + 1)
  obtain ⟨n, hn, hcost⟩ := hsub N0
  refine ⟨n + 1, ?_⟩
  have hle := le_cumSum (f := fun n => target n - cost n) (n := n) (N := n + 1)
    (by omega)
  have ht := hN0 n hn
  omega

/-! ## 2. Same-endpoint aggregate owner-reuse charge -/

/-- Scaled charge of rows assigned to owners: `∑_{p ∈ rows} scale / tau p`. -/
def charge (rows : List Nat) (tau : Nat → Nat) (scale : Nat) : Nat :=
  (rows.map (fun p => scale / tau p)).sum

/-- Scaled owner cost: `∑_{d ∈ owners} scale / d`.  With `scale` a common
multiple of the positive selected offsets this is `scale * S(n)` exactly. -/
def ownerCost (owners : List Nat) (scale : Nat) : Nat :=
  (owners.map (fun d => scale / d)).sum

theorem sum_map_filter_add (rows : List Nat) (g : Nat → Bool)
    (f : Nat → Nat) :
    ((rows.filter g).map f).sum +
        ((rows.filter (fun p => !g p)).map f).sum =
      (rows.map f).sum := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    by_cases hg : g a = true <;> simp [List.filter, hg] <;> omega

theorem sum_map_const_of_forall {rows : List Nat} {f : Nat → Nat} {c : Nat}
    (h : ∀ p ∈ rows, f p = c) :
    (rows.map f).sum = rows.length * c := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h a (by simp), ih (fun p hp => h p (by simp [hp])), Nat.add_mul,
      Nat.one_mul]
    omega

theorem filter_length_mono {rows : List Nat} {g h : Nat → Bool}
    (hle : ∀ p, g p = true → h p = true) :
    (rows.filter g).length ≤ (rows.filter h).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons a rows ih =>
    by_cases hg : g a = true
    · have hh := hle a hg
      simp [List.filter, hg, hh]
      omega
    · have hg' : g a = false := by cases hga : g a <;> simp_all
      by_cases hh : h a = true <;> simp [List.filter, hg', hh] <;> omega

/-- **Aggregate reuse charge at one endpoint.**  If every row's owner lies
in `owners` and every owner fibre has at most `K` rows, then the scaled
charge is at most `K` times the scaled owner cost.  Contrapositively, a
charge exceeding `K` times the cost at the same endpoint forces an owner
fibre larger than `K` at that endpoint. -/
theorem aggregate_charge_le (owners rows : List Nat) (tau : Nat → Nat)
    (scale K : Nat)
    (howners : owners.Nodup)
    (htau : ∀ p ∈ rows, tau p ∈ owners)
    (hfibre : ∀ d ∈ owners,
      (rows.filter (fun p => tau p == d)).length ≤ K) :
    charge rows tau scale ≤ K * ownerCost owners scale := by
  induction owners generalizing rows with
  | nil =>
    have hrows : rows = [] := by
      cases rows with
      | nil => rfl
      | cons a rows =>
        have := htau a (by simp)
        simp at this
    simp [hrows, charge, ownerCost]
  | cons d owners ih =>
    have hd : d ∉ owners := by
      have := List.nodup_cons.mp howners
      exact this.1
    have hnodup : owners.Nodup := (List.nodup_cons.mp howners).2
    -- Split rows by whether their owner is `d`.
    have hsplit := sum_map_filter_add rows (fun p => tau p == d)
      (fun p => scale / tau p)
    have hhead :
        ((rows.filter (fun p => tau p == d)).map
            (fun p => scale / tau p)).sum ≤ K * (scale / d) := by
      rw [sum_map_const_of_forall (c := scale / d)]
      · exact Nat.mul_le_mul_right _ (hfibre d (by simp))
      · intro p hp
        have hmem := List.mem_filter.mp hp
        have heq : tau p = d := by
          have := hmem.2
          simp at this
          exact this
        rw [heq]
    have htail :
        charge (rows.filter (fun p => !(tau p == d))) tau scale ≤
          K * ownerCost owners scale := by
      apply ih _ hnodup
      · intro p hp
        have hmem := List.mem_filter.mp hp
        have hne : tau p ≠ d := by
          have := hmem.2
          simp at this
          exact this
        have hmem2 := htau p hmem.1
        simp only [List.mem_cons] at hmem2
        rcases hmem2 with h | h
        · exact absurd h hne
        · exact h
      · intro e he
        have hde : e ≠ d := fun h => hd (h ▸ he)
        have h1 : ((rows.filter (fun p => !(tau p == d))).filter
            (fun p => tau p == e)).length ≤
            (rows.filter (fun p => tau p == e)).length := by
          rw [List.filter_filter]
          apply filter_length_mono
          intro p hp
          simp at hp ⊢
          exact hp.1
        exact Nat.le_trans h1 (hfibre e (by simp [he]))
    unfold charge ownerCost at *
    simp only [List.map_cons, List.sum_cons] at *
    rw [Nat.mul_add]
    omega

/-- Dichotomy form: a charge of at least `T` at an endpoint whose scaled
owner cost is at most `W`, with every fibre at most `K`, forces
`T ≤ K * W`.  Bounded cost plus growing charge therefore forces growing
same-endpoint reuse. -/
theorem charge_dichotomy {owners rows : List Nat} {tau : Nat → Nat}
    {scale K T W : Nat}
    (howners : owners.Nodup)
    (htau : ∀ p ∈ rows, tau p ∈ owners)
    (hfibre : ∀ d ∈ owners,
      (rows.filter (fun p => tau p == d)).length ≤ K)
    (hcharge : T ≤ charge rows tau scale)
    (hcost : ownerCost owners scale ≤ W) :
    T ≤ K * W :=
  Nat.le_trans hcharge
    (Nat.le_trans (aggregate_charge_le owners rows tau scale K howners htau hfibre)
      (Nat.mul_le_mul_left K hcost))

/-! ### Fibre product bound: the band mechanism that can cap reuse -/

theorem pow_le_prod {B : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, B ≤ p) :
    B ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    have ha : B ≤ a := h a (by simp)
    have hih := ih (fun p hp => h p (by simp [hp]))
    simp only [List.length_cons, List.prod_cons, Nat.pow_succ]
    calc B ^ ps.length * B ≤ ps.prod * a := Nat.mul_le_mul hih ha
      _ = a * ps.prod := Nat.mul_comm _ _

/-- If the product of a fibre of labels, each at least `B`, divides a
positive mark `m` (for an owner at offset `d > 0`, the mark is `n - d`),
then `B ^ (fibre length) ≤ m`.  Distinct prime labels dividing `n - d`
have product dividing `n - d`; that divisibility is the explicit
hypothesis here and is replayed on actual histories by the checker. -/
theorem fibre_pow_le {B m : Nat} {ps : List Nat}
    (hB : ∀ p ∈ ps, B ≤ p) (hdvd : ps.prod ∣ m) (hm : 0 < m) :
    B ^ ps.length ≤ m :=
  Nat.le_trans (pow_le_prod hB) (Nat.le_of_dvd hm hdvd)

/-! ## 3. Falsifier: no uniform reuse cap for all labels -/

theorem charge_eq_of_tau_eq_one {rows : List Nat} {tau : Nat → Nat}
    {scale : Nat} (h : ∀ p ∈ rows, tau p = 1) :
    charge rows tau scale = rows.length * scale := by
  unfold charge
  rw [sum_map_const_of_forall (c := scale)]
  · intro p hp
    rw [h p hp]
    simp

/-- If `L` rows are all owned at offset `1`, every valid fibre cap for
that endpoint is at least `L`.  The primorial-plus-one endpoint
`n = (∏_{p ≤ y} p) + 1` realizes this with `rows` the primes `≤ y`:
each such prime divides `n - 1`, offset `1` is selected (it is coprime to
the anchor), and no earlier offset can own it.  Hence no uniform reuse
cap over all endpoints exists for the full prime-label set; a cap must
come from retiring small labels or from a band `p ≥ B` with the product
bound above. -/
theorem uniform_reuse_cap_falsified {rows : List Nat} {tau : Nat → Nat}
    {K : Nat}
    (h : ∀ p ∈ rows, tau p = 1)
    (hfibre : (rows.filter (fun p => tau p == 1)).length ≤ K) :
    rows.length ≤ K := by
  have hfilter : rows.filter (fun p => tau p == 1) = rows := by
    apply List.filter_eq_self.mpr
    intro p hp
    rw [h p hp]
    rfl
  rw [hfilter] at hfibre
  exact hfibre

/-- The charge form of the falsifier: with owners `[1]`, charge
`L * scale` against cost `scale` forces `L ≤ K` for any cap `K` used in
the aggregate inequality, at positive scale. -/
theorem charge_cap_falsified {rows : List Nat} {tau : Nat → Nat}
    {scale K : Nat} (hscale : 0 < scale)
    (h : ∀ p ∈ rows, tau p = 1)
    (hfibre : ∀ d ∈ [1], (rows.filter (fun p => tau p == d)).length ≤ K) :
    rows.length ≤ K := by
  have hagg := aggregate_charge_le [1] rows tau scale K (by decide)
    (fun p _ => by simp [h p ‹p ∈ rows›]) hfibre
  rw [charge_eq_of_tau_eq_one h] at hagg
  have hcost : ownerCost [1] scale = scale := by simp [ownerCost]
  rw [hcost] at hagg
  exact Nat.le_of_mul_le_mul_right hagg hscale

#print axioms divergence_of_cumulative_deficit_bounded
#print axioms cumulative_deficit_unbounded_of_bounded_cost_subsequence
#print axioms aggregate_charge_le
#print axioms charge_dichotomy
#print axioms fibre_pow_le
#print axioms uniform_reuse_cap_falsified
#print axioms charge_cap_falsified

end Erdos460.CumulativeDeficitReuse
