import DeadlineEnvelope
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ExactQuestions
open Erdos460.Acquisition
open Erdos460.DeadlineEnvelope

/-- The exact anchored reciprocal sum, with strict positive support. -/
noncomputable def S (n : Nat) : Rat := greedyCost n (selected n)

def Unanchored (n : Nat) (U : Nat → Prop) : Prop :=
  ∀ d, U d ↔ 0 < d ∧ d < n ∧
    ∀ a, a < d → U a → Nat.Coprime (n-d) (n-a)

def unanchoredSet (n d : Nat) : Prop :=
  0 < d ∧ selected (n-1) (d-1)

noncomputable def unanchoredS (n : Nat) : Rat := greedyCost n (unanchoredSet n)

theorem shift_rule {n : Nat} {A : Nat → Prop} (h : Greedy n A) :
    Unanchored (n+1) (fun d => 0 < d ∧ A (d-1)) := by
  intro d
  constructor
  · rintro ⟨hd,ha⟩
    obtain ⟨hlt,hcop⟩ := (h (d-1)).mp ha
    refine ⟨hd,by omega,?_⟩
    intro a had hs
    have h := hcop (a-1) (by omega) hs.2
    rwa [show n-(d-1)=n+1-d by omega,show n-(a-1)=n+1-a by have := hs.1; omega] at h
  · rintro ⟨hd,hn,hcop⟩
    refine ⟨hd,(h (d-1)).mpr ⟨by omega,?_⟩⟩
    intro a ha hs
    have hh := hcop (a+1) (by omega) ⟨by omega,by simpa using hs⟩
    rwa [show n+1-d=n-(d-1) by omega,show n+1-(a+1)=n-a by omega] at hh

theorem unanchored_greedy (n : Nat) : Unanchored n (unanchoredSet n) := by
  cases n with
  | zero =>
    intro d
    constructor
    · intro h
      have hh := (selected_greedy 0 (d-1)).mp h.2
      omega
    · intro h
      omega
  | succ n =>
    change Unanchored (n+1) (fun d => 0 < d ∧ selected n (d-1))
    exact shift_rule (selected_greedy n)

theorem unanchored_unique {n : Nat} {A B : Nat → Prop}
    (ha : Unanchored n A) (hb : Unanchored n B) : A = B := by
  funext d
  apply propext
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [ha d,hb d]
    constructor
    · rintro ⟨hd,hn,hc⟩
      exact ⟨hd,hn,fun a had hba => hc a had ((ih a had).mpr hba)⟩
    · rintro ⟨hd,hn,hc⟩
      exact ⟨hd,hn,fun a had haa => hc a had ((ih a had).mp haa)⟩

def recip (d : Nat) : Rat := (1 : Rat) / (d : Rat)

theorem recip_nonnegative (d : Nat) : 0 ≤ recip d := by
  have he : recip d = Rat.divInt 1 (Int.ofNat d) := by
    rw [Rat.divInt_eq_div]
    rfl
  rw [he]
  exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)

theorem recip_decreasing {d e : Nat} (hd : 0 < d) (hde : d ≤ e) :
    recip e ≤ recip d := by
  have hp : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr hd
  have hq : (0 : Rat) < (e : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_of_lt_of_le hd hde)
  have hle : (d : Rat) ≤ (e : Rat) := Rat.natCast_le_natCast.mpr hde
  have hi : (0 : Rat) < (e : Rat)⁻¹ := Rat.inv_pos.mpr hq
  unfold recip
  rw [Rat.div_def,Rat.div_def,Rat.one_mul,Rat.one_mul]
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)]
  have hh := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hi)
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hq)] at hh

theorem recip_shift_double {d : Nat} (hd : 0 < d) : recip d ≤ 2 * recip (d+1) := by
  have hp : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr hd
  have he : (0 : Rat) < ((d+1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by omega : 0 < d+1)
  have hc : ((d+1 : Nat) : Rat) ≤ ((2*d : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  rw [Rat.natCast_mul] at hc
  change ((d+1 : Nat) : Rat) ≤ 2 * (d : Rat) at hc
  unfold recip
  rw [Rat.div_def,Rat.div_def,Rat.one_mul,Rat.one_mul]
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp),Rat.mul_assoc,Rat.mul_comm ((↑(d+1) : Rat)⁻¹) (↑d)]
  apply Rat.le_of_mul_le_mul_right _ he
  rw [Rat.mul_assoc,Rat.mul_assoc (↑d : Rat),Rat.inv_mul_cancel _ (Rat.ne_of_gt he),Rat.mul_one,Rat.one_mul]
  exact hc

private theorem harmonic_cons (d : Nat) (ds : List Nat) :
    harmonic (d::ds) = recip d + harmonic ds := rfl

theorem harmonic_nonnegative (ds : List Nat) : 0 ≤ harmonic ds := by
  induction ds with
  | nil => exact Rat.le_refl
  | cons d ds ih =>
    rw [harmonic_cons]
    exact Rat.add_nonneg (recip_nonnegative d) ih

theorem harmonic_filter_le (xs : List Nat) (P Q : Nat → Bool)
    (h : ∀ d ∈ xs, P d = true → Q d = true) :
    harmonic (xs.filter P) ≤ harmonic (xs.filter Q) := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons d xs ih =>
    have hi := ih (fun e he => h e (List.mem_cons_of_mem d he))
    by_cases hp : P d = true
    · rw [List.filter_cons_of_pos hp,List.filter_cons_of_pos (h d (by simp) hp)]
      rw [harmonic_cons,harmonic_cons]
      exact Rat.add_le_add_left.mpr hi
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : Q d = true
      · rw [List.filter_cons_of_pos hq,harmonic_cons]
        have hh := (Rat.add_le_add_right (c:=harmonic (xs.filter Q))).mpr (recip_nonnegative d)
        rw [Rat.zero_add] at hh
        exact Rat.le_trans hi hh
      · rw [List.filter_cons_of_neg hq]
        exact hi

theorem harmonic_filter_partition (xs : List Nat) (P Q : Nat → Bool)
    (h : ∀ d ∈ xs, P d = true → Q d = false) :
    harmonic (xs.filter P) + harmonic (xs.filter Q) =
      harmonic (xs.filter (fun d => P d || Q d)) := by
  induction xs with
  | nil => simp [harmonic,Rat.zero_add]
  | cons d xs ih =>
    have hi := ih (fun e he => h e (List.mem_cons_of_mem d he))
    by_cases hp : P d = true
    · have hq := h d (by simp) hp
      rw [List.filter_cons_of_pos hp,List.filter_cons_of_neg (by simp [hq]),
        List.filter_cons_of_pos (by simp [hp]),harmonic_cons,harmonic_cons,Rat.add_assoc,hi]
    · by_cases hq : Q d = true
      · rw [List.filter_cons_of_neg hp,List.filter_cons_of_pos hq,
          List.filter_cons_of_pos (by simp [hq]),harmonic_cons,harmonic_cons]
        rw [← Rat.add_assoc,Rat.add_comm (harmonic (xs.filter P)) (recip d),Rat.add_assoc,hi]
      · rw [List.filter_cons_of_neg hp,List.filter_cons_of_neg hq,
          List.filter_cons_of_neg (by simp [hp,hq])]
        exact hi

private theorem shifted_bounds (ds : List Nat) (h : ∀ d ∈ ds, 0 < d) :
    harmonic (ds.map Nat.succ) ≤ harmonic ds ∧
      harmonic ds ≤ 2 * harmonic (ds.map Nat.succ) := by
  induction ds with
  | nil => simp [harmonic,Rat.mul_zero]
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨hl,hu⟩ := ih (fun e he => h e (List.mem_cons_of_mem d he))
    simp only [List.map_cons,harmonic_cons]
    constructor
    · exact Rat.le_trans (Rat.add_le_add_right.mpr (recip_decreasing hd (by omega)))
        (Rat.add_le_add_left.mpr hl)
    · rw [Rat.mul_add]
      exact Rat.le_trans (Rat.add_le_add_right.mpr (recip_shift_double hd))
        (Rat.add_le_add_left.mpr hu)

theorem shifted_support {n : Nat} :
    greedySupport (n+1) (unanchoredSet (n+1)) =
      ((List.range n).filter (fun d => @decide (selected n d) (Classical.propDecidable _))).map Nat.succ := by
  classical
  unfold greedySupport
  rw [List.range_succ_eq_map,List.filter_cons_of_neg (by simp),List.filter_map]
  congr 1
  apply List.filter_congr
  intro d _
  simp [unanchoredSet]

theorem shift_cost_identity {n : Nat} (hn : 0 < n) :
    unanchoredS (n+1) = 1 + harmonic ((greedySupport n (selected n)).map Nat.succ) := by
  classical
  unfold unanchoredS greedyCost
  rw [shifted_support]
  have hz := greedy_zero (selected_greedy n) hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [List.range_succ_eq_map]
  simp only [List.filter_cons,decide_eq_true_eq,hz,ite_true,List.map_cons,harmonic_cons]
  rw [show recip (Nat.succ 0) = 1 by
    simp [recip,Rat.div_def]
    exact Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)]
  congr 2
  unfold greedySupport
  rw [List.range_succ_eq_map,List.filter_cons_of_neg (by simp)]
  simp only [List.filter_map]
  congr 1

theorem shift_cost_bounds {n : Nat} (hn : 0 < n) :
    S n ≤ 2 * unanchoredS (n+1) ∧ unanchoredS (n+1) ≤ 1 + S n := by
  classical
  have hb := shifted_bounds (greedySupport n (selected n)) (by
    intro d hd
    unfold greedySupport at hd
    have hh := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at hh
    exact hh.1)
  rw [shift_cost_identity hn]
  change harmonic _ ≤ 2*(1+harmonic _) ∧ 1+harmonic _ ≤ 1+harmonic _
  refine ⟨?_,Rat.add_le_add_left.mpr hb.1⟩
  apply Rat.le_trans hb.2
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
  have hh := (Rat.add_le_add_right (c:=harmonic ((greedySupport n (selected n)).map Nat.succ))).mpr (by decide : (0 : Rat) ≤ 1)
  simpa [Rat.zero_add] using hh

def Diverges (f : Nat → Rat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → (C : Rat) ≤ f n

def BoundedLate (f : Nat → Rat) : Prop :=
  ∃ C : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧ ¬ (C : Rat) ≤ f n

def BoundedSequence (f : Nat → Rat) : Prop :=
  ∃ C : Nat, ∃ seq : Nat → Nat, (∀ k, k ≤ seq k) ∧
    ∀ k, ¬ (C : Rat) ≤ f (seq k)

theorem bounded_iff_not_diverges (f : Nat → Rat) : BoundedLate f ↔ ¬ Diverges f := by
  classical
  constructor
  · rintro ⟨C,hC⟩ hd
    obtain ⟨N,hN⟩ := hd C
    obtain ⟨n,hn,hbad⟩ := hC N
    exact hbad (hN n hn)
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro C
    apply Classical.byContradiction
    intro hC
    apply hn
    refine ⟨C,fun N => ?_⟩
    apply Classical.byContradiction
    intro hN
    apply hC
    refine ⟨N,fun n hn => ?_⟩
    apply Classical.byContradiction
    intro hb
    exact hN ⟨n,hn,hb⟩

theorem bounded_sequence_iff (f : Nat → Rat) : BoundedSequence f ↔ BoundedLate f := by
  classical
  constructor
  · rintro ⟨C,s,hs,hb⟩
    exact ⟨C,fun N => ⟨s N,hs N,hb N⟩⟩
  · rintro ⟨C,h⟩
    exact ⟨C,fun k => Classical.choose (h k),
      fun k => (Classical.choose_spec (h k)).1,
      fun k => (Classical.choose_spec (h k)).2⟩

theorem anchored_exact_target : Diverges S ↔ GreedyDivergence := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn A ha
    rw [greedy_unique ha (selected_greedy n)]
    exact hN n hn
  · intro h C
    obtain ⟨N,hN⟩ := h C
    exact ⟨N,fun n hn => hN n hn _ (selected_greedy n)⟩

theorem shift_divergence_iff : Diverges S ↔ Diverges unanchoredS := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (2*C)
    refine ⟨max 1 N+1,?_⟩
    intro m hm
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hn : 1 ≤ n := by omega
    have hcost := (shift_cost_bounds hn).1
    have hh := Rat.le_trans (hN n (by omega)) hcost
    rw [Rat.natCast_mul] at hh
    exact Rat.le_of_mul_le_mul_left hh (by decide : (0:Rat)<2)
  · intro h C
    obtain ⟨N,hN⟩ := h (C+1)
    refine ⟨max N 1,?_⟩
    intro n hn
    have hcost := (shift_cost_bounds (by omega : 0<n)).2
    have hh := Rat.le_trans (hN (n+1) (by omega)) hcost
    rw [Rat.natCast_add,Rat.add_comm (↑C : Rat)] at hh
    exact Rat.add_le_add_left.mp hh

theorem shift_bounded_iff : BoundedSequence S ↔ BoundedSequence unanchoredS := by
  rw [bounded_sequence_iff,bounded_sequence_iff,bounded_iff_not_diverges,
    bounded_iff_not_diverges,shift_divergence_iff]

/-- Exact deep roughness; the unit mark satisfies the universal
condition vacuously, never by a spurious prime factor convention. -/
def Deep (n F d : Nat) : Prop := ∀ p, Prime p → p ∣ n-d → F*d < p

theorem deep_forced {n F d : Nat} (hd : d < n) (hF : 1 ≤ F) (hr : Deep n F d) :
    selected n d := by
  apply (selected_greedy n d).mpr
  refine ⟨hd,?_⟩
  intro a ha _
  apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
  intro p hp hpd hpa
  have hg := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d)=d-a by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0 < d-a) hg
  have hlarge := hr p hp hpd
  have hFd : d ≤ F*d := by
    simpa using Nat.mul_le_mul_right d hF
  omega

noncomputable def filterWeight (n : Nat) (P : Nat → Prop) : Rat :=
  open Classical in
  harmonic ((List.range n).filter fun d => decide (0 < d ∧ P d))

/-- The forced term T, strictly d²<n. -/
noncomputable def T (n : Nat) : Rat := filterWeight n (fun d => d*d < n ∧ Deep n 1 d)

theorem forced_T_le (n : Nat) : T n ≤ S n := by
  classical
  unfold T S filterWeight greedyCost greedySupport
  apply harmonic_filter_le
  intro d hd hh
  simp only [decide_eq_true_eq] at hh
  obtain ⟨hp,_,hdeep⟩ := hh
  exact decide_eq_true ⟨hp,deep_forced (List.mem_range.mp hd) (by decide) hdeep⟩

noncomputable def lower (n L : Nat) : Rat :=
  filterWeight n (fun d => d < L ∧ selected n d)

noncomputable def deep (n L F D : Nat) : Rat :=
  filterWeight n (fun d => L ≤ d ∧ d ≤ D ∧ Deep n F d)

noncomputable def joint (n L F D : Nat) : Rat := lower n L + deep n L F D

theorem joint_le (n L F D : Nat) (hF : 1 ≤ F) : joint n L F D ≤ S n := by
  classical
  unfold joint lower deep filterWeight S greedyCost greedySupport
  rw [harmonic_filter_partition _ _ _ (by
    intro d _ h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.1
    simp [show ¬ L ≤ d by omega])]
  apply harmonic_filter_le
  intro d hd hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with hl | hu
  · obtain ⟨hp,_,hs⟩ := hl
    exact decide_eq_true ⟨hp,hs⟩
  · obtain ⟨hp,_,_,hr⟩ := hu
    exact decide_eq_true ⟨hp,deep_forced (List.mem_range.mp hd) hF hr⟩

theorem joint_bounded_same_endpoint {n L F D C : Nat} (hF : 1 ≤ F)
    (h : ¬ (C : Rat) ≤ S n) : ¬ (C : Rat) ≤ joint n L F D :=
  fun hc => h (Rat.le_trans hc (joint_le n L F D hF))

theorem divergence_of_forced (h : Diverges T) : Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (forced_T_le n)⟩

theorem divergence_of_joint {L F D : Nat → Nat} (hF : ∀ n, 1 ≤ F n)
    (h : Diverges (fun n => joint n (L n) (F n) (D n))) : Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (joint_le n _ _ _ (hF n))⟩

/-- A bounded uniform remainder suffices. Its existence at the
analytic cutoffs is not assumed or established by this finite core. -/
theorem joint_equiv_of_bounded_remainder {L F D : Nat → Nat}
    (hF : ∀ n, 1 ≤ F n) (E : Nat)
    (herror : ∀ n, S n ≤ (E : Rat) + joint n (L n) (F n) (D n)) :
    Diverges S ↔ Diverges (fun n => joint n (L n) (F n) (D n)) := by
  refine ⟨?_,divergence_of_joint hF⟩
  intro h C
  obtain ⟨N,hN⟩ := h (E+C)
  refine ⟨N,?_⟩
  intro n hn
  have hh := Rat.le_trans (hN n hn) (herror n)
  rw [Rat.natCast_add] at hh
  exact Rat.add_le_add_left.mp hh

/-- Exact primorial endpoint restriction, not an arbitrary wheel
multiple. Quantifiers refer to the endpoint itself. -/
noncomputable def primorial (Y : Nat) : Nat :=
  open Classical in
  ((List.range (Y+1)).filter fun p => decide (Prime p)).prod

def PrimorialDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ Y, N ≤ primorial Y → (C : Rat) ≤ S (primorial Y)

def PrimorialBounded : Prop :=
  ∃ C : Nat, ∀ N : Nat, ∃ Y, N ≤ primorial Y ∧ ¬ (C : Rat) ≤ S (primorial Y)

theorem full_to_primorial (h : Diverges S) : PrimorialDivergence := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun Y hY => hN (primorial Y) hY⟩

theorem primorial_bounded_refutes_full (h : PrimorialBounded) : ¬ Diverges S := by
  apply (bounded_iff_not_diverges S).mp
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun N => by
    obtain ⟨Y,hY,hb⟩ := hC N
    exact ⟨primorial Y,hY,hb⟩⟩

/-- New causal lower envelope, strict d²<n and no averaging. -/
noncomputable def deadlineT (n k : Nat) : Rat :=
  filterWeight n (fun d => d*d < n ∧ ForcedFrom n (deadlineUpper n k) d)

theorem deadline_T_le (n k : Nat) : deadlineT n k ≤ S n := by
  classical
  unfold deadlineT filterWeight S greedyCost greedySupport
  apply harmonic_filter_le
  intro d _ hh
  simp only [decide_eq_true_eq] at hh
  obtain ⟨hp,_,hf⟩ := hh
  let tau := owner n (selected n)
  have hl : Ledger n tau := schedule_to_ledger (greedy_to_schedule (selected_greedy n))
  have hs := deadline_lower_sound hl k hf
  exact decide_eq_true ⟨hp,(greedy_iff_fresh (selected_greedy n) d).mpr hs⟩

theorem deadline_divergence_suffices {k : Nat → Nat}
    (h : Diverges (fun n => deadlineT n (k n))) : Diverges S := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => Rat.le_trans (hN n hn) (deadline_T_le n (k n))⟩

/-- A fixed finite prefix can be suppressed at arbitrarily large
actual endpoints. This is not a bounded-full-sum construction. -/
def factorial : Nat → Nat
  | 0 => 1
  | k+1 => factorial k * (k+1)

theorem factorial_positive (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by omega)

theorem dvd_factorial {d k : Nat} (hd : 0 < d) (hdk : d ≤ k) :
    d ∣ factorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : d = k+1
    · rw [he,factorial]
      exact Nat.dvd_mul_left _ _
    · rw [factorial]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem fixed_prefix_one {n D : Nat} (hD : 1 ≤ D) (hn : D < n)
    (hw : ∀ d, 1 < d → d ≤ D → d ∣ n) :
    ∀ d, 0 < d → d ≤ D → (selected n d ↔ d=1) := by
  intro d hd hle
  constructor
  · intro hs
    by_cases he : d=1
    · exact he
    · have hdn := hw d (by omega) hle
      have hmark := Nat.dvd_sub hdn (Nat.dvd_refl d)
      have hg := selected_greedy n
      have hz := greedy_zero hg (by omega)
      have hc := ((hg d).mp hs).2 0 hd hz
      rw [Nat.sub_zero] at hc
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by omega : 1<d) hmark hdn hc)
  · intro he
    subst d
    exact deep_forced (by omega) (by decide : 1 ≤ 1)
      (fun p hp _ => by have := hp.1; omega)

theorem arbitrary_large_fixed_prefix (D N : Nat) (hD : 1 ≤ D) :
    ∃ n, N ≤ n ∧ D < n ∧
      ∀ d, 0 < d → d ≤ D → (selected n d ↔ d=1) := by
  let n := factorial (D+1) * (N+1)
  have hpos := factorial_positive (D+1)
  have hfac : D+1 ≤ factorial (D+1) :=
    Nat.le_of_dvd hpos (dvd_factorial (by omega) (by omega))
  have hn1 : D+1 ≤ n := Nat.le_trans hfac (Nat.le_mul_of_pos_right _ (by omega))
  have hn2 : N+1 ≤ n := Nat.le_mul_of_pos_left _ hpos
  refine ⟨n,by omega,by omega,fixed_prefix_one hD (by omega) ?_⟩
  intro d hd hle
  exact Nat.dvd_trans (dvd_factorial (by omega) (by omega)) (Nat.dvd_mul_right _ _)

private theorem member_dvd_prod {p : Nat} {xs : List Nat} (h : p ∈ xs) :
    p ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons q qs ih =>
    rw [List.mem_cons] at h
    rw [List.prod_cons]
    rcases h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

private theorem prod_positive (xs : List Nat) (h : ∀ p ∈ xs, 0 < p) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h p (by simp)) (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

theorem primorial_positive (Y : Nat) : 0 < primorial Y := by
  classical
  unfold primorial
  apply prod_positive
  intro p hp
  have hh := (List.mem_filter.mp hp).2
  have hprime : Prime p := of_decide_eq_true hh
  have := hprime.1
  omega

theorem prime_dvd_primorial {p Y : Nat} (hp : Prime p) (hY : p ≤ Y) :
    p ∣ primorial Y := by
  classical
  unfold primorial
  apply member_dvd_prod
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true hp⟩

theorem primorial_succ_mono (Y : Nat) : primorial Y ≤ primorial (Y+1) := by
  classical
  unfold primorial
  rw [List.range_succ (n:=Y+1),List.filter_append,List.prod_append]
  apply Nat.le_mul_of_pos_right
  apply prod_positive
  intro p hp
  have hprime : Prime p := of_decide_eq_true (List.mem_filter.mp hp).2
  have := hprime.1
  omega

theorem primorial_mono {X Y : Nat} (h : X ≤ Y) : primorial X ≤ primorial Y := by
  induction Y with
  | zero =>
    have he : X=0 := by omega
    rw [he]
    exact Nat.le_refl _
  | succ Y ih =>
    by_cases he : X=Y+1
    · rw [he]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (primorial_succ_mono Y)

theorem primorial_unbounded (N : Nat) : ∃ Y, N ≤ primorial Y := by
  have hpos := primorial_positive N
  obtain ⟨p,hp,hdiv⟩ := prime_factor (by omega : 1 < primorial N+1)
  have hlarge : N < p := by
    by_cases hle : p ≤ N
    · have hh := Nat.dvd_sub hdiv (prime_dvd_primorial hp hle)
      rw [show primorial N+1-primorial N=1 by omega,Nat.dvd_one] at hh
      have := hp.1
      omega
    · omega
  exact ⟨p,Nat.le_trans (by omega)
    (Nat.le_of_dvd (primorial_positive p) (prime_dvd_primorial hp (Nat.le_refl p)))⟩

theorem primorial_cutoff_equiv :
    PrimorialDivergence ↔ Diverges (fun Y => S (primorial Y)) := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    obtain ⟨Y,hY⟩ := primorial_unbounded N
    exact ⟨Y,fun k hk => hN k (Nat.le_trans hY (primorial_mono hk))⟩
  · intro h C
    obtain ⟨Y,hY⟩ := h C
    refine ⟨primorial Y+1,fun k hk => hY k ?_⟩
    by_cases hle : Y ≤ k
    · exact hle
    · have hh := primorial_mono (by omega : k ≤ Y)
      omega

theorem rough_forced_from {n d : Nat} {U : Nat → Prop}
    (hd : 0 < d) (hn : d < n) (hr : Deep n 1 d) :
    ForcedFrom n U d := by
  have hs := deep_forced hn (by decide) hr
  have hg := selected_greedy n
  have hz := greedy_zero hg (by omega)
  refine ⟨⟨hd,hn,by simpa using ((hg d).mp hs).2 0 hd hz⟩,?_⟩
  intro p hp hpd a _ had _ hpa
  have hgap := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d)=d-a by omega] at hgap
  have hle := Nat.le_of_dvd (by omega : 0 < d-a) hgap
  have hlarge := hr p hp hpd
  simp only [Nat.one_mul] at hlarge
  omega

theorem forced_T_le_deadline (n k : Nat) : T n ≤ deadlineT n k := by
  classical
  unfold T deadlineT filterWeight
  apply harmonic_filter_le
  intro d hd h
  simp only [decide_eq_true_eq] at h
  simp only [decide_eq_true_eq]
  exact ⟨h.1,h.2.1,rough_forced_from h.1 (List.mem_range.mp hd) h.2.2⟩

/-- A fixed shallow-depth analytic gate; not an assertion of its truth. -/
def OneRoundDeadlineDivergence : Prop := Diverges (fun n => deadlineT n 1)

theorem one_round_deadline_implies_full (h : OneRoundDeadlineDivergence) :
    Diverges S := deadline_divergence_suffices h

/-- All necessary bounds hold at the very same endpoints and for the
same budget; no density or separate minimizing sequences enter. -/
theorem bounded_same_sequence_all {L F D k : Nat → Nat}
    (hF : ∀ n, 1 ≤ F n) (h : BoundedSequence S) :
    ∃ C : Nat, ∃ seq : Nat → Nat, (∀ i, i ≤ seq i) ∧
      ∀ i, ¬ (C : Rat) ≤ S (seq i) ∧
        ¬ (C : Rat) ≤ T (seq i) ∧
        ¬ (C : Rat) ≤ deadlineT (seq i) (k (seq i)) ∧
        ¬ (C : Rat) ≤ joint (seq i) (L (seq i)) (F (seq i)) (D (seq i)) := by
  obtain ⟨C,seq,hs,hb⟩ := h
  refine ⟨C,seq,hs,fun i => ⟨hb i,?_,?_,?_⟩⟩
  · intro ht
    exact hb i (Rat.le_trans ht (forced_T_le (seq i)))
  · intro ht
    exact hb i (Rat.le_trans ht (deadline_T_le (seq i) (k (seq i))))
  · exact joint_bounded_same_endpoint (hF _) (hb i)

#print axioms one_round_deadline_implies_full
#print axioms bounded_same_sequence_all

#print axioms fixed_prefix_one
#print axioms arbitrary_large_fixed_prefix
#print axioms primorial_positive
#print axioms prime_dvd_primorial
#print axioms primorial_unbounded
#print axioms primorial_cutoff_equiv
#print axioms forced_T_le_deadline

#print axioms shift_rule
#print axioms unanchored_greedy
#print axioms unanchored_unique
#print axioms recip_shift_double
#print axioms shifted_support
#print axioms shift_cost_identity
#print axioms shift_cost_bounds
#print axioms bounded_iff_not_diverges
#print axioms bounded_sequence_iff
#print axioms anchored_exact_target
#print axioms shift_divergence_iff
#print axioms shift_bounded_iff
#print axioms deep_forced
#print axioms forced_T_le
#print axioms joint_le
#print axioms joint_bounded_same_endpoint
#print axioms divergence_of_forced
#print axioms divergence_of_joint
#print axioms joint_equiv_of_bounded_remainder
#print axioms full_to_primorial
#print axioms primorial_bounded_refutes_full
#print axioms deadline_T_le
#print axioms deadline_divergence_suffices

end Erdos460.ExactQuestions
