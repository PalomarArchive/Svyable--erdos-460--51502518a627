import AcquisitionFixedPoint

namespace Erdos460.SeedRetirement
open Erdos460.Acquisition

def hit (n p j : Nat) : Nat := n % p + j*p
def cofactor (n p j : Nat) : Nat := n/p-j

theorem hit_factor {n p j : Nat} (hj : j < n/p) :
    n-hit n p j = p*cofactor n p j := by
  unfold hit cofactor
  rw [Nat.mul_sub, Nat.mul_comm p j]
  have h := Nat.mod_add_div n p
  have hh := Nat.mul_le_mul_left p (Nat.le_of_lt hj)
  rw [Nat.mul_comm p j] at hh
  omega

theorem prime_coprime_distinct {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0 < p)).mpr
  intro r hr hrp hrq
  have ep : r = p := (hp.2 r hrp).resolve_left (by have := hr.1; omega)
  have eq : r = q := (hq.2 r hrq).resolve_left (by have := hr.1; omega)
  exact hne (ep.symm.trans eq)

/-- A late designated prime has an actual earlier blocker in its cofactor.
The blocker is either an anchor divisor (and divides the OFFSET too)
or a genuine positive owner. No primorial or parity hypothesis. -/
theorem cofactor_seed_or_positive {n p j Z : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hj : j < n/p)
    (hd : 0 < hit n p j) (hdn : hit n p j < n)
    (hlate : hit n p j < tau p)
    (hr : ∀ q, Prime q → q ∣ cofactor n p j → Z < q) :
    ∃ q, Prime q ∧ q ≠ p ∧ q ∣ cofactor n p j ∧ Z < q ∧
      tau q < hit n p j ∧
      ((tau q = 0 ∧ q ∣ n ∧ q ∣ hit n p j) ∨
        (0 < tau q ∧ ¬ q ∣ n)) := by
  have hpd : p ∣ n-hit n p j := by
    rw [hit_factor hj]
    exact Nat.dvd_mul_right _ _
  obtain ⟨q,hq,hne,hqd,hqt⟩ := delayed_predecessor h hdn hp hpd hlate
  have hqc : q ∣ cofactor n p j := by
    rw [hit_factor hj] at hqd
    exact (prime_coprime_distinct hq hp hne).dvd_of_dvd_mul_left hqd
  have h0 := anchor_owner (ledger_to_schedule h) (by omega : 0 < n) hq
  refine ⟨q,hq,hne,hqc,hr q hq hqc,hqt,?_⟩
  by_cases hz : tau q = 0
  · have hqn := h0.mp hz
    have hgap := Nat.dvd_sub hqn hqd
    rw [show n-(n-hit n p j) = hit n p j by omega] at hgap
    exact Or.inl ⟨hz,hqn,hgap⟩
  · exact Or.inr ⟨by omega,fun hqn => hz (h0.mpr hqn)⟩

theorem same_prime_two_slots_impossible {n p q i j J : Nat}
    (hij : i < j) (hj : j < n/p) (hspan : j-i ≤ J) (hq : J < q)
    (hi : q ∣ cofactor n p i) (hd : q ∣ cofactor n p j) : False := by
  have h := Nat.dvd_sub hi hd
  rw [show cofactor n p i-cofactor n p j = j-i by unfold cofactor; omega] at h
  have hh := Nat.le_of_dvd (by omega : 0 < j-i) h
  omega

/-- Exact deadline restriction: only the suffix of the j-window after
floor(b/(2P)) can be billed to an owner at b. -/
theorem chronological_slot_floor {n p P j b : Nat}
    (hp : 0 < p) (hpP : p ≤ 2*P) (hb : b < hit n p j) :
    b/(2*P) ≤ j := by
  have hP : 0 < 2*P := by omega
  have hr := Nat.mod_lt n hp
  have hh : hit n p j < (j+1)*p := by
    unfold hit
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hmul := Nat.mul_le_mul_left (j+1) hpP
  have ht : b < (j+1)*(2*P) := by omega
  have he : b/(2*P) < j+1 := (Nat.div_lt_iff_lt_mul hP).mpr ht
  omega

theorem suffix_card {J k : Nat} {js : List Nat}
    (hn : js.Nodup) (h : ∀ j ∈ js, k ≤ j ∧ j < J) :
    js.length ≤ J-k := by
  let f := fun j : Nat => j-k
  have hnd : (js.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro a b ha hb hne he
    have ha' := h a ha
    have hb' := h b hb
    dsimp [f] at he
    omega
  have hsub : js.map f ⊆ List.range (J-k) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have hh := h j hj
    rw [List.mem_range]
    dsimp [f]
    omega
  simpa only [List.length_map,List.length_range] using hnd.length_le_of_subset hsub

theorem chronological_window_card {n p P J b : Nat} {js : List Nat}
    (hp : 0 < p) (hpP : p ≤ 2*P) (hn : js.Nodup)
    (h : ∀ j ∈ js, j < J ∧ b < hit n p j) :
    js.length ≤ J-b/(2*P) := by
  apply suffix_card hn
  intro j hj
  exact ⟨chronological_slot_floor hp hpP (h j hj).2,(h j hj).1⟩

/-- All positive offsets in a seed's progression have distinct positive
quotients; no artificial +1 row at offset zero. -/
theorem seed_hit_card {n q H : Nat} {ds : List Nat}
    (_hq : 0 < q) (hqn : q ∣ n) (hH : H < n) (hn : ds.Nodup)
    (h : ∀ d ∈ ds, 0 < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ H/q := by
  have hdvd : ∀ d ∈ ds, q ∣ d := by
    intro d hd
    have hh := h d hd
    have he := Nat.dvd_sub hqn hh.2.2
    rwa [show n-(n-d)=d by omega] at he
  let f := fun d : Nat => d/q-1
  have hf : ∀ d ∈ ds, 0 < d/q ∧ d/q ≤ H/q := by
    intro d hd
    have hh := h d hd
    have hle := Nat.div_le_div_right hh.2.1 (c:=q)
    have he := Nat.div_mul_cancel (hdvd d hd)
    refine ⟨?_,hle⟩
    by_cases hz : d/q=0
    · rw [hz,Nat.zero_mul] at he
      omega
    · exact Nat.pos_of_ne_zero hz
  have hnd : (ds.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro a b ha hb hne he
    have ha' := hf a ha
    have hb' := hf b hb
    dsimp [f] at he
    have heq : a/q=b/q := by omega
    have haeq := Nat.div_mul_cancel (hdvd a ha)
    have hbeq := Nat.div_mul_cancel (hdvd b hb)
    rw [heq,hbeq] at haeq
    exact hne haeq.symm
  have hsub : ds.map f ⊆ List.range (H/q) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    have hh := hf d hd
    rw [List.mem_range]
    dsimp [f]
    omega
  simpa only [List.length_map,List.length_range] using hnd.length_le_of_subset hsub

def weightedMass (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => w d + weightedMass w ds

theorem weighted_card_cap (w : Nat → Nat) (C : Nat) :
    ∀ ds : List Nat, (∀ d ∈ ds, w d ≤ C) → weightedMass w ds ≤ ds.length*C
  | [], _ => by simp [weightedMass]
  | d::ds,h => by
    have hd := h d (by simp)
    have hs := weighted_card_cap w C ds (fun x hx => h x (by simp [hx]))
    simp only [weightedMass,List.length_cons,Nat.succ_mul]
    omega

/-- Scaled integer row-mass form of the seed incidence budget. The
row cap includes all target labels on that row, not a false injection. -/
theorem weighted_seed_capacity {n q H C : Nat} {ds : List Nat}
    (w : Nat → Nat) (hq : 0 < q) (hqn : q ∣ n) (hH : H < n)
    (hn : ds.Nodup) (h : ∀ d ∈ ds, 0 < d ∧ d ≤ H ∧ q ∣ n-d)
    (hc : ∀ d ∈ ds, w d ≤ C) :
    weightedMass w ds ≤ (H/q)*C :=
  Nat.le_trans (weighted_card_cap w C ds hc)
    (Nat.mul_le_mul_right C (seed_hit_card hq hqn hH hn h))

/-- Finite demand-to-capacity residual. All quantities may be scaled
rational masses. No mean or pointwise analytic estimate is asserted. -/
theorem residual_deficit {demand seed near small large : Nat}
    (hcover : demand ≤ seed+near+small+large) :
    demand-(seed+near+small) ≤ large := by omega

/-- Transport an actual late, rough, seed-free slot window into distinct
positive chronological blocker labels. The upper label threshold is
an explicit hypothesis, not proved from finite bookkeeping. -/
theorem distinct_positive_family {n p J Z R : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hZ : J ≤ Z)
    (js : List Nat) (hnd : js.Nodup)
    (hslot : ∀ j ∈ js, j < J ∧ j < n/p ∧ 0 < hit n p j ∧
      hit n p j < n ∧ hit n p j < tau p)
    (hrough : ∀ j ∈ js, ∀ q, Prime q → q ∣ cofactor n p j → Z < q)
    (hseed : ∀ j ∈ js, ∀ q, Prime q → q ∣ cofactor n p j → ¬ q ∣ n)
    (hsmall : ∀ j ∈ js, ∀ q, Prime q → q ∣ cofactor n p j →
      0 < tau q → tau q < hit n p j → R*q < p) :
    ∃ f : Nat → Nat, (∀ j ∈ js, Prime (f j) ∧ f j ≠ p ∧
      f j ∣ cofactor n p j ∧ Z < f j ∧
      0 < tau (f j) ∧ tau (f j) < hit n p j ∧ R*f j < p) ∧
      (js.map f).Nodup := by
  classical
  have hex : ∀ j ∈ js, ∃ q, Prime q ∧ q ≠ p ∧ q ∣ cofactor n p j ∧
      Z < q ∧ 0 < tau q ∧ tau q < hit n p j ∧ R*q < p := by
    intro j hj
    obtain ⟨_,hji,hpos,hdn,hlt⟩ := hslot j hj
    obtain ⟨q,hq,hne,hqc,hqZ,hqt,hs⟩ :=
      cofactor_seed_or_positive h hp hji hpos hdn hlt (hrough j hj)
    rcases hs with ⟨_,hqn,_⟩ | ⟨hposq,_⟩
    · exact False.elim (hseed j hj q hq hqc hqn)
    · exact ⟨q,hq,hne,hqc,hqZ,hposq,hqt,hsmall j hj q hq hqc hposq hqt⟩
  let f (j : Nat) := if hj : j ∈ js then Classical.choose (hex j hj) else 0
  have hf : ∀ j ∈ js, Prime (f j) ∧ f j ≠ p ∧ f j ∣ cofactor n p j ∧
      Z < f j ∧ 0 < tau (f j) ∧ tau (f j) < hit n p j ∧ R*f j < p := by
    intro j hj
    simpa only [f,dite_eq_left hj] using Classical.choose_spec (hex j hj)
  refine ⟨f,hf,?_⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
  intro i j hi hj hne he
  obtain ⟨_,_,hdi,hZi,_,_,_⟩ := hf i hi
  obtain ⟨_,_,hdj,hZj,_,_,_⟩ := hf j hj
  have hj' := hslot j hj
  have hi' := hslot i hi
  by_cases hij : i < j
  · exact same_prime_two_slots_impossible hij hj'.2.1
      (by omega : j-i ≤ J) (by omega : J < f i) hdi (he ▸ hdj)
  · have hji : j < i := by omega
    exact same_prime_two_slots_impossible hji hi'.2.1
      (by omega : i-j ≤ J) (by omega : J < f j) hdj (he ▸ hdi)

/-- If every allowed blocker belongs to a proposed pool, its cardinality
must pay all distinct rough slots, without assuming different owners. -/
theorem positive_pool_pays_slots {js pool : List Nat} {f : Nat → Nat}
    (hnd : (js.map f).Nodup) (hp : ∀ j ∈ js, f j ∈ pool) :
    js.length ≤ pool.length := by
  have hs : js.map f ⊆ pool := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact hp j hj
  simpa only [List.length_map] using hnd.length_le_of_subset hs

#print axioms distinct_positive_family
#print axioms positive_pool_pays_slots
#print axioms hit_factor
#print axioms prime_coprime_distinct
#print axioms cofactor_seed_or_positive
#print axioms same_prime_two_slots_impossible
#print axioms chronological_slot_floor
#print axioms suffix_card
#print axioms chronological_window_card
#print axioms seed_hit_card
#print axioms weighted_card_cap
#print axioms weighted_seed_capacity
#print axioms residual_deficit
end Erdos460.SeedRetirement
