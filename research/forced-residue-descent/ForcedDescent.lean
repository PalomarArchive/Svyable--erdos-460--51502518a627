import Init
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ForcedDescent

/-- Prime-free equivalent of self-roughness on positive marks. -/
def Forced (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ ∀ p, 2 ≤ p → p ≤ d → ¬ p ∣ n-d

def LeastBlocker (n d p : Nat) : Prop :=
  2 ≤ p ∧ p ≤ d ∧ p ∣ n-d ∧
  ∀ r, 2 ≤ r → r < p → ¬ r ∣ n-d

def Step (n d r : Nat) : Prop :=
  ∃ p, LeastBlocker n d p ∧ r = d % p

/-- All earlier marks, including the anchor, rather than selected marks. -/
theorem forced_iff_all_earlier {n d : Nat} (hd : 0 < d) (hn : d < n) :
    Forced n d ↔ ∀ a, a < d → Nat.Coprime (n-d) (n-a) := by
  constructor
  · intro h a ha
    unfold Nat.Coprime
    let g := Nat.gcd (n-d) (n-a)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    by_cases he : g = 1
    · exact he
    · have hg2 : 2 ≤ g := by omega
      have hgd : g ∣ d-a := by
        have hh := Nat.dvd_sub (Nat.gcd_dvd_right (n-d) (n-a))
          (Nat.gcd_dvd_left (n-d) (n-a))
        rwa [show n-a-(n-d)=d-a by omega] at hh
      have hle := Nat.le_of_dvd (by omega : 0 < d-a) hgd
      exact False.elim (h.2.2 g hg2 (by omega) (Nat.gcd_dvd_left _ _))
  · intro h
    refine ⟨hd,hn,?_⟩
    intro p hp hpd hpm
    have hpa : p ∣ n-(d-p) := by
      have hh := Nat.dvd_add hpm (Nat.dvd_refl p)
      rwa [show n-d+p=n-(d-p) by omega] at hh
    have hc := h (d-p) (by omega)
    have hg := Nat.dvd_gcd hpm hpa
    rw [hc] at hg
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega

theorem least_exists {n d : Nat}
    (h : ∃ p, 2 ≤ p ∧ p ≤ d ∧ p ∣ n-d) :
    ∃ p, LeastBlocker n d p := by
  obtain ⟨p,h2,hpd,hdiv⟩ := h
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases he : ∃ r, 2 ≤ r ∧ r < p ∧ r ∣ n-d
    · obtain ⟨r,hr2,hrp,hrd⟩ := he
      exact ih r hrp hr2 (by omega) hrd
    · refine ⟨p,h2,hpd,hdiv,?_⟩
      intro r hr2 hrp hrd
      exact he ⟨r,hr2,hrp,hrd⟩

theorem least_unique {n d p q : Nat}
    (hp : LeastBlocker n d p) (hq : LeastBlocker n d q) : p = q := by
  by_cases h : p < q
  · exact False.elim (hq.2.2.2 p hp.1 h hp.2.2.1)
  · by_cases h' : q < p
    · exact False.elim (hp.2.2.2 q hq.1 h' hq.2.2.1)
    · omega

theorem step_unique {n d r s : Nat} (hr : Step n d r) (hs : Step n d s) : r=s := by
  obtain ⟨p,hp,rfl⟩ := hr
  obtain ⟨q,hq,rfl⟩ := hs
  rw [least_unique hp hq]

/-- Every descent step more than halves the offset, without a parity
or anchor-eligibility assumption. -/
theorem step_halves {n d r : Nat} (h : Step n d r) : 2*r < d := by
  obtain ⟨p,hp,rfl⟩ := h
  have hp2 := hp.1
  have hlt := Nat.mod_lt d (by omega : 0 < p)
  have hdiv := Nat.div_pos hp.2.1 (by omega : 0 < p)
  have hmul : p ≤ p*(d/p) := by
    simpa using Nat.mul_le_mul_left p (show 1 ≤ d/p by omega)
  have he := Nat.mod_add_div d p
  omega

inductive Ends (n : Nat) : Nat → Nat → Prop
  | anchor : Ends n 0 0
  | forced {d : Nat} : Forced n d → Ends n d d
  | next {d r t : Nat} : Step n d r → Ends n r t → Ends n d t

theorem terminal_exists {n d : Nat} (hd : d < n) : ∃ r, Ends n d r := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h0 : d=0
    · subst d; exact ⟨0,Ends.anchor⟩
    · by_cases hf : Forced n d
      · exact ⟨d,Ends.forced hf⟩
      · have he : ∃ p, 2 ≤ p ∧ p ≤ d ∧ p ∣ n-d := by
          classical
          by_cases he : ∃ p, 2 ≤ p ∧ p ≤ d ∧ p ∣ n-d
          · exact he
          · exact False.elim (hf ⟨by omega,hd,fun p h2 hle hdiv => he ⟨p,h2,hle,hdiv⟩⟩)
        obtain ⟨p,hp⟩ := least_exists he
        have hs : Step n d (d%p) := ⟨p,hp,rfl⟩
        have hh := step_halves hs
        obtain ⟨r,hr⟩ := ih (d%p) (by omega) (by omega)
        exact ⟨r,Ends.next hs hr⟩

theorem terminal_kind {n d r : Nat} (h : Ends n d r) : r=0 ∨ Forced n r := by
  induction h with
  | anchor => exact Or.inl rfl
  | forced hf => exact Or.inr hf
  | next _ _ ih => exact ih

theorem no_step_forced {n d r : Nat} (hf : Forced n d) (hs : Step n d r) : False := by
  obtain ⟨p,hp,_⟩ := hs
  exact hf.2.2 p hp.1 hp.2.1 hp.2.2.1

theorem terminal_unique {n d r s : Nat} (hr : Ends n d r) (hs : Ends n d s) : r=s := by
  induction hr generalizing s with
  | anchor =>
    cases hs with
    | anchor => rfl
    | forced h => have := h.1; omega
    | next h _ => have := step_halves h; omega
  | forced hf =>
    cases hs with
    | anchor => rfl
    | forced _ => rfl
    | next h _ => exact False.elim (no_step_forced hf h)
  | next h hr ih =>
    cases hs with
    | anchor => have := step_halves h; omega
    | forced hf => exact False.elim (no_step_forced hf h)
    | next h' hs =>
      have he := step_unique h h'
      subst he
      exact ih hs

/-- Explicit progression and endpoint: no CRT or existence theorem. -/
def demand (i : Nat) : Nat := 6*i+5
def pack : Nat → Nat
  | 0 => 1
  | k+1 => pack k * demand k
def endpoint (k : Nat) : Nat := 1+pack k*pack k

theorem pack_pos (k : Nat) : 0 < pack k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by unfold demand; omega)

theorem demand_dvd_pack {i k : Nat} (hi : i < k) : demand i ∣ pack k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pack]
    by_cases he : i=k
    · subst i; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem pack_mod6 (k : Nat) : pack k % 6 = 1 ∨ pack k % 6 = 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pack, Nat.mul_mod]
    have hd : demand k % 6 = 5 := by unfold demand; omega
    rw [hd]
    rcases ih with h|h
    · rw [h]; decide
    · rw [h]; decide

theorem endpoint_mod6 (k : Nat) : endpoint k % 6 = 2 := by
  unfold endpoint
  rw [Nat.add_mod, Nat.mul_mod]
  rcases pack_mod6 k with h|h
  · rw [h]
  · rw [h]

theorem strict_demand {i k : Nat} (hi : i < k) :
    demand i * demand i < endpoint k := by
  have hle := Nat.le_of_dvd (pack_pos k) (demand_dvd_pack hi)
  have hh := Nat.mul_le_mul hle hle
  unfold endpoint
  omega

theorem eligible_demand {i k : Nat} (hi : i < k) :
    Nat.Coprime (endpoint k-demand i) (endpoint k) := by
  have hpos : 0 < demand i := by unfold demand; omega
  have hsq := strict_demand hi
  have hle : demand i ≤ demand i * demand i := by
    simpa using Nat.mul_le_mul_left (demand i) (show 1 ≤ demand i by omega)
  have hdn : demand i < endpoint k := by omega
  unfold Nat.Coprime
  let g := Nat.gcd (endpoint k-demand i) (endpoint k)
  have hg1 : g ∣ endpoint k := Nat.gcd_dvd_right _ _
  have hg2 : g ∣ endpoint k-demand i := Nat.gcd_dvd_left _ _
  have hgd : g ∣ demand i := by
    have hh := Nat.dvd_sub hg1 hg2
    rwa [show endpoint k-(endpoint k-demand i)=demand i by omega] at hh
  have hgp := Nat.dvd_trans hgd (demand_dvd_pack hi)
  have hgm : g ∣ pack k*pack k := Nat.dvd_trans hgp (Nat.dvd_mul_right _ _)
  have hgu : g ∣ 1 := by
    have hh := Nat.dvd_sub hg1 hgm
    rwa [show endpoint k-pack k*pack k=1 by unfold endpoint; omega] at hh
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgle := Nat.le_of_dvd (by decide : 0 < 1) hgu
  change g=1
  omega

theorem demand_to_anchor {i k : Nat} (hi : i < k) :
    Ends (endpoint k) (demand i) 0 := by
  have hsq := strict_demand hi
  have hpos : 0 < demand i := by unfold demand; omega
  have hle : demand i ≤ demand i * demand i := by
    simpa using Nat.mul_le_mul_left (demand i) (show 1 ≤ demand i by omega)
  have hdn : demand i < endpoint k := by omega
  have hn := endpoint_mod6 k
  have hd : demand i % 6 = 5 := by unfold demand; omega
  have h3 : 3 ∣ endpoint k-demand i := Nat.dvd_of_mod_eq_zero (by omega)
  have h2 : ¬ 2 ∣ endpoint k-demand i := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hb : LeastBlocker (endpoint k) (demand i) 3 := by
    refine ⟨by decide,by unfold demand; omega,h3,?_⟩
    intro r hr hr3
    have he : r=2 := by omega
    simpa [he] using h2
  have hs : Step (endpoint k) (demand i) 2 := ⟨3,hb,by omega⟩
  have hb2 : LeastBlocker (endpoint k) 2 2 := by
    refine ⟨by decide,by decide,Nat.dvd_of_mod_eq_zero (by omega),?_⟩
    intro r hr hlt; omega
  exact Ends.next hs (Ends.next ⟨2,hb2,by decide⟩ Ends.anchor)

/-- The anchor sink is not just one possible tie-breaking outcome. -/
theorem sink_unique {i k r : Nat} (hi : i<k)
    (h : Ends (endpoint k) (demand i) r) : r=0 :=
  terminal_unique h (demand_to_anchor hi)

/-- Arbitrarily many actual anchor-eligible offsets in the strict
small band descend to the anchor, on one explicit endpoint. -/
theorem strict_anchor_sink (k : Nat) :
    ∀ i, i<k → demand i*demand i<endpoint k ∧
      Nat.Coprime (endpoint k-demand i) (endpoint k) ∧
      Ends (endpoint k) (demand i) 0 ∧
      ¬ Forced (endpoint k) (demand i) := by
  intro i hi
  have hs := demand_to_anchor hi
  refine ⟨strict_demand hi,eligible_demand hi,hs,?_⟩
  intro hf
  have he := terminal_unique (Ends.forced hf) hs
  unfold demand at he
  omega

/-- Primality in core Lean. Every least blocker is prime, so the
prime-free predicate is exactly the rough condition on strict offsets. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ r, r ∣ p → r=1 ∨ r=p

theorem least_prime {n d p : Nat} (hp : LeastBlocker n d p) : Prime p := by
  refine ⟨hp.1,?_⟩
  intro r hr
  by_cases h1 : r=1
  · exact Or.inl h1
  · right
    have hpos : 0 < p := by have := hp.1; omega
    have hle := Nat.le_of_dvd hpos hr
    by_cases h0 : r=0
    · subst r
      simp at hr
      omega
    · by_cases he : r=p
      · exact he
      · exact False.elim (hp.2.2.2 r (by omega) (by omega)
          (Nat.dvd_trans hr hp.2.2.1))

theorem forced_iff_rough {n d : Nat} (hd : 0<d) (hn : d<n) :
    Forced n d ↔ ∀ p, Prime p → p ∣ n-d → d<p := by
  constructor
  · intro hf p hp hpd
    by_cases hh : p ≤ d
    · exact False.elim (hf.2.2 p hp.1 hh hpd)
    · omega
  · intro hr
    refine ⟨hd,hn,?_⟩
    intro p hp hle hdiv
    obtain ⟨q,hq⟩ := least_exists ⟨p,hp,hle,hdiv⟩
    have hh := hr q (least_prime hq) hq.2.2.1
    have hle' := hq.2.1
    omega

/-- Actual reciprocal weights, not a floating point proxy. -/
def mass (k : Nat) : Rat :=
  ((List.range k).map fun i => (1:Rat)/(demand i : Rat)).sum

theorem sum_lower {xs : List Nat} {w : Nat → Rat} {c : Rat}
    (h : ∀ i ∈ xs, c ≤ w i) :
    (xs.length : Rat)*c ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp [Rat.zero_mul]
  | cons i xs ih =>
    simp only [List.length_cons,Rat.natCast_add,List.map_cons,List.sum_cons]
    rw [Rat.add_mul]
    change (xs.length : Rat)*c + (1:Rat)*c ≤ w i + (xs.map w).sum
    rw [Rat.one_mul,Rat.add_comm ((xs.length : Rat)*c) c]
    have ha := h i (by simp)
    have hb := ih (fun j hj => h j (by simp [hj]))
    exact Rat.le_trans (Rat.add_le_add_right.mpr ha) (Rat.add_le_add_left.mpr hb)

theorem reciprocal_antitone {a b : Nat} (ha : 0<a) (hab : a≤b) :
    (1:Rat)/(b:Rat) ≤ (1:Rat)/(a:Rat) := by
  have hap : 0 < (a:Rat) := Rat.natCast_pos.mpr ha
  have hbp : 0 < (b:Rat) := Rat.natCast_pos.mpr (by omega)
  have han : (a:Rat) ≠ 0 := fun he => by rw [he] at hap; exact (by decide : ¬ (0:Rat)<0) hap
  have hbn : (b:Rat) ≠ 0 := fun he => by rw [he] at hbp; exact (by decide : ¬ (0:Rat)<0) hbp
  have hnon : 0 ≤ (1:Rat)/(b:Rat) := Rat.le_of_lt ((Rat.lt_div_iff hbp).mpr (by simp [Rat.zero_mul]; decide))
  apply Rat.le_of_mul_le_mul_left (c:=(a:Rat)) _ hap
  rw [Rat.mul_comm (a:Rat) ((1:Rat)/(a:Rat)),Rat.div_mul_cancel han]
  calc
    _ = (1:Rat)/(b:Rat)*(a:Rat) := Rat.mul_comm _ _
    _ ≤ (1:Rat)/(b:Rat)*(b:Rat) :=
      Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hab) hnon
    _ = 1 := Rat.div_mul_cancel hbn

theorem block_lower {L : Nat} (hL : 0<L) :
    (1:Rat)/12 ≤ ((List.range L).map fun i => (1:Rat)/(demand (L+i):Rat)).sum := by
  have h := sum_lower (xs:=List.range L) (w:=fun i => (1:Rat)/(demand (L+i):Rat))
    (c:=(1:Rat)/((12*L:Nat):Rat)) (by
      intro i hi
      have hilt := List.mem_range.mp hi
      apply reciprocal_antitone
      · unfold demand; omega
      · unfold demand; omega)
  rw [List.length_range] at h
  have hB : (0:Rat)<((12*L:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have hBn : ((12*L:Nat):Rat) ≠ 0 := fun he => by rw [he] at hB; exact (by decide : ¬ (0:Rat)<0) hB
  have heq : (L:Rat)*((1:Rat)/((12*L:Nat):Rat)) = (1:Rat)/12 := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right (c:=((12*L:Nat):Rat)) _ hB
      rw [Rat.mul_assoc,Rat.div_mul_cancel hBn,Rat.mul_one,Rat.natCast_mul]
      rw [← Rat.mul_assoc ((1:Rat)/12),show ((1:Rat)/12)*((12:Nat):Rat) = 1 from Rat.div_mul_cancel (by decide),Rat.one_mul]
      exact Rat.le_refl
    · apply Rat.le_of_mul_le_mul_right (c:=((12*L:Nat):Rat)) _ hB
      rw [Rat.mul_assoc (L:Rat),Rat.div_mul_cancel hBn,Rat.mul_one,Rat.natCast_mul]
      rw [← Rat.mul_assoc ((1:Rat)/12),show ((1:Rat)/12)*((12:Nat):Rat) = 1 from Rat.div_mul_cancel (by decide),Rat.one_mul]
      exact Rat.le_refl
  rw [heq] at h
  exact h

theorem mass_double {L : Nat} (hL : 0<L) :
    mass L + (1:Rat)/12 ≤ mass (L+L) := by
  unfold mass
  rw [List.range_add,List.map_append,List.sum_append,List.map_map]
  exact Rat.add_le_add_left.mpr (block_lower hL)

theorem dyadic_mass (k : Nat) : (k:Rat)/12 ≤ mass (2^k) := by
  induction k with
  | zero =>
    have hz : (0:Rat)/12 = 0 := by rw [Rat.div_def,Rat.zero_mul]
    simp [mass,demand,hz,Rat.zero_add,Rat.add_zero]
    exact Rat.le_of_lt ((Rat.lt_div_iff (by decide : (0:Rat)<5)).mpr (by rw [Rat.zero_mul]; decide))
  | succ k ih =>
    have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have hh := mass_double hp
    rw [Nat.pow_succ,show (2:Nat)^k*2=2^k+2^k by omega]
    have hsum : (k:Rat)/12 + (1:Rat)/12 ≤ mass (2^k) + (1:Rat)/12 := Rat.add_le_add_right.mpr ih
    have he : ((k+1:Nat):Rat)/12 = (k:Rat)/12 + (1:Rat)/12 := by
      rw [Rat.natCast_add]
      apply Rat.le_antisymm
      · apply Rat.le_of_mul_le_mul_right (c:=(12:Rat)) _ (by decide)
        rw [Rat.div_mul_cancel (by decide),Rat.add_mul,Rat.div_mul_cancel (by decide),Rat.div_mul_cancel (by decide)]
        change (k:Rat)+1 ≤ (k:Rat)+1
        exact Rat.le_refl
      · apply Rat.le_of_mul_le_mul_right (c:=(12:Rat)) _ (by decide)
        rw [Rat.div_mul_cancel (by decide),Rat.add_mul,Rat.div_mul_cancel (by decide),Rat.div_mul_cancel (by decide)]
        change (k:Rat)+1 ≤ (k:Rat)+1
        exact Rat.le_refl
    rw [he]
    exact Rat.le_trans hsum hh

/-- For arbitrarily large prescribed rational mass C (integer threshold),
all terms of the witness mass are strict-small-band, anchor-eligible,
nonforced, and have the unique terminal anchor. This is NOT a bounded
forced-weight subsequence. -/
theorem unbounded_anchor_sink (C : Nat) :
    ∃ k, (C:Rat) ≤ mass k ∧
      ∀ i, i<k → demand i*demand i<endpoint k ∧
        Nat.Coprime (endpoint k-demand i) (endpoint k) ∧
        Ends (endpoint k) (demand i) 0 ∧ ¬ Forced (endpoint k) (demand i) := by
  refine ⟨2^(12*C),?_,strict_anchor_sink _⟩
  have hh := dyadic_mass (12*C)
  rw [Rat.natCast_mul] at hh
  change (12:Rat)*(C:Rat)/12 ≤ mass (2^(12*C)) at hh
  rw [Rat.mul_comm (12:Rat),Rat.mul_div_cancel (by decide)] at hh
  exact hh

/-- Explicitly separate arbitrarily large endpoints from arbitrarily
large mass: both quantifiers are witnessed by one endpoint. -/
theorem pow_two_ge_succ (k : Nat) : k+1 ≤ (2:Nat)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem demand_injective {i j : Nat} (h : demand i=demand j) : i=j := by
  unfold demand at h
  omega

theorem unbounded_sink_at_large_endpoint (N C : Nat) :
    ∃ k, N ≤ endpoint k ∧ (C:Rat) ≤ mass k ∧
      (∀ i, i<k → demand i*demand i<endpoint k ∧
        Nat.Coprime (endpoint k-demand i) (endpoint k) ∧
        Ends (endpoint k) (demand i) 0 ∧ ¬ Forced (endpoint k) (demand i)) ∧
      (∀ i j, demand i=demand j → i=j) := by
  let B := C+N+1
  let k := 2^(12*B)
  have hk : 12*B+1 ≤ k := pow_two_ge_succ (12*B)
  have hN : N ≤ endpoint k := by
    have hs := strict_demand (i:=k-1) (k:=k) (by omega)
    have hd : k ≤ demand (k-1) := by unfold demand; omega
    have hsq : demand (k-1) ≤ demand (k-1)*demand (k-1) := by
      simpa using Nat.mul_le_mul_left (demand (k-1))
        (show 1 ≤ demand (k-1) by unfold demand; omega)
    dsimp [B] at hk
    omega
  have hh := dyadic_mass (12*B)
  rw [Rat.natCast_mul] at hh
  change (12:Rat)*(B:Rat)/12 ≤ mass k at hh
  rw [Rat.mul_comm (12:Rat),Rat.mul_div_cancel (by decide)] at hh
  have hc : (C:Rat) ≤ (B:Rat) := Rat.natCast_le_natCast.mpr (by dsimp [B]; omega)
  exact ⟨k,hN,Rat.le_trans hc hh,strict_anchor_sink k,fun _ _ he => demand_injective he⟩

/-- Positive forced control, strict boundary, and anchor endpoint. -/
theorem forced_one {n : Nat} (hn : 1<n) : Forced n 1 := by
  refine ⟨by decide,hn,?_⟩
  intro p hp hle; omega

theorem boundary_controls : Ends 32 0 0 ∧ Forced 32 1 ∧
    ¬ Forced 32 32 ∧ ¬ Forced 32 0 := by
  exact ⟨Ends.anchor,forced_one (by decide),fun h => (by omega : ¬ 32<32) h.2.1,
    fun h => (by omega : ¬ 0<0) h.1⟩

/-- Adjacent even endpoints: the same offset remains strictly below
sqrt(n) and anchor-eligible, but its descent changes from anchor
sink to a positive forced root. The n=32 obstruction has least
blockers 3 then 2; no heuristic search is involved. -/
theorem endpoint_perturbation :
    Nat.Coprime (32-5) 32 ∧ Nat.Coprime (34-5) 34 ∧
    5*5<32 ∧ 5*5<34 ∧ Ends 32 5 0 ∧ Forced 34 5 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · have hb : LeastBlocker 32 5 3 := by
      refine ⟨by decide,by decide,by decide,?_⟩
      intro r hr hlt
      have he : r=2 := by omega
      subst r; decide
    have hb2 : LeastBlocker 32 2 2 := by
      refine ⟨by decide,by decide,by decide,?_⟩
      intro r hr hlt; omega
    exact Ends.next ⟨3,hb,by decide⟩ (Ends.next ⟨2,hb2,by decide⟩ Ends.anchor)
  · refine ⟨by decide,by decide,?_⟩
    intro p hp hle
    have he : p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases he with he|he|he|he <;> subst p <;> decide

#print axioms forced_iff_all_earlier
#print axioms least_exists
#print axioms step_halves
#print axioms terminal_exists
#print axioms terminal_kind
#print axioms terminal_unique
#print axioms strict_demand
#print axioms eligible_demand
#print axioms demand_to_anchor
#print axioms sink_unique
#print axioms strict_anchor_sink
#print axioms least_prime
#print axioms forced_iff_rough
#print axioms reciprocal_antitone
#print axioms block_lower
#print axioms dyadic_mass
#print axioms unbounded_anchor_sink
#print axioms unbounded_sink_at_large_endpoint
#print axioms boundary_controls
#print axioms endpoint_perturbation
end Erdos460.ForcedDescent
