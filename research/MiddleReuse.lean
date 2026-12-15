import research.ScaleReuse

/-! Actual middle-band reuse with an arbitrarily prescribed least prime. -/
namespace Erdos460.Packed.Reuse
open Erdos460.Acquisition
open Classical

def fac : Nat → Nat
  | 0 => 1
  | t+1 => (t+1)*fac t

theorem fac_pos (t : Nat) : 0 < fac t := by
  induction t with
  | zero => decide
  | succ t ih => exact Nat.mul_pos (Nat.succ_pos t) ih

theorem fac_dvd {q t : Nat} (hq : 0 < q) (ht : q ≤ t) : q ∣ fac t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [fac]
    by_cases h : q = t+1
    · subst q; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem one_in {n : Nat} {S : Nat → Prop} (hn : 1 < n) (hs : Greedy n S) : S 1 := by
  apply (hs 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  apply (coprime_iff_no_common_prime (show 0 < n-1 by omega)).mpr
  intro p hp hp1 hp0
  have h := Nat.dvd_sub hp0 hp1
  rw [show n-a-(n-1) = 1 by omega] at h
  have := Nat.dvd_one.mp h
  have := hp.1
  omega

def base (p : Nat) := fac p + 1
def hit (p i : Nat) := 1 + base p * (p + fac p*i)
def Endpoint (p m A : Nat) := base p ^ (m*(2*A))

theorem mod_one {p q : Nat} (h : 1 < q) (hl : q ≤ p) (e : Nat) :
    base p ^ e % q = 1 := by
  have hb : base p % q = 1 := by
    rw [base,Nat.add_mod,Nat.mod_eq_zero_of_dvd (fac_dvd (by omega) hl),
      Nat.mod_eq_of_lt h,Nat.zero_add,Nat.mod_eq_of_lt h]
  rw [Nat.pow_mod,hb,Nat.one_pow,Nat.mod_eq_of_lt h]

theorem factors {p q e i : Nat} (hq : 1 < q) (hl : q ≤ p)
    (hd : hit p i < base p ^ e) :
    q ∣ base p ^ e - hit p i ↔ q ∣ p := by
  have hv : q ∣ base p ^ e - 1 := by
    have he := Nat.mod_add_div (base p ^ e) q
    rw [mod_one hq hl] at he
    exact ⟨base p ^ e / q, by omega⟩
  have hi : 1 ≤ hit p i := Nat.le_add_right _ _
  rw [show base p ^ e - hit p i = base p ^ e - 1 - (hit p i - 1) by omega,
    Nat.dvd_sub_iff_right (by omega) hv]
  rw [hit,Nat.add_sub_cancel_left]
  have hb : base p % q = 1 := by simpa using mod_one hq hl 1
  have hmod : (base p * (p + fac p*i)) % q = p % q := by
    have hv' := Nat.dvd_trans (fac_dvd (show 0 < q by omega) hl) (Nat.dvd_mul_right (fac p) i)
    rw [Nat.mul_mod,hb,Nat.one_mul,Nat.mod_mod,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hv',Nat.add_zero,Nat.mod_mod]
  exact ⟨fun h => Nat.dvd_of_mod_eq_zero (hmod ▸ Nat.mod_eq_zero_of_dvd h),
    fun h => Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd h))⟩

theorem anchor_ok {p i e : Nat} (hd : hit p i < base p ^ e) :
    Nat.Coprime (base p ^ e - hit p i) (base p ^ e) := by
  have h : Nat.Coprime (hit p i) (base p) := by
    apply (coprime_iff_no_common_prime (show 0 < hit p i by unfold hit; omega)).mpr
    intro q hq hqd hqb
    have hdv := Nat.dvd_sub hqd (Nat.dvd_trans hqb (Nat.dvd_mul_right (base p) (p+fac p*i)))
    rw [hit,Nat.add_sub_cancel] at hdv
    have := Nat.dvd_one.mp hdv
    have := hq.1
    omega
  apply (coprime_iff_no_common_prime (Nat.sub_pos_of_lt hd)).mpr
  intro q hq hqm hqn
  have hqd := (Nat.dvd_sub_iff_right (Nat.le_of_lt hd) hqn).mp hqm
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqd hqn (h.pow_right e)

def Suppressed (n p A : Nat) (S : Nat → Prop) (d : Nat) :=
  Eligible n d ∧ n ≤ d^(2*A) ∧ d^A < n ∧ 1 < d ∧ S 1 ∧ ¬ S d ∧
    p ∣ n-1 ∧ p ∣ n-d ∧ ∀ q, Prime q → q ∣ n-d → p ≤ q

theorem actual_hit {p i e A : Nat} {S : Nat → Prop} (hp : Prime p)
    (hs : Greedy (base p ^ e) S) (hd : hit p i < base p ^ e)
    (hlo : base p ^ e ≤ hit p i ^ (2*A)) (hhi : hit p i ^ A < base p ^ e) :
    Suppressed (base p ^ e) p A S (hit p i) := by
  have hp1 := hp.1
  have hb : 0 < base p := Nat.succ_pos _
  have ht : 1 < hit p i := Nat.lt_add_of_pos_right (Nat.mul_pos hb (by omega))
  have ho := one_in (by omega) hs
  have he := Nat.mod_add_div (base p ^ e) p
  rw [mod_one hp1 (Nat.le_refl _) e] at he
  have hv : p ∣ base p ^ e - 1 := ⟨base p ^ e / p,by omega⟩
  have hv' := (factors hp1 (Nat.le_refl _) hd).mpr (Nat.dvd_refl _)
  refine ⟨⟨by omega,hd,anchor_ok hd⟩,hlo,hhi,ht,ho,?_,hv,hv',?_⟩
  · intro h
    exact Nat.not_coprime_of_dvd_of_dvd hp1 hv' hv (greedy_pairwise hs h ho (by omega))
  · intro q hq hqd
    by_cases h : p ≤ q
    · exact h
    have := hp.2 q ((factors hq.1 (by omega) hd).mp hqd)
    have := hq.1
    omega

theorem hit_mono (p : Nat) {i j : Nat} (h : i < j) : hit p i < hit p j := by
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (fac_pos p)) p)
    (show 0 < base p from Nat.succ_pos _)) _

theorem hit_range {i : Nat} (hi : 0 < i) (p : Nat) :
    i ≤ hit p i ∧ hit p i ≤ hit p 1 * i := by
  have hb : 0 < base p := Nat.succ_pos _
  have ht := Nat.le_mul_of_pos_left i (fac_pos p)
  have hu := Nat.le_mul_of_pos_left (p+fac p*i) hb
  have hv := Nat.mul_le_mul_left (base p) (Nat.le_mul_of_pos_right p hi)
  rw [Nat.mul_add] at hu
  unfold hit
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_add,
    Nat.add_mul,Nat.mul_assoc (base p) p i,Nat.mul_assoc (base p) (fac p) i]
  omega

theorem bill_step {p i : Nat} {T : Nat → Prop} (h : T (hit p i)) :
    total (hit p i) (bill T) + w (hit p i) ≤ total (hit p (i+1)) (bill T) := by
  have ht := extend (f := bill T) (Nat.succ_le_of_lt (hit_mono p (Nat.lt_succ_self i))) (bill_nn T)
  rwa [total,show bill T (hit p i) = w (hit p i) by simp [bill,h]] at ht

theorem interval_payment {p u : Nat} {T : Nat → Prop} (hu : 0 < u)
    (h : ∀ i, u ≤ i → i < 2*u → T (hit p i)) (j : Nat) (hj : j ≤ u) :
    total (hit p u) (bill T) + (j:Rat)*w (hit p 1 * (2*u)) ≤
      total (hit p (u+j)) (bill T) := by
  induction j with
  | zero => simp [Rat.add_zero]
  | succ j ih =>
    have hi := ih (by omega)
    have hb := bill_step (h (u+j) (by omega) (by omega))
    have hp := hit_range (show 0 < u+j by omega) p
    have hw := wmono (show 0 < hit p (u+j) by omega)
      (Nat.le_trans hp.2 (Nat.mul_le_mul_left _ (show u+j ≤ 2*u by omega)))
    rw [← Nat.add_assoc,Rat.natCast_add]
    grind

theorem full_block {p u : Nat} {T : Nat → Prop} (hu : 0 < u)
    (h : ∀ i, u ≤ i → i < 2*u → T (hit p i)) :
    total (hit p u) (bill T) + w (hit p 1 * 2) ≤ total (hit p (2*u)) (bill T) := by
  have hp : 0 < hit p 1 := (hit_range (show 0 < 1 by decide) p).1
  have eq : (u:Rat)*w (hit p 1 * (2*u)) = w (hit p 1 * 2) := by
    have ha := cancel (Nat.mul_pos hp (Nat.mul_pos (by decide : 0 < 2) hu))
    have hb := cancel (Nat.mul_pos hp (by decide : 0 < 2))
    rw [Rat.natCast_mul,Rat.natCast_mul] at ha
    rw [Rat.natCast_mul] at hb
    have hc := Rat.natCast_pos.mpr (Nat.mul_pos hp (by decide : 0 < 2))
    rw [Rat.natCast_mul] at hc
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_left _ hc; grind
    · apply Rat.le_of_mul_le_mul_left _ hc; grind
  have hh := interval_payment hu h u (Nat.le_refl _)
  rwa [eq,← Nat.two_mul] at hh

theorem many_blocks {p x : Nat} {T : Nat → Prop} (hx : 0 < x) (k : Nat)
    (h : ∀ i, x ≤ i → i < 2^k*x → T (hit p i)) :
    (k:Rat)*w (hit p 1 * 2) ≤ total (hit p (2^k*x)) (bill T) := by
  induction k with
  | zero =>
    rw [show ((0:Nat):Rat) = 0 by rfl,Rat.zero_mul]
    exact nonneg (fun _ _ => bill_nn _ _)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc] at h ⊢
    have hu := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := k)) hx
    have hl := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 2) (n := k))
    have hi := ih fun i hi he => h i hi (by omega)
    have hb := full_block (p := p) hu (fun i hi he => h i (by omega) he)
    rw [Rat.natCast_add]
    grind

/-- One first blocker, arbitrarily many geometric bands, arbitrarily
large harmonic loss, with the same prescribed least prime throughout. -/
theorem linear_reuse {p : Nat} (hp : Prime p) (C m : Nat)
    (hM : hit p 1 + C*(hit p 1 * 2) ≤ m) :
    ∀ A ≥ 2, ∀ S, Greedy (Endpoint p m A) S →
      (C:Rat) ≤ total (Endpoint p m A) (bill (Suppressed (Endpoint p m A) p A S)) := by
  let k := C*(hit p 1 * 2)
  intro A ha S hs
  let x := base p ^ m
  have hb : 2 ≤ base p := Nat.succ_le_succ (fac_pos p)
  have hx : m < x := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb m)
  have hm : hit p 1 * 2^k < x := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := hit p 1))
      (Nat.pow_pos (by decide : 0 < 2) (n := k))
    rw [← Nat.pow_add] at h
    exact Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.pow_le_pow_right (by decide) hM)
      (Nat.pow_le_pow_left hb m))
  have hx0 : 0 < x := by omega
  have htop : hit p (2^k*x) < x^2 := by
    have ht := (hit_range (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := k)) hx0) p).2
    rw [← Nat.mul_assoc] at ht
    rw [Nat.pow_two]
    exact Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_right hm hx0)
  have he : Endpoint p m A = x^(2*A) := Nat.pow_mul _ _ _
  have hn : x^2 ≤ Endpoint p m A := by
    rw [he]
    exact Nat.pow_le_pow_right hx0 (by omega)
  have hrow : ∀ i, x ≤ i → i < 2^k*x → Suppressed (Endpoint p m A) p A S (hit p i) := by
    intro i hi hil
    have hd := Nat.lt_trans (hit_mono p hil) htop
    have hl := Nat.le_trans hi (hit_range (Nat.lt_of_lt_of_le hx0 hi) p).1
    apply actual_hit hp hs (Nat.lt_of_lt_of_le hd hn)
    · rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left hl _
    · have h := Nat.pow_lt_pow_left hd (show A ≠ 0 by omega)
      rw [← Nat.pow_mul] at h
      exact Nat.lt_of_lt_of_le h (Nat.le_of_eq he.symm)
  have hsum := many_blocks hx0 k hrow
  have hpos : 0 < hit p 1 := (hit_range (show 0 < 1 by decide) p).1
  unfold k at hsum
  rw [Rat.natCast_mul,Rat.mul_assoc,cancel (Nat.mul_pos hpos (by decide)),Rat.mul_one] at hsum
  exact Rat.le_trans hsum (extend (Nat.le_trans (Nat.le_of_lt htop) hn) (bill_nn _))

theorem sustained_reuse {p : Nat} (hp : Prime p) (C : Nat) :
    ∃ M, ∀ m ≥ M, ∀ A ≥ 2, ∀ S, Greedy (Endpoint p m A) S →
      (C:Rat) ≤ total (Endpoint p m A) (bill (Suppressed (Endpoint p m A) p A S)) :=
  ⟨_,fun m h => linear_reuse hp C m h⟩

/-- The band can move strictly inside the subpower middle. -/
theorem moving_band {p : Nat} (hp : Prime p) (C K : Nat) :
    ∃ m > K, 2 ≤ m ∧ ∃ n > K, n = (base p ^ m)^(2*m) ∧
      ∀ S, Greedy n S → (C:Rat) ≤ total n (bill (Suppressed n p m S)) := by
  obtain ⟨M,h⟩ := sustained_reuse hp C
  let m := M + K + 2
  have hm : 2 ≤ m := by unfold m; omega
  have hk : K < m := by unfold m; omega
  have hb : 2 ≤ base p := Nat.succ_le_succ (fac_pos p)
  have hx : m < base p ^ m := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb m)
  have he : Endpoint p m m = (base p ^ m)^(2*m) := Nat.pow_mul _ _ _
  refine ⟨m,hk,hm,Endpoint p m m,?_,he,h m (by unfold m; omega) m hm⟩
  rw [he]
  exact Nat.lt_of_lt_of_le (Nat.lt_trans hk hx) (Nat.le_pow (by omega))

theorem unbounded_middle_reuse {p A : Nat} (hp : Prime p) (ha : 2 ≤ A)
    (C K : Nat) :
    ∃ n > K, ∀ S, Greedy n S →
      (C:Rat) ≤ total n (bill (Suppressed n p A S)) := by
  obtain ⟨M,h⟩ := sustained_reuse hp C
  let m := M + K + 2
  have hb : 2 ≤ base p := Nat.succ_le_succ (fac_pos p)
  have hx : m < base p ^ m := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb m)
  refine ⟨Endpoint p m A,?_,h m (by unfold m; omega) A ha⟩
  rw [Endpoint,Nat.pow_mul]
  exact Nat.lt_of_lt_of_le (Nat.lt_trans (show K < m by unfold m; omega) hx)
    (Nat.le_pow (by omega))

#print axioms linear_reuse
#print axioms sustained_reuse
#print axioms moving_band
#print axioms factors
#print axioms anchor_ok
#print axioms actual_hit
#print axioms many_blocks
#print axioms unbounded_middle_reuse
end Erdos460.Packed.Reuse
