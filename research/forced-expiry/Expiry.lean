import Init

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.Expiry

def roughB (m d : Nat) : Bool :=
  (List.range (d-1)).all fun k => m % (k+2) != 0

def Rough (m d : Nat) : Prop :=
  ∀ p, 2 ≤ p → p ≤ d → ¬ p ∣ m

theorem rough_spec (m d : Nat) : roughB m d = true ↔ Rough m d := by
  unfold roughB Rough
  rw [List.all_eq_true]
  constructor
  · intro h p hp hpd hdiv
    have hi : p-2 ∈ List.range (d-1) := List.mem_range.mpr (by omega)
    have hh := h (p-2) hi
    rw [show p-2+2=p by omega,Nat.mod_eq_zero_of_dvd hdiv] at hh
    contradiction
  · intro h k hk
    have hl := List.mem_range.mp hk
    have hn := h (k+2) (by omega) (by omega)
    by_cases he : m%(k+2)=0
    · exact False.elim (hn (Nat.dvd_of_mod_eq_zero he))
    · simp [he]

theorem rough_mono {m a b : Nat} (hab : a ≤ b) (hb : roughB m b = true) :
    roughB m a = true :=
  (rough_spec m a).mpr (fun p hp hpa => (rough_spec m b).mp hb p hp (by omega))

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ r, r ∣ p → r=1 ∨ r=p

theorem prime_factor {m : Nat} (hm : 2≤m) : ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : Prime m
    · exact ⟨m,hp,Nat.dvd_refl m⟩
    · classical
      have he : ∃ r, r∣m ∧ r≠1 ∧ r≠m := by
        by_cases h : ∃ r, r∣m ∧ r≠1 ∧ r≠m
        · exact h
        · exact False.elim (hp ⟨hm,fun r hr => by
            by_cases h1 : r=1
            · exact Or.inl h1
            · by_cases h2 : r=m
              · exact Or.inr h2
              · exact False.elim (h ⟨r,hr,h1,h2⟩)⟩)
      obtain ⟨r,hr,h1,h2⟩ := he
      have h0 : r≠0 := by
        intro hh
        subst r
        simp at hr
        omega
      have hle := Nat.le_of_dvd (by omega : 0<m) hr
      obtain ⟨p,hp,hpr⟩ := ih r (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpr hr⟩

/-- Expiration is measured at the NEW offset p, not at the old age p-1. -/
def expires (n p : Nat) : Bool :=
  roughB (n-p) (p-1) && !roughB (n-p) p

theorem expires_iff {n p : Nat} (hp : 2≤p) (hpn : p<n) :
    expires n p = true ↔
      Prime p ∧ p∣n ∧ Rough (n-p) (p-1) := by
  constructor
  · intro he
    have h : roughB (n-p) (p-1) = true ∧ roughB (n-p) p = false := by
      simpa [expires] using he
    have hprev := (rough_spec _ _).mp h.1
    have hfail : roughB (n-p) p = false := h.2
    have hdiv : p∣n-p := by
      by_cases hh : p∣n-p
      · exact hh
      · have ht := (rough_spec (n-p) p).mpr (fun r hr hle hrd => by
          by_cases h : r=p
          · subst r; exact hh hrd
          · exact hprev r hr (by omega) hrd)
        rw [ht] at hfail
        contradiction
    have hprime : Prime p := by
      refine ⟨hp,?_⟩
      intro r hr
      by_cases h1 : r=1
      · exact Or.inl h1
      · right
        have hle := Nat.le_of_dvd (by omega : 0<p) hr
        by_cases h0 : r=0
        · subst r; simp at hr; omega
        · by_cases h2 : r=p
          · exact h2
          · exact False.elim (hprev r (by omega) (by omega) (Nat.dvd_trans hr hdiv))
    have hn := Nat.dvd_add hdiv (Nat.dvd_refl p)
    rw [show n-p+p=n by omega] at hn
    exact ⟨hprime,hn,hprev⟩
  · rintro ⟨_,hdiv,hprev⟩
    have hd := Nat.dvd_sub hdiv (Nat.dvd_refl p)
    have ht := (rough_spec _ _).mpr hprev
    have hf : roughB (n-p) p = false := by
      cases he : roughB (n-p) p with
      | false => rfl
      | true => exact False.elim ((rough_spec _ _).mp he p hp (Nat.le_refl _) hd)
    simp [expires,ht,hf]

/-- Every prime in an initial divisibility segment expires simultaneously.
In particular this applies to every prime dividing an exact primorial. -/
theorem initial_prime_expires {n p : Nat} (hp : Prime p) (hpn : p<n)
    (hdiv : p∣n) (hsmall : ∀ q, Prime q → q<p → q∣n) :
    expires n p = true := by
  apply (expires_iff hp.1 hpn).mpr
  refine ⟨hp,hdiv,?_⟩
  intro r hr hrp hrd
  obtain ⟨q,hq,hqr⟩ := prime_factor hr
  have hqle := Nat.le_of_dvd (by omega : 0<r) hqr
  have hqn := hsmall q hq (by omega)
  have hqmark := Nat.dvd_trans hqr hrd
  have hqp := Nat.dvd_sub hqn hqmark
  rw [show n-(n-p)=p by omega] at hqp
  rcases hp.2 q hqp with he|he
  · have := hq.1; omega
  · omega

def recip (d : Nat) : Rat := (1:Rat)/(d:Rat)

def term (n d : Nat) : Rat := if roughB (n-d) d then recip d else 0

def shifted (n d : Nat) : Rat := if roughB (n-d) d then recip (d+1) else 0

def loss (n d : Nat) : Rat := if expires (n+1) (d+1) then recip (d+1) else 0

def psum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | D+1 => psum f D + f (D+1)

def weight (n D : Nat) : Rat := psum (term n) D
def moved (n D : Nat) : Rat := psum (shifted n) D
def bill (n D : Nat) : Rat := psum (loss n) D

theorem term_one (n : Nat) : term n 1 = 1 := by
  change recip 1=1
  unfold recip
  change (1:Rat)/1=1
  simpa only [Rat.mul_one] using (Rat.div_mul_cancel (a := (1:Rat)) (b := (1:Rat)) (by decide))

theorem align_cell (n d : Nat) :
    term (n+1) (d+1) + loss n d = shifted n d := by
  unfold term loss shifted expires
  rw [show n+1-(d+1)=n-d by omega,show d+1-1=d by omega]
  cases h : roughB (n-d) (d+1) with
  | true =>
    have hprev := rough_mono (by omega : d≤d+1) h
    simp [hprev,Rat.add_zero]
  | false =>
    cases hprev : roughB (n-d) d <;> simp [Rat.zero_add]

theorem exact_balance (n D : Nat) :
    weight (n+1) (D+1) + bill n D = moved n D + 1 := by
  induction D with
  | zero =>
    unfold weight bill moved
    simp only [psum,Nat.zero_add,term_one,Rat.zero_add,Rat.add_zero]
  | succ D ih =>
    change (weight (n+1) (D+1)+term (n+1) (D+2)) +
      (bill n D+loss n (D+1)) =
      (moved n D+shifted n (D+1))+1
    have hcell := align_cell n (D+1)
    calc
      _ = (weight (n+1) (D+1)+bill n D) +
        (term (n+1) (D+2)+loss n (D+1)) := by ac_rfl
      _ = (moved n D+1)+shifted n (D+1) := by rw [ih,hcell]
      _ = _ := by ac_rfl

theorem recip_nonneg {d : Nat} (hd : 0<d) : 0≤recip d := by
  unfold recip
  have hp := Rat.natCast_pos.mpr hd
  exact Rat.le_of_lt ((Rat.lt_div_iff hp).mpr (by rw [Rat.zero_mul]; decide))

theorem recip_antitone {a b : Nat} (ha : 0<a) (hab : a≤b) :
    recip b ≤ recip a := by
  unfold recip
  have hap := Rat.natCast_pos.mpr ha
  have hbp := Rat.natCast_pos.mpr (by omega : 0<b)
  have han : (a:Rat) ≠ 0 := fun h => by rw [h] at hap; exact (by decide : ¬ (0:Rat)<0) hap
  have hbn : (b:Rat) ≠ 0 := fun h => by rw [h] at hbp; exact (by decide : ¬ (0:Rat)<0) hbp
  apply Rat.le_of_mul_le_mul_left (c:=(a:Rat)) _ hap
  rw [Rat.mul_comm (a:Rat) ((1:Rat)/(a:Rat)),Rat.div_mul_cancel han]
  calc
    _ = (1:Rat)/(b:Rat)*(a:Rat) := Rat.mul_comm _ _
    _ ≤ (1:Rat)/(b:Rat)*(b:Rat) := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr hab) (recip_nonneg (by omega : 0<b))
    _ = 1 := Rat.div_mul_cancel hbn

theorem add_le_add {a b c d : Rat} (h : a≤b) (h' : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr h')

/-- Aging consumes at most the telescoping all-offset budget 1-1/(D+1). -/
theorem aging_sandwich (n D : Nat) :
    moved n D ≤ weight n D ∧ weight n D + recip (D+1) ≤ moved n D + 1 := by
  induction D with
  | zero =>
    unfold moved weight
    simp only [psum,Rat.zero_add]
    have h : recip 1=1 := by
      unfold recip
      change (1:Rat)/1=1
      simpa only [Rat.mul_one] using (Rat.div_mul_cancel (a := (1:Rat)) (b := (1:Rat)) (by decide))
    rw [h]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ D ih =>
    change moved n D+shifted n (D+1) ≤ weight n D+term n (D+1) ∧
      (weight n D+term n (D+1))+recip (D+2) ≤ (moved n D+shifted n (D+1))+1
    cases h : roughB (n-(D+1)) (D+1) with
    | false =>
      simp only [shifted,term,h,Bool.false_eq_true,ite_false,Rat.add_zero]
      exact ⟨ih.1,Rat.le_trans
        (Rat.add_le_add_left.mpr (recip_antitone (by omega) (by omega))) ih.2⟩
    | true =>
      simp only [shifted,term,h,ite_true]
      refine ⟨add_le_add ih.1 (recip_antitone (by omega) (by omega)),?_⟩
      calc
        _ ≤ (moved n D+1)+recip (D+2) := Rat.add_le_add_right.mpr ih.2
        _ = _ := by ac_rfl

/-- Exact weighted birth/expiration bounds, for EVERY finite prefix. -/
theorem one_step (n D : Nat) :
    weight n D + recip (D+1) ≤ weight (n+1) (D+1)+bill n D ∧
    weight (n+1) (D+1)+bill n D ≤ weight n D+1 := by
  rw [exact_balance]
  exact ⟨(aging_sandwich n D).2,Rat.add_le_add_right.mpr (aging_sandwich n D).1⟩

theorem term_le_recip (n d : Nat) (hd : 0<d) : term n d ≤ recip d := by
  unfold term
  split
  · exact Rat.le_refl
  · exact recip_nonneg hd

/-- With a FIXED cutoff D, any decrease in forced mass is paid entirely
by expiring primes, never by aging or by the cutoff boundary. -/
theorem fixed_cutoff_lower (n D : Nat) :
    weight n D ≤ weight (n+1) D + bill n D := by
  have h := (one_step n D).1
  apply (Rat.add_le_add_right (c:=recip (D+1))).mp
  calc
    _ ≤ weight (n+1) (D+1)+bill n D := h
    _ = (weight (n+1) D+bill n D)+term (n+1) (D+1) := by
      change (weight (n+1) D+term (n+1) (D+1))+bill n D = _
      ac_rfl
    _ ≤ _ := Rat.add_le_add_left.mpr (term_le_recip _ _ (by omega))

/-- The literal prime-cutoff condition, including the mark 1. -/
theorem rough_iff_primes (m d : Nat) :
    Rough m d ↔ ∀ p, Prime p → p∣m → d<p := by
  constructor
  · intro hr p hp hpm
    by_cases hh : p≤d
    · exact False.elim (hr p hp.1 hh hpm)
    · omega
  · intro hr r hr2 hrd hrm
    obtain ⟨p,hp,hpr⟩ := prime_factor hr2
    have hl := Nat.le_of_dvd (by omega : 0<r) hpr
    have hh := hr p hp (Nat.dvd_trans hpr hrm)
    omega

theorem term_nonneg (n d : Nat) (hd : 0<d) : 0≤term n d := by
  unfold term
  split
  · exact recip_nonneg hd
  · exact Rat.le_refl

theorem psum_mono {f : Nat → Rat} (hf : ∀ d, 0<d → 0≤f d)
    {a b : Nat} (hab : a≤b) : psum f a≤psum f b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    subst a
    exact Rat.le_refl
  | succ b ih =>
    by_cases he : a=b+1
    · subst a
      exact Rat.le_refl
    · have ha : a≤b := by omega
      have hh := ih ha
      change psum f a≤psum f b+f (b+1)
      exact Rat.le_trans hh (by
        have h : psum f b + 0 ≤ psum f b+f (b+1) := Rat.add_le_add_left.mpr (hf (b+1) (by omega))
        simpa only [Rat.add_zero] using h)

theorem weight_mono (n : Nat) {a b : Nat} (hab : a≤b) :
    weight n a≤weight n b :=
  psum_mono (term_nonneg n) hab

def cutoff (n : Nat) : Nat := (n-1).sqrt
def strictWeight (n : Nat) : Rat := weight n (cutoff n)
def strictBill (n : Nat) : Rat := bill (n-1) (cutoff n-1)

theorem strict_cutoff_iff {n d : Nat} (hn : 0<n) :
    d≤cutoff n ↔ d*d<n := by
  constructor
  · intro hd
    have h := Nat.mul_self_le_mul_self hd
    have h' := Nat.sqrt_le (n-1)
    unfold cutoff at h
    omega
  · intro hd
    by_cases hh : d≤cutoff n
    · exact hh
    · have h := Nat.mul_self_le_mul_self (show cutoff n+1≤d by omega)
      have h' : n-1 < (cutoff n+1)*(cutoff n+1) := Nat.lt_succ_sqrt (n-1)
      omega

theorem cutoff_succ {n : Nat} (hn : 1≤n) :
    cutoff n≤cutoff (n+1) ∧ cutoff (n+1)≤cutoff n+1 := by
  have ha := (strict_cutoff_iff (n:=n) (by omega)).mp
    (show cutoff n≤cutoff n from Nat.le_refl _)
  have hb := (strict_cutoff_iff (n:=n+1) (by omega)).mp
    (show cutoff (n+1)≤cutoff (n+1) from Nat.le_refl _)
  refine ⟨(strict_cutoff_iff (by omega)).mpr (by omega),?_⟩
  by_cases hh : cutoff (n+1)≤cutoff n+1
  · exact hh
  · have h1 := Nat.mul_self_lt_mul_self (show cutoff n+1<cutoff (n+1) by omega)
    have h2 : n-1 < (cutoff n+1)*(cutoff n+1) := Nat.lt_succ_sqrt (n-1)
    omega

/-- Exact dynamic square-root cutoff. The only negative contribution
is the sum of 1/p over expiring primes in the NEW strict band. -/
theorem strict_one_step {n : Nat} (hn : 2≤n) :
    strictWeight n≤strictWeight (n+1)+strictBill (n+1) ∧
    strictWeight (n+1)+strictBill (n+1)≤strictWeight n+1 := by
  have hcut := cutoff_succ (by omega : 1≤n)
  let D := cutoff (n+1)
  have hD : 1≤D := (strict_cutoff_iff (by omega : 0<n+1)).mpr (by omega)
  have hprev : D-1≤cutoff n := by dsimp [D]; omega
  have hnext : cutoff n≤D := hcut.1
  have h := one_step n (D-1)
  rw [show D-1+1=D by omega] at h
  have hs : strictWeight (n+1)+strictBill (n+1)=weight (n+1) D+bill n (D-1) := by
    unfold strictWeight strictBill
    rw [show n+1-1=n by omega]
  rw [hs]
  refine ⟨?_, Rat.le_trans h.2 (Rat.add_le_add_right.mpr (weight_mono n hprev))⟩
  have hu : weight n D≤weight n (D-1)+recip D := by
    have he : weight n D=weight n (D-1)+term n D := by
      have he' : weight n (D-1+1)=weight n (D-1)+term n (D-1+1) := rfl
      rwa [show D-1+1=D by omega] at he'
    rw [he]
    exact Rat.add_le_add_left.mpr (term_le_recip n D (by omega))
  exact Rat.le_trans (weight_mono n hnext) (Rat.le_trans hu h.1)

/-- Arithmetic debit list over consecutive endpoints. No averages
or density arguments enter the recurrence. -/
def debit (n : Nat) : Nat → Rat
  | 0 => 0
  | h+1 => debit n h+strictBill (n+h+1)

theorem backward_transport {n : Nat} (hn : 2≤n) (h : Nat) :
    strictWeight n≤strictWeight (n+h)+debit n h := by
  induction h with
  | zero => simp [debit,Rat.add_zero]
  | succ h ih =>
    have hs := (strict_one_step (n:=n+h) (by omega)).1
    exact Rat.le_trans ih (by
      calc
        _ ≤ (strictWeight (n+h+1)+strictBill (n+h+1))+debit n h :=
          Rat.add_le_add_right.mpr hs
        _ = _ := by
          change _ = strictWeight (n+h+1)+(debit n h+strictBill (n+h+1))
          ac_rfl)

/-- The initial divisibility segment gives the exact local loss
term for every corresponding prime, not an upper-bound proxy. -/
theorem initial_loss_exact {n p : Nat} (hp : Prime p)
    (hpn : p<n+1) (hdiv : p∣n+1)
    (hsmall : ∀ q, Prime q → q<p → q∣n+1) :
    loss n (p-1)=recip p := by
  unfold loss
  rw [show p-1+1=p by have := hp.1; omega,
    initial_prime_expires hp hpn hdiv hsmall]
  rfl

/-- No nontrivial loss at prime endpoints, even with a moving cutoff. -/
theorem prime_bill_zero {n : Nat} (hp : Prime (n+1)) (hn : 2≤n) :
    strictBill (n+1)=0 := by
  let D := cutoff (n+1)
  have hD : D≤n := by
    have hs := (strict_cutoff_iff (n:=n+1) (by omega)).mp
      (show D≤cutoff (n+1) from Nat.le_refl _)
    by_cases hh : D≤n
    · exact hh
    · have hh' := Nat.mul_self_le_mul_self (show n+1≤D by omega)
      have hk : n+1≤(n+1)*(n+1) := by
        simpa using Nat.mul_le_mul_left (n+1) (show 1≤n+1 by omega)
      omega
  have hzero : ∀ d, 0<d → d≤D-1 → loss n d=0 := by
    intro d hd hdl
    unfold loss
    have hd2 : 2≤d+1 := by omega
    have hdn : d+1<n+1 := by omega
    cases he : expires (n+1) (d+1) with
    | false => rfl
    | true =>
      have hdiv := ((expires_iff hd2 hdn).mp he).2.1
      rcases hp.2 _ hdiv with h|h <;> omega
  have hsum : ∀ k, k≤D-1 → psum (loss n) k=0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [psum,ih (by omega),hzero _ (by omega) hk,Rat.zero_add]
  unfold strictBill bill
  rw [show n+1-1=n by omega]
  exact hsum _ (Nat.le_refl _)

theorem prime_step_nondecreasing {n : Nat} (hn : 2≤n) (hp : Prime (n+1)) :
    strictWeight n≤strictWeight (n+1) := by
  have h := (strict_one_step hn).1
  rw [prime_bill_zero hp hn,Rat.add_zero] at h
  exact h

/-- Strict-boundary and perturbation fixtures. The same prime
expires at 30 but not 31. A prime divisor of n alone is insufficient:
5 divides 15, yet n-5=10 already expired at age 2. -/
theorem controls :
    expires 30 2=true ∧ expires 30 3=true ∧ expires 30 5=true ∧
    expires 31 5=false ∧ expires 15 5=false ∧
    roughB 25 4=true ∧ roughB 25 5=false ∧
    cutoff 25=4 ∧ cutoff 26=5 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · have h4 : 4≤cutoff 25 := (strict_cutoff_iff (by decide)).mpr (by decide)
    have h5 : ¬ 5≤cutoff 25 := fun h => (by decide : ¬ 5*5<25) ((strict_cutoff_iff (by decide)).mp h)
    omega
  · have h5 : 5≤cutoff 26 := (strict_cutoff_iff (by decide)).mpr (by decide)
    have h6 : ¬ 6≤cutoff 26 := fun h => (by decide : ¬ 6*6<26) ((strict_cutoff_iff (by decide)).mp h)
    omega

/-- Executable prime test matched to the core prime predicate. -/
def primeB (p : Nat) : Bool := decide (2≤p) && roughB p (p-1)

theorem primeB_spec (p : Nat) : primeB p=true ↔ Prime p := by
  constructor
  · intro h
    have hh : 2≤p ∧ roughB p (p-1)=true := by simpa [primeB] using h
    refine ⟨hh.1,?_⟩
    intro r hr
    by_cases h1 : r=1
    · exact Or.inl h1
    · right
      have hle := Nat.le_of_dvd (by omega : 0<p) hr
      by_cases h0 : r=0
      · subst r; simp at hr; omega
      · by_cases he : r=p
        · exact he
        · exact False.elim ((rough_spec _ _).mp hh.2 r (by omega) (by omega) hr)
  · intro hp
    have hr : roughB p (p-1)=true := (rough_spec _ _).mpr (by
      intro r hr hrp hrd
      rcases hp.2 r hrd with h|h <;> omega)
    simp [primeB,hp.1,hr]

def primeTerm (d : Nat) : Rat := if primeB (d+1) then recip (d+1) else 0
def primeBudget (K : Nat) : Rat := psum primeTerm K

theorem psum_le_psum {f g : Nat → Rat} {K : Nat}
    (h : ∀ d, 0<d → d≤K → f d≤g d) : psum f K≤psum g K := by
  induction K with
  | zero => exact Rat.le_refl
  | succ k ih =>
    exact add_le_add (ih (fun d hd hk => h d hd (by omega)))
      (h (k+1) (by omega) (Nat.le_refl _))

theorem loss_nonneg (n d : Nat) : 0≤loss n d := by
  unfold loss
  split
  · exact recip_nonneg (by omega)
  · exact Rat.le_refl

theorem initial_segment_bill {n K : Nat} (hn : 2≤n)
    (hcut : K+1≤cutoff (n+1))
    (hdiv : ∀ p, Prime p → p≤K+1 → p∣n+1) :
    primeBudget K≤strictBill (n+1) := by
  have hpn : ∀ p, 0<p → p≤K+1 → p<n+1 := by
    intro p hp hpk
    have hs := (strict_cutoff_iff (n:=n+1) (by omega)).mp
      (Nat.le_trans hpk hcut)
    have hle : p≤p*p := by
      simpa using Nat.mul_le_mul_left p (show 1≤p by omega)
    omega
  have hh : primeBudget K≤bill n K := by
    apply psum_le_psum
    intro d hd hdk
    unfold primeTerm
    cases he : primeB (d+1) with
    | false => exact loss_nonneg n d
    | true =>
      have hp := (primeB_spec _).mp he
      have hl := initial_loss_exact hp (hpn _ (by omega) (by omega))
        (hdiv _ hp (by omega)) (fun q hq hqp => hdiv q hq (by omega))
      rw [show d+1-1=d by omega] at hl
      simp only [ite_true]
      rw [hl]
      exact Rat.le_refl
  unfold strictBill bill
  rw [show n+1-1=n by omega]
  exact Rat.le_trans hh (psum_mono (fun d _ => loss_nonneg n d) (by omega))

def fact : Nat → Nat
  | 0 => 1
  | k+1 => fact k*(k+1)

theorem fact_pos (k : Nat) : 0<fact k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (by omega)

theorem dvd_fact {p k : Nat} (hp : 0<p) (hpk : p≤k) : p∣fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fact]
    by_cases he : p=k+1
    · subst p; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

/-- Explicit arithmetic endpoints at which *every* prime in a chosen
initial segment expires at once. No CRT existence theorem. -/
def burstEndpoint (K N : Nat) : Nat := fact (K+1)*((K+1)*(K+1)+N+3)

theorem burst_properties (K N : Nat) :
    3≤burstEndpoint K N ∧ N≤burstEndpoint K N ∧
    (K+1)*(K+1)<burstEndpoint K N ∧
    ∀ p, 0<p → p≤K+1 → p∣burstEndpoint K N := by
  have hf : 1≤fact (K+1) := fact_pos _
  have hle := Nat.mul_le_mul_right ((K+1)*(K+1)+N+3) hf
  unfold burstEndpoint
  rw [Nat.one_mul] at hle
  refine ⟨by omega,by omega,by omega,?_⟩
  intro p hp hpk
  exact Nat.dvd_trans (dvd_fact hp hpk) (Nat.dvd_mul_right _ _)

/-- Pure finite drop certificate: any finite initial prime harmonic
budget is simultaneously realized at an arbitrarily high endpoint,
in the actual moving strict band. -/
theorem burst_drop (K N : Nat) :
    ∃ n, 3≤n ∧ N≤n ∧
      strictWeight n + primeBudget K ≤ strictWeight (n-1)+1 := by
  let n := burstEndpoint K N
  obtain ⟨h3,hN,hcut,hdiv⟩ := burst_properties K N
  change 3≤n at h3
  change N≤n at hN
  change (K+1)*(K+1)<n at hcut
  change ∀ p, 0<p → p≤K+1 → p∣n at hdiv
  let m := n-1
  have he : m+1=n := by dsimp [m]; omega
  have hm : 2≤m := by dsimp [m]; omega
  have hcut' : K+1≤cutoff (m+1) := by
    apply (strict_cutoff_iff (by omega)).mpr
    rwa [he]
  have hb := initial_segment_bill hm hcut' (fun p hp hpk => by
    rw [he]
    exact hdiv p (by have := hp.1; omega) hpk)
  have hs := (strict_one_step hm).2
  rw [he] at hb hs
  exact ⟨n,h3,hN,Rat.le_trans (Rat.add_le_add_left.mpr hb) hs⟩

/-- Conditional core bridge from the classical divergence of the
prime reciprocal series to unbounded one-step downward jumps.
The mathematical premise is not proved in this Init-only module. -/
theorem unbounded_drop_of_prime_budget
    (hprime : ∀ C : Nat, ∃ K, (C:Rat)≤primeBudget K) :
    ∀ N C : Nat, ∃ n, N≤n ∧ strictWeight n+(C:Rat)≤strictWeight (n-1) := by
  intro N C
  obtain ⟨K,hK⟩ := hprime (C+1)
  obtain ⟨n,_,hN,hd⟩ := burst_drop K N
  refine ⟨n,hN,?_⟩
  have hC : (C:Rat)+1≤primeBudget K := by
    rw [Rat.natCast_add] at hK
    exact hK
  apply (Rat.add_le_add_right (c:=(1:Rat))).mp
  calc
    _ = strictWeight n+((C:Rat)+1) := Rat.add_assoc _ _ _
    _ ≤ strictWeight n+primeBudget K := Rat.add_le_add_left.mpr hC
    _ ≤ _ := hd

#print axioms rough_spec
#print axioms rough_mono
#print axioms prime_factor
#print axioms expires_iff
#print axioms initial_prime_expires
#print axioms exact_balance
#print axioms aging_sandwich
#print axioms one_step
#print axioms fixed_cutoff_lower
#print axioms rough_iff_primes
#print axioms strict_cutoff_iff
#print axioms cutoff_succ
#print axioms strict_one_step
#print axioms backward_transport
#print axioms initial_loss_exact
#print axioms prime_bill_zero
#print axioms prime_step_nondecreasing
#print axioms controls
#print axioms primeB_spec
#print axioms initial_segment_bill
#print axioms burst_properties
#print axioms burst_drop
#print axioms unbounded_drop_of_prime_budget

end Erdos460.Expiry
