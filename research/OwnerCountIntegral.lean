import AcquisitionFixedPoint

/-! Exact Abel summation for the acquisition ledger, no Mathlib.
The eventual-uniform target is on actual distinct owner events. -/
namespace Erdos460.Acquisition.OwnerCount
open Erdos460.Acquisition

def psum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | t+1 => psum f t + f (t+1)

def flux (f w : Nat → Rat) : Nat → Rat
  | 0 => 0
  | t+1 => flux f w t + psum f t * (w t - w (t+1))

theorem mul_sub (a b c : Rat) : a * (b-c) = a*b-a*c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.sub_eq_add_neg]
  have h : a * -c = -(a*c) := by
    rw [Rat.mul_comm a (-c), Rat.mul_comm a c]
    exact Rat.neg_mul c a
  rw [h]

/-- Exact discrete summation by parts for every rational sequence. -/
theorem abel (f w : Nat → Rat) (D : Nat) :
    psum (fun d => f d * w d) D = psum f D * w D + flux f w D := by
  induction D with
  | zero => simp [psum,flux,Rat.zero_mul,Rat.zero_add]
  | succ t ih =>
    simp only [psum, flux, ih, Rat.add_mul, mul_sub]
    let A := psum f t * w t
    let B := psum f t * w (t+1)
    let C := f (t+1) * w (t+1)
    let F := flux f w t
    change A+F+C = B+C+(F+(A-B))
    have hc : B+(A-B) = A := by rw [Rat.add_comm, Rat.sub_add_cancel]
    calc
      A+F+C = A+(F+C) := Rat.add_assoc ..
      _ = (B+(A-B))+(F+C) := by rw [hc]
      _ = B+C+(F+(A-B)) := by
        simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

/-- Indicator of a positive finite owner time. The unit mark has no prime
and is excluded from the count automatically. -/
noncomputable def ownerHit (n : Nat) (tau : Nat → Nat) (d : Nat) : Rat :=
  open Classical in
  if 0 < d ∧ d < n ∧ ∃ p, Prime p ∧ tau p = d then 1 else 0

noncomputable def fullHit (n : Nat) (tau : Nat → Nat) (d : Nat) : Rat :=
  open Classical in
  if 0 < d ∧ d < n ∧ (n-d = 1 ∨ ∃ p, Prime p ∧ tau p = d) then 1 else 0

noncomputable def unitHit (n d : Nat) : Rat :=
  if 0 < d ∧ d < n ∧ n-d = 1 then 1 else 0

def recip (d : Nat) : Rat := (1:Rat) / Rat.ofInt (Int.ofNat d)

noncomputable def count (n : Nat) (tau : Nat → Nat) (t : Nat) : Rat :=
  psum (ownerHit n tau) t

noncomputable def countIntegral (n : Nat) (tau : Nat → Nat) : Rat :=
  flux (ownerHit n tau) recip (n-1)

theorem no_owner_unit {n d : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d < n) (hu : n-d=1) : ¬ ∃ p, Prime p ∧ tau p=d := by
  rintro ⟨p,hp,ht⟩
  have hp' := h.incidence p hp (by omega)
  rw [ht,hu,Nat.dvd_one] at hp'
  have := hp.1
  omega

theorem fullHit_split {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) (d : Nat) :
    fullHit n tau d = ownerHit n tau d + unitHit n d := by
  classical
  by_cases hd : 0 < d ∧ d < n
  · by_cases hu : n-d=1
    · have ho := no_owner_unit h hd.2 hu
      simp [fullHit,ownerHit,unitHit,hd.1,hd.2,hu,ho,Rat.zero_add]
    · simp [fullHit,ownerHit,unitHit,hd.1,hd.2,hu,Rat.add_zero]
  · simp [fullHit,ownerHit,unitHit,show ¬ (0<d ∧ d<n ∧ (n-d=1 ∨ ∃ p, Prime p ∧ tau p=d)) from
        fun he => hd ⟨he.1,he.2.1⟩,
      show ¬ (0<d ∧ d<n ∧ ∃ p, Prime p ∧ tau p=d) from fun he => hd ⟨he.1,he.2.1⟩,
      show ¬ (0<d ∧ d<n ∧ n-d=1) from fun he => hd ⟨he.1,he.2.1⟩,Rat.add_zero]

theorem prefix_add (f g : Nat → Rat) (D : Nat) :
    psum (fun d => f d+g d) D = psum f D + psum g D := by
  induction D with
  | zero => simp [psum,Rat.zero_add]
  | succ t ih => simp only [psum,ih,Rat.add_assoc,Rat.add_comm,Rat.add_left_comm]

theorem prefix_congr {f g : Nat → Rat} (D : Nat)
    (h : ∀ d, 0<d → d≤D → f d = g d) : psum f D = psum g D := by
  induction D with
  | zero => rfl
  | succ t ih =>
    simp only [psum]
    rw [ih (fun d hd ht => h d hd (by omega)),h (t+1) (by omega) (by omega)]

/-- The list/range sum equals the recursive sum, retaining the exact
finite support, not a guessed sampling of selected offsets. -/
theorem prefix_filter {P : Nat → Bool} (w : Nat → Rat) (D : Nat)
    (h0 : P 0 = false) :
    ((List.range (D+1)).filter P |>.map w).sum =
      psum (fun d => if P d then w d else 0) D := by
  induction D with
  | zero => simp [List.range_succ,h0,psum]
  | succ t ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih]
    simp only [psum]
    cases h : P (t+1) <;> simp [h, Rat.add_zero]

theorem ledgerCost_prefix {n : Nat} {tau : Nat → Nat} (hn : 0<n) :
    ledgerCost n tau = psum (fun d => fullHit n tau d * recip d) (n-1) := by
  classical
  unfold ledgerCost harmonic costSupport
  let P : Nat → Bool := fun d => decide (0 < d ∧ (n-d=1 ∨ ∃ p, Prime p ∧ tau p=d))
  change ((List.range n).filter P |>.map recip).sum = _
  have he : n-1+1=n := by omega
  have h0 : P 0=false := by simp [P]
  have hh := prefix_filter (P:=P) recip (n-1) h0
  rw [he] at hh
  rw [hh]
  apply prefix_congr
  intro d hd hD
  have hdn : d<n := by omega
  by_cases hp : n-d=1 ∨ ∃ p, Prime p ∧ tau p=d
  · simp [P,hd,hdn,hp,fullHit,Rat.one_mul]
  · simp [P,hd,hdn,hp,fullHit,Rat.zero_mul]

theorem unit_prefix_below {n t : Nat} (ht : t<n-1) :
    psum (fun d => unitHit n d * recip d) t = 0 := by
  have he : psum (fun d => unitHit n d * recip d) t = psum (fun _ => 0) t := by
    apply prefix_congr
    intro d hd hdt
    have hne : n-d ≠ 1 := by omega
    simp [unitHit,hne,Rat.zero_mul]
  rw [he]
  have hz : ∀ u, psum (fun _ => (0:Rat)) u = 0 := by
    intro u
    induction u with
    | zero => rfl
    | succ u ih => rw [psum,ih,Rat.add_zero]
  exact hz t

theorem unit_prefix {n : Nat} (hn : 2≤n) :
    psum (fun d => unitHit n d * recip d) (n-1) = recip (n-1) := by
  have he : n-1=(n-2)+1 := by omega
  rw [he,psum,unit_prefix_below (by omega : n-2<n-1)]
  have hpos : 0<n-2+1 := by omega
  have hlt : n-2+1<n := by omega
  have hu : n-(n-2+1)=1 := by omega
  simp [unitHit,hpos,hlt,hu,Rat.one_mul,Rat.zero_add]

/-- Exact sum over the positive acquisition events and the separate unit. -/
theorem ownerCost_eq {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) (hn : 2≤n) :
    ledgerCost n tau =
      psum (fun d => ownerHit n tau d * recip d) (n-1) + recip (n-1) := by
  rw [ledgerCost_prefix (by omega)]
  have he : psum (fun d => fullHit n tau d * recip d) (n-1) =
    psum (fun d => ownerHit n tau d * recip d + unitHit n d * recip d) (n-1) := by
    apply prefix_congr
    intro d _ _
    rw [fullHit_split h, Rat.add_mul]
  rw [he,prefix_add,unit_prefix hn]

theorem ledger_abel {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) (hn : 2≤n) :
    ledgerCost n tau =
      count n tau (n-1) * recip (n-1) + countIntegral n tau + recip (n-1) := by
  rw [ownerCost_eq h hn,abel]
  rfl

#print axioms abel
#print axioms no_owner_unit
#print axioms prefix_filter
#print axioms ledgerCost_prefix
#print axioms ownerCost_eq
#print axioms ledger_abel

theorem recip_divInt (d : Nat) :
    recip d = Rat.divInt 1 (Int.ofNat d) := by
  rw [Rat.divInt_eq_div]
  rfl

theorem recip_step (t : Nat) (ht : 0<t) :
    recip t-recip (t+1) = recip (t*(t+1)) := by
  have ht0 : (Int.ofNat t) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hs0 : (Int.ofNat (t+1)) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  rw [recip_divInt,recip_divInt,recip_divInt,Rat.divInt_sub_divInt 1 1 ht0 hs0]
  have he : (1:Int)*Int.ofNat (t+1)-1*Int.ofNat t = 1 := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.one_mul]
    omega
  rw [he]
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul]

def asRat (t : Nat) : Rat := Rat.ofInt (Int.ofNat t)

theorem count_le (n : Nat) (tau : Nat → Nat) (t : Nat) :
    count n tau t ≤ asRat t := by
  classical
  induction t with
  | zero => exact Rat.le_refl
  | succ t ih =>
    have hstep : ownerHit n tau (t+1) ≤ (1:Rat) := by
      unfold ownerHit
      split
      · exact Rat.le_refl
      · decide
    change psum (ownerHit n tau) t + ownerHit n tau (t+1) ≤ asRat (t+1)
    have hcast : asRat (t+1) = asRat t+1 := by
      change (↑(t+1) : Rat) = (↑t : Rat)+1
      exact Rat.natCast_add t 1
    rw [hcast]
    exact Rat.le_trans (Rat.add_le_add_right.mpr ih)
      (Rat.add_le_add_left.mpr hstep)

theorem count_nonneg (n : Nat) (tau : Nat → Nat) (t : Nat) :
    0 ≤ count n tau t := by
  classical
  induction t with
  | zero => exact Rat.le_refl
  | succ t ih =>
    have hstep : 0 ≤ ownerHit n tau (t+1) := by
      unfold ownerHit
      split
      · decide
      · exact Rat.le_refl
    change 0 ≤ psum (ownerHit n tau) t + ownerHit n tau (t+1)
    have h0 := (Rat.add_le_add_left (c := count n tau t)).mpr hstep
    rw [Rat.add_zero] at h0
    exact Rat.le_trans ih h0

theorem recip_nonneg (d : Nat) : 0 ≤ recip d := by
  rw [recip_divInt]
  exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)

theorem recip_le_one (d : Nat) (hd : 0<d) : recip d ≤ 1 := by
  rw [recip_divInt]
  apply (Rat.le_iff_sub_nonneg ..).mpr
  have he : (1:Rat) = Rat.divInt (Int.ofNat 1) (Int.ofNat 1) := by decide
  rw [he]
  change 0 ≤ Rat.divInt (1:Int) (1:Int) - Rat.divInt (1:Int) (d:Int)
  rw [Rat.divInt_sub_divInt 1 1 (by decide : (1:Int) ≠ 0) (Int.natCast_ne_zero.mpr (by omega : d ≠ 0))]
  apply Rat.divInt_nonneg
  · simp only [Int.one_mul]
    omega
  · simpa only [Int.one_mul] using Int.natCast_nonneg d

theorem asRat_mul_recip (d : Nat) (hd : 0<d) :
    asRat d * recip d = 1 := by
  unfold recip asRat
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (by
    change (↑d : Rat) ≠ 0
    exact fun h => (by omega : d ≠ 0) (Rat.natCast_eq_zero_iff.mp h))

theorem boundary_le (n : Nat) (tau : Nat → Nat) (hn : 2≤n) :
    count n tau (n-1)*recip (n-1)+recip (n-1) ≤ (2:Rat) := by
  have h := Rat.mul_le_mul_of_nonneg_right (count_le n tau (n-1)) (recip_nonneg (n-1))
  rw [asRat_mul_recip _ (by omega)] at h
  have hh := recip_le_one (n-1) (by omega)
  have he : (1:Rat)+1 = 2 := (Rat.natCast_add 1 1).symm
  rw [←he]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr hh)

theorem boundary_nonneg (n : Nat) (tau : Nat → Nat) :
    0 ≤ count n tau (n-1)*recip (n-1)+recip (n-1) := by
  have h := Rat.mul_nonneg (count_nonneg n tau (n-1)) (recip_nonneg (n-1))
  have hh := (Rat.add_le_add_left (c := count n tau (n-1)*recip (n-1))).mpr (recip_nonneg (n-1))
  rw [Rat.add_zero] at hh
  exact Rat.le_trans h hh

/-- Removing the terminal and unit contributions changes cost by at most 2. -/
theorem integral_sandwich {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) (hn : 2≤n) :
    countIntegral n tau ≤ ledgerCost n tau ∧
      ledgerCost n tau ≤ countIntegral n tau + 2 := by
  rw [ledger_abel h hn]
  rw [Rat.add_comm (count n tau (n-1)*recip (n-1)),Rat.add_assoc]
  constructor
  · have hh := (Rat.add_le_add_left (c := countIntegral n tau)).mpr (boundary_nonneg n tau)
    rwa [Rat.add_zero] at hh
  · exact Rat.add_le_add_left.mpr (boundary_le n tau hn)

def IntegralDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ tau, Ledger n tau →
    asRat C ≤ countIntegral n tau

/-- Full all-input divergence is exactly divergence of the distinct-owner
integral. The bounded boundary terms cannot hide an exceptional sequence. -/
theorem integral_divergence_iff : LedgerDivergence ↔ IntegralDivergence := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (C+2)
    refine ⟨max N 2,?_⟩
    intro n hn tau ht
    have hc := hN n (by omega) tau ht
    have hs := (integral_sandwich ht (by omega)).2
    have hh := Rat.le_trans hc hs
    change asRat (C+2) ≤ countIntegral n tau+2 at hh
    have he : asRat (C+2) = asRat C+2 := by
      change (↑(C+2):Rat) = (↑C:Rat)+2
      exact Rat.natCast_add C 2
    rw [he] at hh
    exact Rat.add_le_add_right.mp hh
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨max N 2,?_⟩
    intro n hn tau ht
    exact Rat.le_trans (hN n (by omega) tau ht) (integral_sandwich ht (by omega)).1

#print axioms recip_step
#print axioms count_le
#print axioms boundary_le
#print axioms integral_sandwich
#print axioms integral_divergence_iff

/-- A true cardinality, counting each positive owner time just once. -/
noncomputable def ownerTimes (n : Nat) (tau : Nat → Nat) (t : Nat) : List Nat :=
  open Classical in
  (List.range (t+1)).filter fun d => decide
    (0<d ∧ d<n ∧ ∃ p, Prime p ∧ tau p=d)

theorem count_card (n : Nat) (tau : Nat → Nat) (t : Nat) :
    count n tau t = asRat (ownerTimes n tau t).length := by
  classical
  induction t with
  | zero =>
    simp [count,psum,ownerTimes,List.range_succ,asRat]
    rfl
  | succ t ih =>
    change count n tau t + ownerHit n tau (t+1) = _
    unfold ownerTimes at *
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    have hcast : ∀ a b : Nat, asRat (a+b) = asRat a+asRat b :=
      fun a b => Rat.natCast_add a b
    rw [hcast]
    by_cases h : 0<t+1 ∧ t+1<n ∧ ∃ p, Prime p ∧ tau p=t+1
    · have ha : t+1<n ∧ ∃ p, Prime p ∧ tau p=t+1 := h.2
      simp [ownerHit,ha,asRat]
      rfl
    · have ha : ¬ (t+1<n ∧ ∃ p, Prime p ∧ tau p=t+1) := fun hh => h ⟨by omega,hh⟩
      have hz : asRat 0 = 0 := rfl
      simp [ownerHit,ha,hz,Rat.add_zero]

/-- Display the exact positive reciprocal kernel. No issue at t=0:
the initial cumulative count is zero. -/
theorem flux_explicit (n : Nat) (tau : Nat → Nat) (D : Nat) :
    flux (ownerHit n tau) recip (D+1) =
      psum (fun t => count n tau t * recip (t*(t+1))) D := by
  induction D with
  | zero =>
    simp [flux,psum,Rat.zero_mul,Rat.add_zero]
  | succ t ih =>
    rw [flux,ih,psum,recip_step (t+1) (by omega)]
    rfl

theorem countIntegral_explicit {n : Nat} {tau : Nat → Nat} (hn : 2≤n) :
    countIntegral n tau =
      psum (fun t => count n tau t * recip (t*(t+1))) (n-2) := by
  unfold countIntegral
  have he : n-1=(n-2)+1 := by omega
  rw [he,flux_explicit]

theorem full_explicit {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) (hn : 2≤n) :
    ledgerCost n tau =
      count n tau (n-1) * recip (n-1) +
      psum (fun t => count n tau t * recip (t*(t+1))) (n-2) + recip (n-1) := by
  rw [ledger_abel h hn,countIntegral_explicit hn]

theorem original_integral_iff : TranslatedDivergence ↔ IntegralDivergence :=
  translated_divergence_iff.trans integral_divergence_iff

#print axioms count_card
#print axioms flux_explicit
#print axioms full_explicit
#print axioms original_integral_iff

end Erdos460.Acquisition.OwnerCount
