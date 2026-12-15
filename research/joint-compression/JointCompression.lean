import AcquisitionFixedPoint
import WeightedReuse
import Lean.Elab.Tactic.Omega

namespace Erdos460.JointCompression
open Acquisition

/-- The label belongs to a genuine rejected row, with an earlier owner.
The unit offset, strict endpoint, and zero-anchor convention are unchanged. -/
def UsedThrough (n D : Nat) (tau : Nat → Nat) (p : Nat) : Prop :=
  Prime p ∧ ∃ d, 0 < d ∧ d ≤ D ∧ d < n ∧ p ∣ n-d ∧ tau p < d

def LowLabel (n L P : Nat) (tau : Nat → Nat) (p : Nat) : Prop :=
  UsedThrough n (L-1) tau p ∧ P ≤ p ∧ 0 < tau p

def LateLabel (n D P J : Nat) (tau : Nat → Nat) (p : Nat) : Prop :=
  UsedThrough n D tau p ∧ P ≤ p ∧ J*p < tau p

def Deep (n F a : Nat) : Prop :=
  ∀ p, Prime p → p ∣ n-a → F*a < p

/-- Actual rejection supplies a prime at most the current offset. -/
theorem rejection_label {n D d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : 0 < d) (hD : d ≤ D) (hn : d<n)
    (hr : ¬ Fresh n tau d) :
    ∃ p, UsedThrough n D tau p ∧ p ≤ d ∧ p ∣ n-d ∧ tau p < d := by
  classical
  by_cases he : ∃ p, Prime p ∧ p ∣ n-d ∧ tau p < d
  · obtain ⟨p,hp,hpd,ht⟩ := he
    have hi := h.incidence p hp (by omega)
    have hg := Nat.dvd_sub hi hpd
    rw [show n-tau p-(n-d)=d-tau p by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0<d-tau p) hg
    exact ⟨p,⟨hp,d,hd,hD,hn,hpd,ht⟩,by omega,hpd,ht⟩
  · exfalso
    apply hr
    refine ⟨hn,?_⟩
    intro p hp hpd
    by_cases ht : d ≤ tau p
    · exact ht
    · exact False.elim (he ⟨p,hp,hpd,by omega⟩)

theorem label_bound {n D p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : UsedThrough n D tau p) :
    p≤D ∧ tau p<D ∧ tau p<n ∧ p∣n-tau p := by
  obtain ⟨hpr,d,hd,hD,hn,hpd,ht⟩ := hp
  have hi := h.incidence p hpr (by omega)
  have hg := Nat.dvd_sub hi hpd
  rw [show n-tau p-(n-d)=d-tau p by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0<d-tau p) hg
  exact ⟨by omega,by omega,by omega,hi⟩

theorem inactive_of_positive_owner {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hn : 0<n) (ht : 0<tau p) :
    ¬ p∣n := by
  intro hd
  have he := (anchor_owner (ledger_to_schedule h) hn hp).mpr hd
  omega

/-- The two label reservoirs cannot share an actual owner, a prime, or
a charge on the same side of the split. Late upper owners are proper
even for the weaker F=1 roughness test. -/
theorem two_reservoirs {n L D P₀ P₁ J p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hL : L≤P₁) (hJ : 1≤J)
    (hp : LowLabel n L P₀ tau p) (hq : LateLabel n D P₁ J tau q) :
    p < L ∧ L≤q ∧ tau p<L ∧ L≤tau q ∧
    ¬ p∣n ∧ ¬ q∣n ∧ tau p≠tau q ∧ p≠q ∧
    Fresh n tau (tau p) ∧ Fresh n tau (tau q) ∧
    (∀ F, 1≤F → ¬ Deep n F (tau q)) := by
  have hl := label_bound h hp.1
  have hh := label_bound h hq.1
  have hJq : q≤J*q := by
    simpa using Nat.mul_le_mul_right q hJ
  have hqP := hq.2.1
  have hqt := hq.2.2
  have hqpos : 0<tau q := by omega
  have hs := ledger_to_schedule h
  have hfp := ((hs.owns p hp.1.1 _ hl.2.2.1).mp rfl).1
  have hfq := ((hs.owns q hq.1.1 _ hh.2.2.1).mp rfl).1
  refine ⟨by omega,by omega,by omega,by omega,
    inactive_of_positive_owner h hp.1.1 (by omega) hp.2.2,
    inactive_of_positive_owner h hq.1.1 (by omega) hqpos,
    by omega,by omega,hfp,hfq,?_⟩
  intro F hF hdeep
  have hd := hdeep q hq.1.1 hh.2.2.2
  have hFa : tau q≤F*tau q := by
    simpa using Nat.mul_le_mul_right (tau q) hF
  omega

/-- The exact cofactor cell underlying the arithmetic upper sieve.
A selected-owner prime need not be the least prime; the hypothesis
is an explicit small-factor exclusion on the actual owner mark. -/
theorem owner_cofactor_cell {n p a Z J : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (ha : tau p=a) (han : a<n)
    (hearly : a≤J*p)
    (hrough : ∀ q, Prime q → q≤Z → ¬ q∣n-a) :
    ∃ j k, j≤J ∧ k=n/p-j ∧ n-a=p*k ∧
      (∀ q, Prime q → q≤Z → ¬ q∣k) := by
  have hpd := h.incidence p hp (by omega)
  rw [ha] at hpd
  let k := (n-a)/p
  let j := a/p
  have hk : n-a=p*k := by
    dsimp [k]
    exact (Nat.mul_div_cancel' hpd).symm
  have hn : n/p=j+k := by
    calc
      n/p = (a+p*k)/p := by rw [← hk,show a+(n-a)=n by omega]
      _ = j+k := Nat.add_mul_div_left _ _ (by have := hp.1; omega)
  have hj : j≤J := by
    dsimp [j]
    have hh : a/p ≤ (J*p)/p := Nat.div_le_div_right hearly
    rwa [Nat.mul_div_cancel _ (by have := hp.1; omega)] at hh
  refine ⟨j,k,hj,by rw [hn,Nat.add_sub_cancel_left],hk,?_⟩
  intro q hq hqZ hqk
  apply hrough q hq hqZ
  rw [hk]
  exact Nat.dvd_trans hqk (Nat.dvd_mul_left k p)

/-- All labels in a single owner fibre spend one product budget,
not a separate copy of the height per rejection. -/
theorem owner_fibre_height {n a P : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (han : a<n)
    (ps : List Nat) (hc : ps.Pairwise Nat.Coprime)
    (hps : ∀ p ∈ ps, Prime p ∧ P≤p ∧ tau p=a) :
    ps.prod ∣ n-a ∧ P^ps.length≤n-a := by
  have hd : ∀ p ∈ ps, p∣n-a := by
    intro p hp
    obtain ⟨hpr,_,he⟩ := hps p hp
    have hi := h.incidence p hpr (by omega)
    rwa [he] at hi
  exact ⟨DelayOwnership.coprime_product_dvd _ ps hc hd,
    DelayOwnership.single_rejection_power_bound han ps hc
      (fun p hp => (hps p hp).2.1) hd⟩

/-- Exact height for a complete collection of distinct prime labels.
The marks list can be deduplicated before applying the result. -/
theorem modulus_dvd_owner_product {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ps as : List Nat)
    (hc : ps.Pairwise Nat.Coprime)
    (hps : ∀ p ∈ ps, Prime p ∧ tau p<n ∧ tau p∈as) :
    ps.prod ∣ (as.map fun a => n-a).prod := by
  apply DelayOwnership.coprime_product_dvd _ ps hc
  intro p hp
  obtain ⟨hpr,ht,hm⟩ := hps p hp
  have hdiv := h.incidence p hpr ht
  clear hps hc hp
  induction as with
  | nil => simp at hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    simp only [List.map_cons,List.prod_cons]
    rcases hm with he|he
    · subst a
      exact Nat.dvd_trans hdiv (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih he) (Nat.dvd_mul_left _ _)

/-- A synchronized owner signature whose modulus exceeds a proposed
endpoint gap cannot represent two different endpoints. The actual
owner-product divisibility above explains why this is uniqueness,
not a contradiction to existence of a compressed signature. -/
theorem synchronized_signature_unique {n m : Nat} (ps : List Nat)
    (a : Nat → Nat) (hc : ps.Pairwise Nat.Coprime)
    (hn : ∀ p ∈ ps, a p≤n ∧ p∣n-a p)
    (hm : ∀ p ∈ ps, a p≤m ∧ p∣m-a p)
    (hgap : n-m<ps.prod ∧ m-n<ps.prod) : n=m := by
  by_cases hnm : n=m
  · exact hnm
  · by_cases hlt : n<m
    · have hdiv : ps.prod ∣ m-n := by
        apply DelayOwnership.coprime_product_dvd _ ps hc
        intro p hp
        have h₁ := hn p hp
        have h₂ := hm p hp
        have hd := Nat.dvd_sub h₂.2 h₁.2
        rwa [show m-a p-(n-a p)=m-n by omega] at hd
      have hle := Nat.le_of_dvd (by omega : 0<m-n) hdiv
      omega
    · have hdiv : ps.prod ∣ n-m := by
        apply DelayOwnership.coprime_product_dvd _ ps hc
        intro p hp
        have h₁ := hn p hp
        have h₂ := hm p hp
        have hd := Nat.dvd_sub h₁.2 h₂.2
        rwa [show n-a p-(m-a p)=n-m by omega] at hd
      have hle := Nat.le_of_dvd (by omega : 0<n-m) hdiv
      omega

/-- An exact finite mass partition. Bounds on removed labels cannot
be silently charged a second time to the retained labels. -/
def mass (ps : List Nat) (w : Nat → Nat) : Nat := (ps.map w).sum

theorem mass_partition (ps : List Nat) (w : Nat → Nat) (keep : Nat → Bool) :
    mass ps w = mass (ps.filter keep) w + mass (ps.filter fun p => !keep p) w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases he : keep p <;> simp [mass,he] at ih ⊢ <;> omega

theorem retained_mass (ps : List Nat) (w : Nat → Nat) (keep : Nat → Bool)
    (s E : Nat) (hs : s≤mass ps w)
    (hE : mass (ps.filter fun p => !keep p) w≤E) :
    s-E≤mass (ps.filter keep) w := by
  have he := mass_partition ps w keep
  omega

/-- Deep-rough rows are forced independently of the selected ledger,
for all positive factor multipliers and all strict endpoints. -/
theorem deep_forced {n a F : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (han : a<n) (hF : 1≤F) (hd : Deep n F a) :
    Fresh n tau a := by
  refine ⟨han,?_⟩
  intro p hp hpa
  by_cases ht : a≤tau p
  · exact ht
  · have hti := h.incidence p hp (by omega)
    have hgap := Nat.dvd_sub hti hpa
    rw [show n-tau p-(n-a)=a-tau p by omega] at hgap
    have hle := Nat.le_of_dvd (by omega : 0<a-tau p) hgap
    have hFa : a≤F*a := by
      simpa using Nat.mul_le_mul_right a hF
    have hh := hd p hp hpa
    omega

/-- Every sufficiently late upper label pays at a genuine selected
owner in the omitted proper fringe. No hypothesis on lower labels. -/
theorem late_owner_in_fringe {n D L P J F p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hP : L≤P) (hJ : 1≤J) (hF : 1≤F)
    (hp : LateLabel n D P J tau p) :
    0<tau p ∧ L≤tau p ∧ tau p<D ∧ Fresh n tau (tau p) ∧
      ¬ Deep n F (tau p) := by
  have hb := label_bound h hp.1
  have hpp := hp.2.1
  have ht := hp.2.2
  have hJp : p≤J*p := by simpa using Nat.mul_le_mul_right p hJ
  have hF' : tau p≤F*tau p := by
    simpa using Nat.mul_le_mul_right (tau p) hF
  refine ⟨by omega,by omega,hb.2.1,
    ((ledger_to_schedule h).owns p hp.1.1 _ hb.2.2.1 |>.mp rfl).1,?_⟩
  intro hd
  have hh := hd p hp.1.1 hb.2.2.2
  omega

/-- Use a common integer scale for the reciprocal weights (e.g. n!).
This exact joint partition does not assume an asymptotic fringe bound. -/
noncomputable def weightedWhere (ds : List Nat) (w : Nat → Nat)
    (P : Nat → Prop) : Nat := by
  classical
  exact mass ds (fun d => if P d then w d else 0)

theorem joint_partition {n L F : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hF : 1≤F) (ds : List Nat) (w : Nat → Nat)
    (hs : ∀ d∈ds, 0<d ∧ d<n) :
    weightedWhere ds w (Fresh n tau) =
      weightedWhere ds w (fun d => d<L ∧ Fresh n tau d) +
      weightedWhere ds w (fun d => L≤d ∧ Deep n F d) +
      weightedWhere ds w (fun d => L≤d ∧ Fresh n tau d ∧ ¬ Deep n F d) := by
  classical
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd := hs d (by simp)
    have htail := ih (fun e he => hs e (List.mem_cons_of_mem d he))
    have hdf : Deep n F d → Fresh n tau d := deep_forced h hd.2 hF
    simp only [weightedWhere,mass,List.map_cons,List.sum_cons] at htail ⊢
    by_cases hl : d<L
    · have hu : ¬ L≤d := by omega
      simp [hl,hu]
      omega
    · have hu : L≤d := by omega
      by_cases hdeep : Deep n F d
      · have hf := hdf hdeep
        simp [hl,hu,hdeep,hf]
        omega
      · by_cases hf : Fresh n tau d <;> simp [hl,hu,hdeep,hf] <;> omega

end Erdos460.JointCompression

#print axioms Erdos460.JointCompression.rejection_label
#print axioms Erdos460.JointCompression.label_bound
#print axioms Erdos460.JointCompression.inactive_of_positive_owner
#print axioms Erdos460.JointCompression.two_reservoirs
#print axioms Erdos460.JointCompression.owner_cofactor_cell
#print axioms Erdos460.JointCompression.owner_fibre_height
#print axioms Erdos460.JointCompression.modulus_dvd_owner_product
#print axioms Erdos460.JointCompression.mass_partition
#print axioms Erdos460.JointCompression.retained_mass

#print axioms Erdos460.JointCompression.synchronized_signature_unique

#print axioms Erdos460.JointCompression.deep_forced
#print axioms Erdos460.JointCompression.late_owner_in_fringe
#print axioms Erdos460.JointCompression.joint_partition
