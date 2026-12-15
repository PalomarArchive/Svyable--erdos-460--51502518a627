import AcquisitionFixedPoint

/-! Mandatory distinct witness primes at a single owner. The CRT and
Linnik construction is in MandatoryOwnerFibre.md; this file proves the
finite transfer on actual ledgers, with no analytic assumptions. -/
namespace Erdos460.Acquisition.Mandatory

open Erdos460.Acquisition

/-- A prime owned strictly before a later occurrence divides the
positive gap, whether or not the later occurrence is accepted. -/
theorem earlier_gap {n d p : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d < n) (hp : Prime p) (hpd : p ∣ n-d)
    (ht : tau p < d) : p ≤ d-tau p := by
  have hpo := h.incidence p hp (by omega)
  have hgap := Nat.dvd_sub hpo hpd
  rw [show n-tau p-(n-d)=d-tau p by omega] at hgap
  exact Nat.le_of_dvd (by omega) hgap

/-- All prime factors above the offset imply a forced acquisition,
independently of any choices in the earlier scan. -/
theorem rough_forced {n a : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (ha : a < n)
    (hr : ∀ p, Prime p → p ∣ n-a → a < p) :
    Fresh n tau a := by
  refine ⟨ha,?_⟩
  intro p hp hpd
  by_cases ht : a ≤ tau p
  · exact ht
  · have hle := earlier_gap h ha hp hpd (by omega)
    have hh := hr p hp hpd
    omega

/-- A demand with only one prime divisor at most its offset admits
no alternative causal witness, regardless of the assignment strategy. -/
theorem mandatory_witness {n a d p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (had : a < d) (hd : d < n)
    (ha : Fresh n tau a) (hp : Prime p)
    (hpa : p ∣ n-a) (hpd : p ∣ n-d)
    (only : ∀ q, Prime q → q ∣ n-d → q ≤ d → q = p) :
    tau p = a ∧ ¬ Fresh n tau d ∧
      ∀ q, Prime q → q ∣ n-d → tau q < d → q = p ∧ tau q = a := by
  have hs := ledger_to_schedule h
  have hown := (hs.owns p hp a ha.1).mpr ⟨ha,hpa⟩
  refine ⟨hown,?_,?_⟩
  · intro hf
    have hh := hf.2 p hp hpd
    omega
  · intro q hq hqd hqt
    have hle := earlier_gap h hd hq hqd hqt
    have he := only q hq hqd (by omega)
    exact ⟨he,he ▸ hown⟩

/-- The same assertion with a purely arithmetic certificate for the
owner, rather than an assumed membership in the greedy set. -/
theorem rough_mandatory {n a d p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (had : a < d) (hd : d < n)
    (hr : ∀ q, Prime q → q ∣ n-a → a < q)
    (hp : Prime p) (hpa : p ∣ n-a) (hpd : p ∣ n-d)
    (only : ∀ q, Prime q → q ∣ n-d → q ≤ d → q = p) :
    tau p = a ∧ ¬ Fresh n tau d ∧
      ∀ q, Prime q → q ∣ n-d → tau q < d → q = p ∧ tau q = a :=
  mandatory_witness h had hd (rough_forced h (by omega) hr) hp hpa hpd only

/-- One row of the finite arithmetic CRT certificate.
The same owner a may have arbitrarily many rows. -/
structure Row (n a : Nat) where
  d : Nat
  p : Nat
  before : a < d
  strict : d < n
  prime : Prime p
  ownerDvd : p ∣ n-a
  demandDvd : p ∣ n-d
  only : ∀ q, Prime q → q ∣ n-d → q ≤ d → q = p

/-- Any valid assignment, even an adversarial one chosen after the
whole scan, must reproduce the prescribed prime label on every row. -/
theorem assignment_forced {n a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau)
    (hr : ∀ q, Prime q → q ∣ n-a → a < q)
    (rows : List (Row n a)) (f : Nat → Nat)
    (hf : ∀ r ∈ rows, Prime (f r.d) ∧ f r.d ∣ n-r.d ∧ tau (f r.d) < r.d) :
    rows.map (fun r => f r.d) = rows.map (fun r => r.p) := by
  apply List.map_congr_left
  intro r hm
  have hh := rough_mandatory h r.before r.strict hr r.prime
    r.ownerDvd r.demandDvd r.only
  obtain ⟨hp,hpd,ht⟩ := hf r hm
  exact (hh.2.2 (f r.d) hp hpd ht).1

/-- The mandatory labels all belong to the very same finite owner
fiber, and remain distinct if the certificate labels are distinct. -/
theorem distinct_mandatory_fibre {n a : Nat} {tau : Nat → Nat}
    (h : Ledger n tau)
    (hr : ∀ q, Prime q → q ∣ n-a → a < q)
    (rows : List (Row n a)) (f : Nat → Nat)
    (hf : ∀ r ∈ rows, Prime (f r.d) ∧ f r.d ∣ n-r.d ∧ tau (f r.d) < r.d)
    (hn : (rows.map (fun r => r.p)).Nodup) :
    (rows.map (fun r => f r.d)).Nodup ∧
      ∀ r ∈ rows, tau (f r.d) = a := by
  refine ⟨by rw [assignment_forced h hr rows f hf]; exact hn,?_⟩
  intro r hm
  have hh := rough_mandatory h r.before r.strict hr r.prime
    r.ownerDvd r.demandDvd r.only
  obtain ⟨hp,hpd,ht⟩ := hf r hm
  exact (hh.2.2 (f r.d) hp hpd ht).2

#print axioms earlier_gap
#print axioms rough_forced
#print axioms mandatory_witness
#print axioms rough_mandatory
#print axioms assignment_forced
#print axioms distinct_mandatory_fibre

end Erdos460.Acquisition.Mandatory
