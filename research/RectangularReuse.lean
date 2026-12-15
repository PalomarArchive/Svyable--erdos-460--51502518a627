import AcquisitionFixedPoint

namespace Erdos460.RectangularReuse
open Erdos460.Acquisition

/-- In the actual strict anchored scan, offset one is always selected
when it exists. -/
theorem first_offset_selected {n : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hn : 1 < n) : S 1 := by
  apply (h 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a = 0 := by omega
  subst a
  rw [Nat.sub_zero]
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro p hp hp1 hp0
  have hg := Nat.dvd_sub hp0 hp1
  rw [show n-(n-1)=1 by omega, Nat.dvd_one] at hg
  have := hp.1
  omega

/-- Any positive stride from owner one divisible by an acquired prime
is a genuinely rejected offset, not a merely feasible ledger row. -/
theorem rejected_by_one {n d q : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hd : d < n) (hd1 : 1 < d)
    (hq : Prime q) (hqn : q ∣ n-1) (hqd : q ∣ d-1) : ¬ S d := by
  intro hs
  have hc := ((h d).mp hs).2 1 hd1 (first_offset_selected h (by omega))
  have hm := Nat.dvd_sub hqn hqd
  rw [show n-1-(d-1)=n-d by omega] at hm
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hm hqn hc

/-- All positive occurrences of a prime before its Jth next hit are
in the exact first-J residue slots. -/
theorem first_hit_index {n p r J d : Nat}
    (hr : n % p = r) (hd : d < n) (hpd : p ∣ n-d)
    (hD : d < r+J*p) :
    ∃ j < J, d = r+j*p := by
  have hsum : n-d+d=n := by omega
  have he : n % p = d % p := by
    calc
      _ = ((n-d)+d) % p := congrArg (fun x : Nat => x % p) hsum.symm
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpd, Nat.zero_add, Nat.mod_mod]
  have hmod : d % p = r := he.symm.trans hr
  have hh := Nat.mod_add_div d p
  rw [hmod] at hh
  have hj : d/p < J := by
    by_cases hlt : d/p < J
    · exact hlt
    · have hm := Nat.mul_le_mul_left p (show J ≤ d/p by omega)
      rw [Nat.mul_comm p J] at hm
      omega
  exact ⟨d/p,hj,by rw [Nat.mul_comm (d/p) p]; exact hh.symm⟩

/-- Every listed residue slot is a real incidence of the target. -/
theorem slot_incidence {n p r j : Nat} (hr : n % p = r) :
    p ∣ n-(r+j*p) := by
  have hh := Nat.mod_add_div n p
  rw [hr] at hh
  have hnr : p ∣ n-r := ⟨n/p,by omega⟩
  have hjp : p ∣ j*p := ⟨j,Nat.mul_comm j p⟩
  have hd := Nat.dvd_sub hnr hjp
  rw [show n-r-j*p=n-(r+j*p) by omega] at hd
  exact hd

/-- The same earlier blocker labels can be reused across ALL target
primes, and all of each target's first J hits really are rejected.
The congruences are explicit hypotheses; a separate CRT construction
in the research note realizes them on arbitrary finite anchor wheels. -/
theorem rectangular_reuse {n r K J : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hn : 1 < n) (hr1 : 1 < r)
    (p q : Nat → Nat)
    (hp : ∀ i, i < K → Prime (p i))
    (hq : ∀ j, j < J → Prime (q j))
    (howner : ∀ j, j < J → q j ∣ n-1)
    (hres : ∀ i, i < K → n % p i = r)
    (hheight : ∀ i, i < K → r+J*p i ≤ n)
    (hslot : ∀ i, i < K → ∀ j, j < J → q j ∣ (r+j*p i)-1) :
    (∀ j, j < J → owner n S (q j) = 1) ∧
    (∀ i, i < K → r+J*p i ≤ owner n S (p i)) ∧
    (∀ i, i < K → ∀ j, j < J →
      p i ∣ n-(r+j*p i) ∧ ¬ S (r+j*p i)) := by
  have hreject : ∀ i, i < K → ∀ j, j < J → ¬ S (r+j*p i) := by
    intro i hi j hj
    have hpos : 0 < p i := by have := (hp i hi).1; omega
    have hm := Nat.mul_lt_mul_of_pos_right hj hpos
    have hD := hheight i hi
    exact rejected_by_one h (by omega) (by omega) (hq j hj) (howner j hj)
      (hslot i hi j hj)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    exact (owner_spec h (hq j hj) hn).mpr ⟨first_offset_selected h hn,howner j hj⟩
  · intro i hi
    by_cases hgood : r+J*p i ≤ owner n S (p i)
    · exact hgood
    · have ht : owner n S (p i) < r+J*p i := by omega
      have htn : owner n S (p i) < n := by have := hheight i hi; omega
      have hs := (owner_spec h (hp i hi) htn).mp rfl
      obtain ⟨j,hj,he⟩ := first_hit_index (hres i hi) htn hs.2 ht
      exact False.elim (hreject i hi j hj (he ▸ hs.1))
  · intro i hi j hj
    exact ⟨slot_incidence (hres i hi),hreject i hi j hj⟩

/-- Nonzero columns really give distinct offsets for distinct target
prime labels: shared hits at the zero column cannot explain the reuse. -/
theorem nonzero_column_injective {r j u v : Nat} (hj : 0 < j)
    (h : r+j*u = r+j*v) : u = v := by
  by_cases hu : u < v
  · have hm := Nat.mul_lt_mul_of_pos_left hu hj
    omega
  · by_cases hv : v < u
    · have hm := Nat.mul_lt_mul_of_pos_left hv hj
      omega
    · omega

end Erdos460.RectangularReuse

#print axioms Erdos460.RectangularReuse.first_offset_selected
#print axioms Erdos460.RectangularReuse.rejected_by_one
#print axioms Erdos460.RectangularReuse.first_hit_index
#print axioms Erdos460.RectangularReuse.slot_incidence
#print axioms Erdos460.RectangularReuse.rectangular_reuse
#print axioms Erdos460.RectangularReuse.nonzero_column_injective
