import AcquisitionFixedPoint

/-! Prime residues and selected owners. The same profile can be
realised at different endpoints, with different scans past its cutoff. -/
namespace Erdos460.Acquisition.Profile

def Realizes (n D : Nat) (r : Nat → Nat) : Prop :=
  D < n ∧ ∀ p, Prime p → p ≤ D → n % p = r p

def Active (r : Nat → Nat) (p : Nat) (S : Nat → Prop) : Prop :=
  r p < p ∧ S (r p)

def Avoids (r : Nat → Nat) (a : Nat) : Prop :=
  ∀ p, Prime p → p ≤ a → a % p ≠ r p

theorem mark_iff {n p a : Nat} (ha : a ≤ n) :
    p ∣ n-a ↔ a % p = n % p := by
  constructor
  · rintro ⟨k,hk⟩
    have he : n = a+k*p := by rw [Nat.mul_comm]; omega
    rw [he, Nat.add_mul_mod_self_right]
  · intro h
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)

theorem shared_gap {n a b p : Nat} (ha : a<n) (hb : b<a)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : p≤a := by
  have hd := Nat.dvd_sub hpb hpa
  rw [show n-b-(n-a)=a-b by omega] at hd
  have := Nat.le_of_dvd (by omega : 0<a-b) hd
  omega

/-- Only the smaller of the two cutoffs needs to be realised. No
active-residue hypothesis is needed for a pre-existing seed. -/
theorem stable {n m D : Nat} {r S T}
    (gn : Greedy n S) (gm : Greedy m T) (rn : Realizes n D r)
    (rm : Realizes m D r) (a : Nat) (ha : a≤D) : S a ↔ T a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have hn := rn.1
    have hm := rm.1
    have col (b : Nat) (hb : b<a) : Nat.Coprime (n-a) (n-b) ↔ Nat.Coprime (m-a) (m-b) := by
      rw [coprime_iff_no_common_prime (by omega : 0<n-a),
          coprime_iff_no_common_prime (by omega : 0<m-a)]
      constructor
      · intro h p hp hpa hpb
        have hle := shared_gap (by omega : a<m) hb hpa hpb
        have he := (rm.2 p hp (by omega)).trans (rn.2 p hp (by omega)).symm
        exact h p hp ((mark_iff (by omega : a≤n)).mpr
          (((mark_iff (by omega : a≤m)).mp hpa).trans he))
          ((mark_iff (by omega : b≤n)).mpr (((mark_iff (by omega : b≤m)).mp hpb).trans he))
      · intro h p hp hpa hpb
        have hle := shared_gap (by omega : a<n) hb hpa hpb
        have he := (rn.2 p hp (by omega)).trans (rm.2 p hp (by omega)).symm
        exact h p hp ((mark_iff (by omega : a≤m)).mpr
          (((mark_iff (by omega : a≤n)).mp hpa).trans he))
          ((mark_iff (by omega : b≤m)).mpr (((mark_iff (by omega : b≤n)).mp hpb).trans he))
    rw [gn a, gm a]
    exact ⟨fun h => ⟨by omega,fun b hb htb =>
      (col b hb).mp (h.2 b hb ((ih b hb (by omega)).mpr htb))⟩,
      fun h => ⟨by omega,fun b hb hsb =>
      (col b hb).mpr (h.2 b hb ((ih b hb (by omega)).mp hsb))⟩⟩

theorem first_owner {n D p : Nat} {r S} (g : Greedy n S)
    (hr : Realizes n D r) (hp : Prime p) (hD : p≤D) (h : Active r p S) :
    owner n S p = r p := by
  have hlt := h.1
  have := hr.1
  apply (owner_spec g hp (by omega : r p<n)).mpr
  refine ⟨h.2,(mark_iff (by omega)).mpr ?_⟩
  rw [Nat.mod_eq_of_lt hlt, hr.2 p hp hD]

theorem forced {n D a : Nat} {r S} (g : Greedy n S)
    (hr : Realizes n D r) (ha : a≤D) (hc : Avoids r a) : S a := by
  have := hr.1
  refine (g a).mpr ⟨by omega,?_⟩
  intro b hb _
  apply (coprime_iff_no_common_prime (by omega : 0<n-a)).mpr
  intro p hp hpa hpb
  have hle := shared_gap (by omega : a<n) hb hpa hpb
  exact hc p hp hle (((mark_iff (by omega : a≤n)).mp hpa).trans (hr.2 p hp (by omega)))

/-- A single hit on an active first residue suffices to reject. -/
theorem active_obstruction {n D a p : Nat} {r S} (g : Greedy n S)
    (hr : Realizes n D r) (ha : a≤D) (hp : Prime p) (hpa : p≤a)
    (act : Active r p S) (hit : a%p=r p) : ¬ S a := by
  intro hs
  have := hr.1
  have ho := first_owner g hr hp (by omega) act
  have hm := (mark_iff (by omega : a≤n)).mpr (hit.trans (hr.2 p hp (by omega)).symm)
  have ho' := (owner_spec g hp (by omega : a<n)).mpr ⟨hs,hm⟩
  have := act.1
  omega

theorem active_iff {n D a : Nat} {r S} (g : Greedy n S)
    (hr : Realizes n D r) (ha : a≤D)
    (act : ∀ p, Prime p → p≤a → Active r p S) : S a ↔ Avoids r a := by
  refine ⟨?_,forced g hr ha⟩
  intro hs p hp hpa he
  exact active_obstruction g hr ha hp hpa (act p hp hpa) he hs

#print axioms mark_iff
#print axioms shared_gap
#print axioms stable
#print axioms first_owner
#print axioms forced
#print axioms active_iff
#print axioms active_obstruction
end Erdos460.Acquisition.Profile
