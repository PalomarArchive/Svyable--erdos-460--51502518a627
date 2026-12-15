import Init

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ReuseCapacity

/-- Pairwise coprime factors multiply inside any common multiple. -/
theorem coprime_prod {q : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, Nat.Coprime q p) : Nat.Coprime q ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    exact (h p (by simp)).mul_right (ih (fun r hr => h r (by simp [hr])))

theorem pairwise_prod_dvd {ps : List Nat} {m : Nat}
    (hc : ps.Pairwise Nat.Coprime) (hd : ∀ p ∈ ps, p ∣ m) :
    ps.prod ∣ m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (coprime_prod hc.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hc.2 (fun r hr => hd r (by simp [hr])))

theorem dvd_prod_of_mem {xs : List Nat} {p x : Nat}
    (hx : x ∈ xs) (hd : p ∣ x) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (ih hy) (Nat.dvd_mul_left _ _)

theorem pow_length_le_prod {P : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, P ≤ p) : P^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun r hr => h r (by simp [hr]))) (h p (by simp))

theorem prod_le_pow_length {P : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, p ≤ P) : ps.prod ≤ P^ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun r hr => h r (by simp [hr]))) (h p (by simp))

theorem prod_pos_of_all {xs : List Nat}
    (h : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Actual q-blocker hits have the parity-adjusted progression spacing.
The assumption that both offsets are odd follows from anchor eligibility
at an even anchor. -/
theorem blocker_progression {n a d q : Nat}
    (ha : a < d) (hd : d < n) (_hq : 0 < q)
    (h2q : Nat.Coprime 2 q) (haodd : a % 2 = 1) (hdodd : d % 2 = 1)
    (hqa : q ∣ n-a) (hqd : q ∣ n-d) :
    ∃ j : Nat, 1 ≤ j ∧ d = a + 2*q*j := by
  have hgap : q ∣ d-a := by
    have hh := Nat.dvd_sub hqa hqd
    rwa [show (n-a)-(n-d) = d-a by omega] at hh
  have htwo : 2 ∣ d-a := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨j, hj⟩ := h2q.mul_dvd_of_dvd_of_dvd htwo hgap
  have hjpos : 1 ≤ j := by
    by_cases hz : j = 0
    · simp [hz] at hj
      omega
    · omega
  exact ⟨j, hjpos, by omega⟩

/-- Every actual anchor-eligible offset is odd when the anchor is even. -/
theorem eligible_odd {n d : Nat} (heven : 2 ∣ n) (_hd : d < n)
    (hc : Nat.Coprime (n-d) n) : d % 2 = 1 := by
  by_cases h : d % 2 = 1
  · exact h
  have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  have hm := Nat.dvd_sub heven hd2
  have hh := Nat.dvd_gcd hm heven
  rw [hc] at hh
  have := Nat.le_of_dvd (by decide : 0 < 1) hh
  omega

/-- Exact cofactor list for all possible later q-hits up to D.
Use this rather than the full rejected marks: it removes q at every hit. -/
def cofactors (n a q D : Nat) : List Nat :=
  (List.range ((D-a)/(2*q))).map fun i => (n-(a+2*q*(i+1)))/q

theorem cofactor_mem {n a q D d : Nat} (ha : a < d) (hd : d ≤ D)
    (hDn : D < n) (hq : 0 < q) (h2q : Nat.Coprime 2 q)
    (haodd : a % 2 = 1) (hdodd : d % 2 = 1)
    (hqa : q ∣ n-a) (hqd : q ∣ n-d) :
    (n-d)/q ∈ cofactors n a q D := by
  obtain ⟨j, hj, he⟩ := blocker_progression ha (by omega) hq h2q haodd hdodd hqa hqd
  have hjle : j ≤ (D-a)/(2*q) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
    rw [Nat.mul_comm]
    omega
  unfold cofactors
  apply List.mem_map.mpr
  refine ⟨j-1, List.mem_range.mpr (by omega), ?_⟩
  rw [show j-1+1 = j by omega, ← he]

/-- Cross-prime aggregate capacity. A list of mutually coprime delayed
prime factors, each with an actual anchor-eligible hit on this q-column,
divides the product of the exact possible cofactors. Repeated hits do
not multiply the same prime, and different primes may share a hit.
No injectivity across delayed primes is assumed. -/
theorem reuse_product_dvd {n a q D : Nat} {ps : List Nat}
    (hDn : D < n) (hq : 0 < q) (h2q : Nat.Coprime 2 q)
    (heven : 2 ∣ n) (ha : a < n) (hca : Nat.Coprime (n-a) n)
    (hqa : q ∣ n-a) (hc : ps.Pairwise Nat.Coprime)
    (hhit : ∀ p ∈ ps, Nat.Coprime p q ∧ ∃ d, a < d ∧ d ≤ D ∧
      Nat.Coprime (n-d) n ∧ p ∣ n-d ∧ q ∣ n-d) :
    ps.prod ∣ (cofactors n a q D).prod := by
  apply pairwise_prod_dvd hc
  intro p hp
  obtain ⟨hpq, d, had, hdD, hcd, hpd, hqd⟩ := hhit p hp
  have hmem := cofactor_mem had hdD hDn hq h2q
    (eligible_odd heven ha hca) (eligible_odd heven (by omega) hcd) hqa hqd
  have hdiv : p ∣ (n-d)/q :=
    (Nat.dvd_div_iff_mul_dvd hqd).mpr (hpq.symm.mul_dvd_of_dvd_of_dvd hqd hpd)
  exact dvd_prod_of_mem hmem hdiv

/-- Quantitative consequence of the exact cofactor divisibility:
P^k ≤ product of cofactors ≤ ((n-a)/q)^floor((D-a)/(2q)).
This is an unconditional finite bound; no asymptotic or smallness claim. -/
theorem reuse_capacity {n a q D P : Nat} {ps : List Nat}
    (hDn : D < n) (hq : 0 < q) (h2q : Nat.Coprime 2 q)
    (heven : 2 ∣ n) (ha : a < n) (hca : Nat.Coprime (n-a) n)
    (hqa : q ∣ n-a) (hc : ps.Pairwise Nat.Coprime)
    (hP : ∀ p ∈ ps, P ≤ p)
    (hhit : ∀ p ∈ ps, Nat.Coprime p q ∧ ∃ d, a < d ∧ d ≤ D ∧
      Nat.Coprime (n-d) n ∧ p ∣ n-d ∧ q ∣ n-d) :
    P^ps.length ≤ (cofactors n a q D).prod ∧
    (cofactors n a q D).prod ≤ ((n-a)/q)^((D-a)/(2*q)) := by
  have hdvd := reuse_product_dvd hDn hq h2q heven ha hca hqa hc hhit
  have hpos : 0 < (cofactors n a q D).prod := by
    have aux : ∀ i ∈ List.range ((D-a)/(2*q)), 0 < (n-(a+2*q*(i+1)))/q := by
      intro i hi
      have hil := List.mem_range.mp hi
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp
        (show i+1 ≤ (D-a)/(2*q) by omega)
      have hmark : 0 < n-(a+2*q*(i+1)) := by
        rw [Nat.mul_comm] at hmul
        omega
      have hqd : q ∣ n-(a+2*q*(i+1)) := by
        have hstride : q ∣ 2*q*(i+1) := Nat.dvd_trans
          (Nat.dvd_mul_left q 2) (Nat.dvd_mul_right (2*q) (i+1))
        have hsub := Nat.dvd_sub hqa hstride
        rwa [show (n-a)-2*q*(i+1) = n-(a+2*q*(i+1)) by omega] at hsub
      exact (Nat.le_div_iff_mul_le hq).mpr (by
        simpa using Nat.le_of_dvd hmark hqd)
    have allpos : ∀ x ∈ cofactors n a q D, 0 < x := by
      intro x hx
      unfold cofactors at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact aux i hi
    exact prod_pos_of_all allpos
  refine ⟨Nat.le_trans (pow_length_le_prod hP) (Nat.le_of_dvd hpos hdvd), ?_⟩
  have hupper : ∀ x ∈ cofactors n a q D, x ≤ (n-a)/q := by
    intro x hx
    unfold cofactors at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.div_le_div_right (by omega)
  have h := prod_le_pow_length hupper
  simpa [cofactors] using h

/-- Exact anchored acceptance relation, in the same offset coordinates
as the earlier EscapeFormal and EarliestOwner cores. -/
def Greedy (n : Nat) (sel : Nat → Bool) : Prop :=
  ∀ a : Nat, sel a = true ↔
    1 ≤ a ∧ a < n ∧ Nat.Coprime (n-a) n ∧
    ∀ b : Nat, b < a → sel b = true → Nat.Coprime (n-a) (n-b)

/-- An actual later selected owner of p is coprime to an earlier selected
owner of q, so the two factors are coprime even without a prime axiom. -/
theorem delayed_factor_coprime {n a t p q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ha : sel a = true) (ht : sel t = true)
    (hat : a < t) (hp : p ∣ n-t) (hq : q ∣ n-a) :
    Nat.Coprime p q :=
  Nat.Coprime.coprime_dvd_right hq
    (Nat.Coprime.coprime_dvd_left hp (((h t).mp ht).2.2.2 a hat ha))

/-- A nonunit owned factor forces rejection at each later hit. -/
theorem actual_hit_rejected {n a d q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ha : sel a = true) (had : a < d) (hq : 2 ≤ q)
    (hqa : q ∣ n-a) (hqd : q ∣ n-d) : sel d = false := by
  cases hd : sel d with
  | false => rfl
  | true =>
    have hc := ((h d).mp hd).2.2.2 a had ha
    have hg := Nat.dvd_gcd hqd hqa
    rw [hc] at hg
    have := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega

/-- Main finite theorem: arbitrary reuse across distinct actual delayed
factors is bounded by the exact cofactor product of the blocker column.
No assumed injective matching across delayed primes. The hypotheses
describe actual earlier and later selections in the same greedy scan. -/
theorem greedy_delayed_capacity {n a q D P : Nat} {ps : List Nat}
    {sel : Nat → Bool} (h : Greedy n sel)
    (heven : 2 ∣ n) (hDn : D < n) (hq : 2 ≤ q)
    (ha : sel a = true) (hqa : q ∣ n-a)
    (hc : ps.Pairwise Nat.Coprime) (hP : ∀ p ∈ ps, P ≤ p)
    (hhit : ∀ p ∈ ps, ∃ d t, a < d ∧ d ≤ D ∧ d < t ∧
      sel t = true ∧ Nat.Coprime (n-d) n ∧
      p ∣ n-d ∧ q ∣ n-d ∧ p ∣ n-t) :
    ps.prod ∣ (cofactors n a q D).prod ∧
    P^ps.length ≤ (cofactors n a q D).prod ∧
    (cofactors n a q D).prod ≤ ((n-a)/q)^((D-a)/(2*q)) ∧
    (∀ p ∈ ps, ∃ d t, a < d ∧ d ≤ D ∧ d < t ∧
      sel d = false ∧ sel t = true ∧ Nat.Coprime (n-d) n ∧
      p ∣ n-d ∧ q ∣ n-d ∧ p ∣ n-t) := by
  have hca := ((h a).mp ha).2.2.1
  have han := ((h a).mp ha).2.1
  have h2q : Nat.Coprime 2 q :=
    (Nat.Coprime.coprime_dvd_right heven
      (Nat.Coprime.coprime_dvd_left hqa hca)).symm
  have hit : ∀ p ∈ ps, Nat.Coprime p q ∧ ∃ d, a < d ∧ d ≤ D ∧
      Nat.Coprime (n-d) n ∧ p ∣ n-d ∧ q ∣ n-d := by
    intro p hp
    obtain ⟨d,t,had,hdD,hdt,ht,hcd,hpd,hqd,hpt⟩ := hhit p hp
    exact ⟨delayed_factor_coprime h ha ht (by omega) hpt hqa,
      d,had,hdD,hcd,hpd,hqd⟩
  have bound := reuse_capacity hDn (by omega : 0 < q) h2q heven han hca
    hqa hc hP hit
  refine ⟨reuse_product_dvd hDn (by omega) h2q heven han hca hqa hc hit,
    bound.1,bound.2,?_⟩
  intro p hp
  obtain ⟨d,t,had,hdD,hdt,ht,hcd,hpd,hqd,hpt⟩ := hhit p hp
  exact ⟨d,t,had,hdD,hdt,actual_hit_rejected h ha had hq hqa hqd,
    ht,hcd,hpd,hqd,hpt⟩

#print axioms coprime_prod
#print axioms pairwise_prod_dvd
#print axioms dvd_prod_of_mem
#print axioms blocker_progression
#print axioms eligible_odd
#print axioms cofactor_mem
#print axioms reuse_product_dvd
#print axioms reuse_capacity
#print axioms delayed_factor_coprime
#print axioms actual_hit_rejected
#print axioms greedy_delayed_capacity
end Erdos460.ReuseCapacity
