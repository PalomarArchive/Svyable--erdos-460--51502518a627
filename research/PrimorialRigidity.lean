import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.PrimorialRigidity
open Erdos460.Acquisition

/-- Every strict anchored history contains offset 1. -/
theorem one_selected {n : Nat} (hn : 1 < n) : selected n 1 := by
  have hg := selected_greedy n
  apply (hg 1).mpr
  refine ⟨hn, ?_⟩
  intro b hb _
  have hb0 : b = 0 := by omega
  subst b
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro q hq hqnm hqn
  simp only [Nat.sub_zero] at hqn
  have hd := Nat.dvd_sub hqn hqnm
  have heq : n-(n-1)=1 := by omega
  rw [heq] at hd
  have hq1 := Nat.dvd_one.mp hd
  have hqgt : 1 < q := hq.1
  omega

/-- Coprimality with the anchored mark excludes every positive offset
whose value shares a prime factor with the endpoint. -/
theorem anchor_blocks {n a q : Nat} (ha : 0 < a)
    (hq : Prime q) (hqa : q ∣ a) (hqn : q ∣ n) : ¬ selected n a := by
  intro hs
  have hg := selected_greedy n
  have han : a < n := ((hg a).mp hs).1
  have h0 : selected n 0 := greedy_zero hg (by omega)
  have hc : Nat.Coprime (n-a) n := by
    simpa using greedy_pairwise hg hs h0 (by omega : a ≠ 0)
  have hqna : q ∣ n-a := Nat.dvd_sub hqn hqa
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqna hqn hc

/-- If all primes below P divide the endpoint, every composite (and
indeed every offset) strictly between 1 and P is anchor-blocked. -/
theorem small_blocked {n P : Nat}
    (hsmall : ∀ q, Prime q → q < P → q ∣ n)
    {a : Nat} (ha : 2 ≤ a) (hap : a < P) : ¬ selected n a := by
  obtain ⟨q,hq,hqa⟩ := prime_factor (by omega : 1 < a)
  have hqle : q ≤ a := Nat.le_of_dvd (by omega) hqa
  exact anchor_blocks (by omega) hq hqa (hsmall q hq (by omega))

/-- The first prime not dividing n cannot be blocked by the previously
selected offsets 0 and 1. This is an exact chronology lemma. -/
theorem first_missing_prime_selected {n p : Nat}
    (hp : Prime p) (hpn : p < n)
    (hsmall : ∀ q, Prime q → q < p → q ∣ n)
    (hnot : ¬ p ∣ n) : selected n p := by
  have hg := selected_greedy n
  apply (hg p).mpr
  refine ⟨hpn, ?_⟩
  intro b hb hSb
  apply (coprime_iff_no_common_prime (by omega : 0 < n-p)).mpr
  intro q hq hqnp hqnb
  have hb01 : b = 0 ∨ b = 1 := by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · by_cases h1 : b = 1
      · exact Or.inr h1
      · have h2 : 2 ≤ b := by omega
        exact False.elim (small_blocked hsmall h2 hb hSb)
  have hqgt : 1 < q := hq.1
  rcases hb01 with h0 | h1
  · subst b
    simp only [Nat.sub_zero] at hqnb
    have hd := Nat.dvd_sub hqnb hqnp
    have heq : n-(n-p)=p := by omega
    rw [heq] at hd
    have he : q = p := (hp.2 q hd).resolve_left (by omega)
    exact hnot (he ▸ hqnb)
  · subst b
    have hd := Nat.dvd_sub hqnb hqnp
    have heq : (n-1)-(n-p)=p-1 := by omega
    rw [heq] at hd
    have hqle : q ≤ p-1 := Nat.le_of_dvd (by omega) hd
    have hqn : q ∣ n := hsmall q hq (by omega)
    have hqp : q ∣ p := by
      have hz := Nat.dvd_sub hqn hqnp
      rwa [show n-(n-p)=p by omega] at hz
    have he : q = p := (hp.2 q hqp).resolve_left (by omega)
    omega

/-- One direction of primorial rigidity: a quiet strict prefix forces
every prime in that prefix to divide the endpoint. The induction is on
prime values, not on artificial blocker assignments. -/
theorem prefix_forces_primes {n D : Nat} (hDn : D < n)
    (hquiet : ∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) :
    ∀ p, Prime p → p ≤ D → p ∣ n := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp hpD
    by_cases hdiv : p ∣ n
    · exact hdiv
    · have hsmall : ∀ q, Prime q → q < p → q ∣ n := by
        intro q hq hqp
        exact ih q hqp hq (by omega)
      have hsel := first_missing_prime_selected hp (by omega) hsmall hdiv
      exact False.elim (hquiet p (by have := hp.1; omega) hpD hsel)

/-- The converse: every offset 2..D has a prime divisor <=D,
which the anchor already owns. -/
theorem primes_force_quiet {n D : Nat}
    (hall : ∀ p, Prime p → p ≤ D → p ∣ n) :
    ∀ a, 2 ≤ a → a ≤ D → ¬ selected n a := by
  intro a ha haD
  obtain ⟨q,hq,hqa⟩ := prime_factor (by omega : 1 < a)
  have hqD : q ≤ D :=
    Nat.le_trans (Nat.le_of_dvd (by omega : 0 < a) hqa) haD
  exact anchor_blocks (by omega) hq hqa (hall q hq hqD)

/-- A finite initial interval has no selected positive offsets after 1
if and only if the endpoint contains every prime through D. -/
theorem quiet_prefix_iff {n D : Nat} (hDn : D < n) :
    (∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) ↔
    (∀ p, Prime p → p ≤ D → p ∣ n) := by
  exact ⟨prefix_forces_primes hDn, primes_force_quiet⟩

/-- Pairwise coprimality of distinct primes, for the core-only Prime predicate. -/
private theorem primes_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0 < p)).mpr
  intro r hr hrp hrq
  have er : r = p := (hp.2 r hrp).resolve_left (by have := hr.1; omega)
  have eq : r = q := (hq.2 r hrq).resolve_left (by have := hr.1; omega)
  exact hne (er.symm.trans eq)

/-- Product of distinct prime divisors of one integer divides it. -/
private theorem product_prime_dvd (qs : List Nat) (k : Nat)
    (hp : ∀ q ∈ qs, Prime q) (hn : qs.Nodup) (hd : ∀ q ∈ qs, q ∣ k) :
    qs.prod ∣ k := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have hq := hp q (by simp)
    have hr : ∀ r ∈ qs, q.Coprime r := by
      intro r h
      exact primes_coprime hq (hp r (by simp [h])) (by
        intro e
        exact hnot (e.symm ▸ h))
    have hc : q.Coprime qs.prod := by
      clear ih hnot hp hd hnd hn
      induction qs with
      | nil => simp
      | cons r rs ih =>
        rw [List.prod_cons]
        exact (hr r (by simp)).mul_right (ih (fun s hs => hr s (by simp [hs])))
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd (hd q (by simp))
      (ih (fun r h => hp r (by simp [h])) hnd
        (fun r h => hd r (by simp [h])))

/-- List of the primes at most D, using only the core prime predicate. -/
noncomputable def primeList (D : Nat) : List Nat := by
  classical
  exact (List.range (D+1)).filter (fun p => decide (Prime p))

noncomputable def primorial (D : Nat) : Nat := (primeList D).prod

private theorem mem_primeList {p D : Nat} :
    p ∈ primeList D ↔ Prime p ∧ p ≤ D := by
  classical
  simp [primeList, Nat.lt_succ_iff, and_comm]

private theorem primeList_nodup (D : Nat) : (primeList D).Nodup := by
  classical
  unfold primeList
  exact List.Pairwise.filter _ (show (List.range (D+1)).Nodup from List.nodup_range)

private theorem mem_dvd_product (q : Nat) :
    ∀ qs : List Nat, q ∈ qs → q ∣ qs.prod
  | [], h => by simp at h
  | r :: rs, h => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with h0 | htail
    · subst r
      exact ⟨rs.prod, rfl⟩
    · obtain ⟨k,hk⟩ := mem_dvd_product q rs htail
      refine ⟨r*k, ?_⟩
      rw [hk]
      simp only [Nat.mul_left_comm]

/-- Exact arithmetic form of the primorial modulus; no asymptotic
theorem or custom axiom enters this statement. -/
theorem primorial_dvd_iff {n D : Nat} :
    primorial D ∣ n ↔ ∀ p, Prime p → p ≤ D → p ∣ n := by
  constructor
  · intro hd p hp hpD
    have hm : p ∈ primeList D := mem_primeList.mpr ⟨hp,hpD⟩
    exact Nat.dvd_trans (mem_dvd_product p (primeList D) hm) hd
  · intro hall
    unfold primorial
    apply product_prime_dvd (primeList D) n
    · intro q hq
      exact (mem_primeList.mp hq).1
    · exact primeList_nodup D
    · intro q hq
      obtain ⟨hqprime,hqD⟩ := mem_primeList.mp hq
      exact hall q hqprime hqD

/-- Exact primorial rigidity in the strict, anchored greedy history. -/
theorem quiet_prefix_primorial_iff {n D : Nat} (hDn : D < n) :
    (∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) ↔ primorial D ∣ n := by
  rw [quiet_prefix_iff hDn, primorial_dvd_iff]

/-- The entire prefix support is exactly {1} iff the primorial divides n. -/
theorem exact_positive_prefix_iff {n D : Nat} (hDn : D < n) (hD : 1 ≤ D) :
    (∀ a, 1 ≤ a → a ≤ D → (selected n a ↔ a = 1)) ↔ primorial D ∣ n := by
  rw [← quiet_prefix_primorial_iff hDn]
  constructor
  · intro h a ha haD hs
    have he := (h a (by omega) haD).mp hs
    omega
  · intro h a ha haD
    constructor
    · intro hs
      by_cases h1 : a = 1
      · exact h1
      · exact False.elim (h a (by omega) haD hs)
    · intro ha1
      subst a
      exact one_selected (by omega)

/-- The first missing prime is exactly the first possible escape after 1. -/
theorem first_escape {n p : Nat} (hp : Prime p) (hpn : p < n)
    (hsmall : ∀ q, Prime q → q < p → q ∣ n) (hnot : ¬ p ∣ n) :
    selected n p ∧ ∀ a, 2 ≤ a → a < p → ¬ selected n a := by
  exact ⟨first_missing_prime_selected hp hpn hsmall hnot,
    fun _ ha hap => small_blocked hsmall ha hap⟩

/-- Suppressing a finite prefix forces the endpoint to have at least
the primorial's integer height. It does not bound the deep tail. -/
theorem quiet_prefix_height {n D : Nat} (hDn : D < n)
    (hquiet : ∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) :
    primorial D ≤ n := by
  exact Nat.le_of_dvd (by omega : 0 < n)
    ((quiet_prefix_primorial_iff hDn).mp hquiet)

#print axioms one_selected
#print axioms anchor_blocks
#print axioms small_blocked
#print axioms first_missing_prime_selected
#print axioms prefix_forces_primes
#print axioms primes_force_quiet
#print axioms quiet_prefix_iff
#print axioms primorial_dvd_iff
#print axioms quiet_prefix_primorial_iff
#print axioms exact_positive_prefix_iff
#print axioms first_escape
#print axioms quiet_prefix_height

end Erdos460.PrimorialRigidity
