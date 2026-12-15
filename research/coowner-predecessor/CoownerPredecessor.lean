import AcquisitionFixedPoint
set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.Acquisition

/-- An eligible delayed occurrence in a wheel with all small primes reserved
has a genuine positive earlier owner of a prime larger than the wheel cutoff. -/
theorem eligible_delayed_large_blocker {n d p Y : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : d < n) (hp : Prime p) (hpd : p ∣ n-d)
    (ht : d < tau p) (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n) :
    ∃ r, Prime r ∧ Y < r ∧ r ≠ p ∧ r ∣ n-d ∧
      0 < tau r ∧ tau r < d ∧ r ≤ d-tau r := by
  obtain ⟨r,hr,hrp,hrd,hrt,hrgap⟩ := delayed_gap h hd hp hpd ht
  have hn : ¬ r ∣ n := fun hrn =>
    Nat.not_coprime_of_dvd_of_dvd hr.1 hrd hrn he
  have hlarge : Y < r := by
    by_cases hh : r ≤ Y
    · exact False.elim (hn (hw r hr hh))
    · omega
  have hpos : 0 < tau r := by
    by_cases hz : tau r = 0
    · have hh := h.incidence r hr (by omega)
      rw [hz, Nat.sub_zero] at hh
      exact False.elim (hn hh)
    · omega
  exact ⟨r,hr,hlarge,hrp,hrd,hpos,hrt,hrgap⟩

/-- Two close eligible rows cannot share a large blocker prime. -/
theorem close_rows_no_shared_large_prime {n d e r Y : Nat}
    (hde : d < e) (hen : e < n) (hwidth : e-d ≤ Y) (hr : Y < r)
    (hrd : r ∣ n-d) (hre : r ∣ n-e) : False := by
  have hh := Nat.dvd_sub hrd hre
  rw [show n-d-(n-e)=e-d by omega] at hh
  have hle := Nat.le_of_dvd (by omega : 0 < e-d) hh
  omega

/-- Distinct prime factors of a common mark impose a product cost. -/
theorem distinct_prime_product_dvd {r s m : Nat}
    (hr : Prime r) (hs : Prime s) (hne : r ≠ s)
    (hrm : r ∣ m) (hsm : s ∣ m) : r*s ∣ m := by
  have hc : Nat.Coprime r s := by
    change Nat.gcd r s = 1
    rcases hr.2 _ (Nat.gcd_dvd_left r s) with h1 | h2
    · exact h1
    · have hrs : r ∣ s := h2 ▸ Nat.gcd_dvd_right r s
      rcases hs.2 r hrs with h1 | h2
      · have := hr.1
        omega
      · exact False.elim (hne h2)
  exact hc.mul_dvd_of_dvd_of_dvd hrm hsm

/-- If close distinct delayed rows have the same blocker owner, that owner
must contain two different large primes. In the terminal height regime
this is impossible, giving distinct actual blocker owners, not just primes. -/
theorem close_delayed_rows_owner_separation
    {n d e p q Y : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hde : d < e) (hen : e < n) (hwidth : e-d ≤ Y)
    (hp : Prime p) (hq : Prime q) (hpd : p ∣ n-d) (hqe : q ∣ n-e)
    (hpt : d < tau p) (hqt : e < tau q)
    (hed : Nat.Coprime (n-d) n) (hee : Nat.Coprime (n-e) n)
    (hw : ∀ r, Prime r → r ≤ Y → r ∣ n) :
    ∃ r s, Prime r ∧ Prime s ∧ Y < r ∧ Y < s ∧ r ≠ s ∧
      r ∣ n-d ∧ s ∣ n-e ∧
      0 < tau r ∧ tau r < d ∧ 0 < tau s ∧ tau s < e ∧
      (tau r = tau s → r*s ∣ n-tau r ∧ (Y+1)*(Y+1) ≤ n-tau r) := by
  obtain ⟨r,hr,hrY,_,hrd,hr0,hrd',_⟩ :=
    eligible_delayed_large_blocker h (by omega) hp hpd hpt hed hw
  obtain ⟨s,hs,hsY,_,hse,hs0,hse',_⟩ :=
    eligible_delayed_large_blocker h hen hq hqe hqt hee hw
  have hne : r ≠ s := by
    intro he
    subst s
    exact close_rows_no_shared_large_prime hde hen hwidth hrY hrd hse
  refine ⟨r,s,hr,hs,hrY,hsY,hne,hrd,hse,hr0,hrd',hs0,hse',?_⟩
  intro he
  have hrm := h.incidence r hr (by omega)
  have hsm := h.incidence s hs (by omega)
  rw [← he] at hsm
  have hprod := distinct_prime_product_dvd hr hs hne hrm hsm
  exact ⟨hprod, Nat.le_trans (Nat.mul_le_mul (by omega : Y+1 ≤ r) (by omega : Y+1 ≤ s))
    (Nat.le_of_dvd (by omega : 0 < n-tau r) hprod)⟩

/-- Co-acquired primes induce predecessor rows at the same multiple k
of their prime spacing. Eligibility is essential: at an even anchor k=1
is ineligible for odd primes, whereas k=2 may give genuine rows. -/
theorem coowner_predecessor_separation
    {n t p q Y k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hq : Prime q)
    (hpq : p < q) (hk : 0 < k) (hwidth : k*q-k*p ≤ Y)
    (htq : k*q < t) (htn : t < n) (htp : tau p = t) (htq' : tau q = t)
    (hep : Nat.Coprime (n-(t-k*p)) n)
    (heq : Nat.Coprime (n-(t-k*q)) n)
    (hw : ∀ r, Prime r → r ≤ Y → r ∣ n) :
    ∃ r s, Prime r ∧ Prime s ∧ Y < r ∧ Y < s ∧ r ≠ s ∧
      r ∣ n-(t-k*q) ∧ s ∣ n-(t-k*p) ∧
      0 < tau r ∧ tau r < t-k*q ∧ 0 < tau s ∧ tau s < t-k*p ∧
      (tau r = tau s → r*s ∣ n-tau r ∧ (Y+1)*(Y+1) ≤ n-tau r) := by
  have hmul : k*p < k*q := Nat.mul_lt_mul_of_pos_left hpq hk
  have hkp : 0 < k*p := Nat.mul_pos hk (by have := hp.1; omega)
  have hkq : 0 < k*q := by omega
  have hpm := h.incidence p hp (by omega)
  have hqm := h.incidence q hq (by omega)
  rw [htp] at hpm
  rw [htq'] at hqm
  have hphit : p ∣ n-(t-k*p) := by
    rw [show n-(t-k*p)=n-t+k*p by omega]
    exact Nat.dvd_add hpm (Nat.dvd_mul_left p k)
  have hqhit : q ∣ n-(t-k*q) := by
    rw [show n-(t-k*q)=n-t+k*q by omega]
    exact Nat.dvd_add hqm (Nat.dvd_mul_left q k)
  exact close_delayed_rows_owner_separation h (by omega) (by omega)
    (by omega) hq hp hqhit hphit (by omega) (by omega) heq hep hw

#print axioms coowner_predecessor_separation
#print axioms eligible_delayed_large_blocker
#print axioms close_rows_no_shared_large_prime
#print axioms distinct_prime_product_dvd
#print axioms close_delayed_rows_owner_separation
end Erdos460.Acquisition
