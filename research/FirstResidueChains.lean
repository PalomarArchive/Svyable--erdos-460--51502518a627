import FirstResidueDescent

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.Acquisition

/-- A causal first-hit edge, in the exact quotient coordinates. -/
structure DebtEdge (n : Nat) (tau : Nat → Nat) (p q : Nat) : Prop where
  childPrime : Prime p
  parentPrime : Prime q
  childBound : p < n
  smaller : q < p
  paid : tau q < n % p
  quotient : q ∣ n / p

/-- Choose an anchor witness whenever the first hit is anchor-ineligible.
A positive parent then certifies that its child's first hit is eligible. -/
def PriorityDebt (n : Nat) (tau : Nat → Nat) (p q : Nat) : Prop :=
  DebtEdge n tau p q ∧ (0 < tau q → Nat.Coprime n (n % p))

private theorem distinct_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  change Nat.gcd p q = 1
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h1 | h2
  · exact h1
  · have hd : p ∣ q := h2 ▸ Nat.gcd_dvd_right p q
    rcases hq.2 _ hd with h1 | h2
    · have := hp.1
      omega
    · exact False.elim (hne h2)

/-- Every edge crosses a positive multiple of the parent prime. -/
theorem debt_gap {n p q : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (e : DebtEdge n tau p q) : q ∣ n % p - tau q := by
  have hp0 : 0 < p := by have := e.childPrime.1; omega
  have hrp := Nat.mod_lt n hp0
  have hqt : tau q < n := by have := e.paid; have := e.childBound; omega
  have hqm := h.incidence q e.parentPrime hqt
  have hh := Nat.mod_add_div n p
  have he : n - n % p = p * (n/p) := by omega
  have hqr : q ∣ n - n % p := by
    rw [he]
    obtain ⟨j,hj⟩ := e.quotient
    refine ⟨p*j, ?_⟩
    simp [hj, Nat.mul_left_comm]
  have hd := Nat.dvd_sub hqm hqr
  rwa [show n-tau q-(n-n%p)=n%p-tau q by have := e.paid; have := e.childBound; omega] at hd

/-- No eligibility or parity assumption: late-to-late edges contract
strictly by a factor two, including odd endpoints. -/
theorem late_parent_contract {n p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (e : DebtEdge n tau p q) (hl : q < tau q) :
    2*q < p := by
  have hp0 : 0 < p := by have := e.childPrime.1; omega
  have hrp := Nat.mod_lt n hp0
  have he := e.paid
  have hg := Nat.le_of_dvd (by omega : 0 < n%p-tau q) (debt_gap h e)
  omega

/-- A priority edge exists for EVERY late prime, including first hits
rejected by the anchor. The zero anchor is never charged as positive. -/
theorem priority_parent_exists {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hpn : p < n) (hl : p < tau p) :
    ∃ q, PriorityDebt n tau p q := by
  obtain ⟨q,hq,hqp,hqt,hqk⟩ := (late_iff_prepaid_cofactor h hp hpn).mp hl
  by_cases hc : Nat.Coprime n (n%p)
  · exact ⟨q,⟨hp,hq,hpn,hqp,hqt,hqk⟩,fun _ => hc⟩
  · have hr0 : 0 < n%p := by omega
    have hp0 : 0 < p := by have := hp.1; omega
    have hrp := Nat.mod_lt n hp0
    have hgpos := Nat.gcd_pos_of_pos_left (n%p) (by omega : 0 < n)
    change Nat.gcd n (n%p) ≠ 1 at hc
    obtain ⟨s,hs,hsd⟩ := prime_factor (by omega : 1 < Nat.gcd n (n%p))
    have hsn := Nat.dvd_trans hsd (Nat.gcd_dvd_left n (n%p))
    have hsr := Nat.dvd_trans hsd (Nat.gcd_dvd_right n (n%p))
    have hsp : s < p := by have := Nat.le_of_dvd hr0 hsr; omega
    have hs0 := (anchor_owner (ledger_to_schedule h) (by omega : 0 < n) hs).mpr hsn
    have hscop := distinct_coprime hs hp (by omega)
    have hdiv := Nat.dvd_sub hsn hsr
    have he : n-n%p = p*(n/p) := by have := Nat.mod_add_div n p; omega
    rw [he] at hdiv
    have hsk := hscop.dvd_of_dvd_mul_left hdiv
    exact ⟨s,⟨hp,hs,hpn,hsp,by omega,hsk⟩,fun hpos => False.elim (by omega)⟩

private theorem odd_of_anchor_coprime {n d : Nat} (he : 2 ∣ n)
    (_hd : d < n) (hc : Nat.Coprime n d) : d % 2 = 1 := by
  by_cases ho : d % 2 = 1
  · exact ho
  · have htwo : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have hg := Nat.dvd_gcd he htwo
    rw [hc] at hg
    have := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega

/-- Positive owner timestamps are anchor-coprime. -/
private theorem positive_owner_coprime {n q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hq : Prime q) (hqt : tau q < n) (hqpos : 0 < tau q) :
    Nat.Coprime n (tau q) := by
  have hs := ledger_to_schedule h
  have hf := ((hs.owns q hq (tau q) hqt).mp rfl).1
  have hg := schedule_to_greedy hs
  have hzero := greedy_zero hg (by omega)
  have hc := ((hg (tau q)).mp hf).2 0 hqpos hzero
  rw [Nat.sub_zero] at hc
  apply (coprime_iff_no_common_prime (by omega : 0 < n)).mpr
  intro s hs' hsn hst
  exact Nat.not_coprime_of_dvd_of_dvd hs'.1 (Nat.dvd_sub hsn hst) hsn hc

/-- For even n, priority excludes all anchor-ineligible internal edges.
The two odd offsets give an extra factor two in the gap: hence
late-to-late contraction is strictly by THREE, not just two. -/
theorem even_priority_contract {n p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (e : PriorityDebt n tau p q)
    (he : 2 ∣ n) (hl : q < tau q) : 3*q < p := by
  have hp0 : 0 < p := by have := e.1.childPrime.1; omega
  have hq0 : 0 < q := by have := e.1.parentPrime.1; omega
  have hrp := Nat.mod_lt n hp0
  have hqn := e.1.childBound
  have hqt := e.1.paid
  have htc := positive_owner_coprime h e.1.parentPrime (by omega) (by omega)
  have hrc := e.2 (by omega)
  have hro := odd_of_anchor_coprime he (by omega) hrc
  have hto := odd_of_anchor_coprime he (by omega) htc
  have htwo : 2 ∣ n%p-tau q := Nat.dvd_of_mod_eq_zero (by omega)
  have hqne : q ≠ 2 := by
    intro hq2
    have hqdiv : q ∣ n := hq2 ▸ he
    have hz := (anchor_owner (ledger_to_schedule h) (by omega : 0 < n) e.1.parentPrime).mpr hqdiv
    omega
  have hprime2 : Prime 2 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpos : d ≠ 0 := by
      intro hz
      subst d
      simp at hd
    omega
  have hcop := distinct_coprime e.1.parentPrime hprime2 hqne
  have hprod := hcop.mul_dvd_of_dvd_of_dvd (debt_gap h e.1) htwo
  have hle := Nat.le_of_dvd (by omega : 0 < n%p-tau q) hprod
  omega

/-- A chain with k internal late-to-late edges; terminal r is still
late, and its last edge to an early root is accounted separately. -/
inductive LateChain (n : Nat) (tau : Nat → Nat) : Nat → Nat → Nat → Prop
  | singleton (p : Nat) : Prime p → p < n → p < tau p → LateChain n tau p p 0
  | extend {p q r k : Nat} : PriorityDebt n tau p q →
      LateChain n tau q r k → LateChain n tau p r (k+1)

theorem chain_starts_late {n p r k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hc : LateChain n tau p r k) : p < tau p := by
  cases hc with
  | singleton _ _ _ hl => exact hl
  | extend e _ =>
    exact (late_iff_prepaid_cofactor h e.1.childPrime e.1.childBound).mpr
      ⟨_,e.1.parentPrime,e.1.smaller,e.1.paid,e.1.quotient⟩

/-- Every late prime has a finite priority chain terminating at an
early prime. No well-foundedness or termination hypothesis is assumed. -/
theorem late_chain_exists {n p : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hp : Prime p) (hpn : p < n) (hl : p < tau p) :
    ∃ r s k, LateChain n tau p r k ∧ PriorityDebt n tau r s ∧ tau s ≤ s := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    obtain ⟨q,e⟩ := priority_parent_exists h hp hpn hl
    by_cases hq : q < tau q
    · obtain ⟨r,s,k,hc,er,hs⟩ := ih q e.1.smaller e.1.parentPrime
          (by have := e.1.smaller; omega) hq
      exact ⟨r,s,k+1,LateChain.extend e hc,er,hs⟩
    · exact ⟨p,q,0,LateChain.singleton p hp hpn hl,e,by omega⟩

theorem late_chain_dyadic_capacity {n p r k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hc : LateChain n tau p r k) : 2^k*r ≤ p := by
  induction hc with
  | singleton _ _ _ _ => simp
  | @extend p q r k e hchain ih =>
    have ht := late_parent_contract h e.1 (chain_starts_late h hchain)
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    have hm := Nat.mul_le_mul_left 2 ih
    omega

theorem late_chain_triadic_capacity {n p r k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (he : 2 ∣ n) (hc : LateChain n tau p r k) :
    3^k*r ≤ p := by
  induction hc with
  | singleton _ _ _ _ => simp
  | @extend p q r k e hchain ih =>
    have ht := even_priority_contract h e he (chain_starts_late h hchain)
    rw [Nat.pow_succ, Nat.mul_comm (3^k) 3, Nat.mul_assoc]
    have hm := Nat.mul_le_mul_left 3 ih
    omega


/-- A nonterminal late node in a priority chain has an eligible first
hit: its next parent is late, so it cannot be the zero anchor. -/
theorem chain_head_eligible {n p r k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hc : LateChain n tau p r k) (hk : 0 < k) :
    Nat.Coprime n (n%p) := by
  cases hc with
  | singleton _ _ _ _ => omega
  | extend e htail =>
    have hl := chain_starts_late h htail
    exact e.2 (by omega)

/-- If the late parent has an eligible first residue of its own,
its acquisition must be delayed by at least TWO periods when n
is even. Together with the child's two-period gap this gives a
strict factor FOUR, plus the parent's first residue. -/
theorem even_priority_contract_four {n p q : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (e : PriorityDebt n tau p q)
    (he : 2 ∣ n) (hl : q < tau q)
    (hqfirst : Nat.Coprime n (n%q)) :
    4*q + n%q < p := by
  have hp0 : 0 < p := by have := e.1.childPrime.1; omega
  have hq0 : 0 < q := by have := e.1.parentPrime.1; omega
  have hrp := Nat.mod_lt n hp0
  have hrq := Nat.mod_lt n hq0
  have hpn := e.1.childBound
  have hqt := e.1.paid
  have htn : tau q < n := by omega
  have htc := positive_owner_coprime h e.1.parentPrime htn (by omega)
  have hrc := e.2 (by omega)
  have hro := odd_of_anchor_coprime he (by omega) hrc
  have hto := odd_of_anchor_coprime he htn htc
  have hqo := odd_of_anchor_coprime he (by omega) hqfirst
  have htwo : 2 ∣ n%p-tau q := Nat.dvd_of_mod_eq_zero (by omega)
  have htwo' : 2 ∣ tau q-n%q := Nat.dvd_of_mod_eq_zero (by omega)
  have hqne : q ≠ 2 := by
    intro hq2
    have hqdiv : q ∣ n := hq2 ▸ he
    have hz := (anchor_owner (ledger_to_schedule h) (by omega : 0 < n) e.1.parentPrime).mpr hqdiv
    omega
  have hprime2 : Prime 2 := by
    refine ⟨by decide, ?_⟩
    intro d hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hpos : d ≠ 0 := by
      intro hz
      subst d
      simp at hd
    omega
  have hcop := distinct_coprime e.1.parentPrime hprime2 hqne
  have hg1 := hcop.mul_dvd_of_dvd_of_dvd (debt_gap h e.1) htwo
  have hqm := h.incidence q e.1.parentPrime htn
  have hqr : q ∣ n-n%q := by
    have hh := Nat.mod_add_div n q
    exact ⟨n/q,by omega⟩
  have hgap := Nat.dvd_sub hqr hqm
  rw [show n-n%q-(n-tau q)=tau q-n%q by omega] at hgap
  have hg2 := hcop.mul_dvd_of_dvd_of_dvd hgap htwo'
  have hle1 := Nat.le_of_dvd (by omega : 0 < n%p-tau q) hg1
  have hle2 := Nat.le_of_dvd (by omega : 0 < tau q-n%q) hg2
  omega

/-- All internal edges except possibly the last contract by FOUR
for even endpoints; the last contracts by THREE. This formulation
includes k=0 without truncated exponents. -/
theorem late_chain_quartic_capacity {n p r k : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (he : 2 ∣ n) (hc : LateChain n tau p r k) :
    4^k * (3*r) ≤ 4*p := by
  induction hc with
  | singleton p _ _ _ => simp; omega
  | @extend p q r k e hchain ih =>
    by_cases hz : k = 0
    · subst k
      cases hchain with
      | singleton q _ _ hl =>
        have ht := even_priority_contract h e he hl
        simp
        omega
    · have hq := chain_head_eligible h hchain (by omega : 0 < k)
      have ht := even_priority_contract_four h e he (chain_starts_late h hchain) hq
      rw [Nat.pow_succ, Nat.mul_comm (4^k) 4, Nat.mul_assoc]
      have hm := Nat.mul_le_mul_left 4 ih
      omega

#print axioms chain_head_eligible
#print axioms even_priority_contract_four
#print axioms late_chain_quartic_capacity

#print axioms debt_gap
#print axioms late_parent_contract
#print axioms priority_parent_exists
#print axioms even_priority_contract
#print axioms chain_starts_late
#print axioms late_chain_exists
#print axioms late_chain_dyadic_capacity
#print axioms late_chain_triadic_capacity

end Erdos460.Acquisition
