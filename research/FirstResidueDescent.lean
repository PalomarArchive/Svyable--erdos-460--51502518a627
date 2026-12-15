import AcquisitionFixedPoint

/-!
# First-residue descent for late prime acquisition, Erdős #460

Pure finite theorem for the exact strict anchored greedy ledger.
A prime acquired later than its own size must already have a smaller
prime acquired at the first positive residue of n modulo p.
No analytic claim or asymptotic divergence follows from this alone.
-/

namespace Erdos460.Acquisition

/-- A prime acquired late has a strictly smaller prime predecessor.
The descent is attached to the *first residue*, not an arbitrary
earlier hit; in particular the predecessor has already been acquired. -/
theorem first_residue_descent {n p b : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (howner : tau p = b) (hlate : p < b) (hbn : b < n) :
    ∃ q, Prime q ∧ q < p ∧
      tau q < n % p ∧ q ∣ n - (n % p) ∧
      q ≤ n % p - tau q := by
  have hp0 : 0 < p := by have := hp.1; omega
  let r := n % p
  have hrp : r < p := Nat.mod_lt n hp0
  have hrn : r < n := by omega
  have hdecomp : r + p * (n / p) = n := by
    dsimp [r]
    exact Nat.mod_add_div n p
  have hdiv : p ∣ n-r := by
    refine ⟨n/p, ?_⟩
    omega
  have hrbefore : r < tau p := by omega
  obtain ⟨q,hq,hne,hqd,hqt,hqgap⟩ :=
    delayed_gap h hrn hp hdiv hrbefore
  refine ⟨q,hq,?_,hqt,hqd,hqgap⟩
  omega

/-- If the first residue is anchor-coprime, a late acquisition
requires a strictly earlier *positive* prime owner; the zero
anchor cannot discharge the obligation. -/
theorem first_residue_positive_descent {n p b : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (howner : tau p = b) (hlate : p < b) (hbn : b < n)
    (hcop : Nat.Coprime n (n % p)) :
    ∃ q, Prime q ∧ q < p ∧
      0 < tau q ∧ tau q < n % p ∧ q ∣ n - (n % p) := by
  obtain ⟨q,hq,hqp,hqbefore,hqdiv,_⟩ :=
    first_residue_descent h hp howner hlate hbn
  refine ⟨q,hq,hqp,?_,hqbefore,hqdiv⟩
  by_cases hqzero : tau q = 0
  · have hn0 : 0 < n := by omega
    have hqn : q ∣ n :=
      (anchor_owner (ledger_to_schedule h) hn0 hq).mp hqzero
    have hqr : q ∣ n % p := by
      have hd := Nat.dvd_sub hqn hqdiv
      have he : n - (n - (n % p)) = n % p := by
        have hp0 : 0 < p := by have := hp.1; omega
        have hrp := Nat.mod_lt n hp0
        omega
      rwa [he] at hd
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 hqn hqr hcop)
  · omega


/-- The earlier prime actually divides the integer quotient floor(n/p),
not merely n-r. This is the extra arithmetic link between acquisition
history and the floor-quotient sequence of the fixed endpoint. -/
theorem first_residue_cofactor_descent {n p b : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p)
    (howner : tau p = b) (hlate : p < b) (hbn : b < n) :
    ∃ q, Prime q ∧ q < p ∧
      tau q < n % p ∧ q ∣ n / p ∧ q ≤ n % p - tau q := by
  obtain ⟨q,hq,hqp,hqbefore,hqdiv,hqgap⟩ :=
    first_residue_descent h hp howner hlate hbn
  have hcop : Nat.Coprime q p := by
    change Nat.gcd q p = 1
    rcases hq.2 (Nat.gcd q p) (Nat.gcd_dvd_left q p) with hunit | hfull
    · exact hunit
    · have hqpdiv : q ∣ p := by
        rw [← hfull]
        exact Nat.gcd_dvd_right q p
      rcases hp.2 q hqpdiv with hqone | hpeq
      · omega
      · omega
  have hdecomp := Nat.mod_add_div n p
  have he : n - n % p = p * (n / p) := by omega
  have hqmul : q ∣ p * (n / p) := by rw [← he]; exact hqdiv
  exact ⟨q,hq,hqp,hqbefore,hcop.dvd_of_dvd_mul_left hqmul,hqgap⟩

/-- The converse is also exact: the first residue is blocked iff an
already acquired smaller prime divides floor(n/p).  This is NOT an
independence or density estimate; all quantities refer to the same n. -/
theorem late_iff_prepaid_cofactor {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hpn : p < n) :
    p < tau p ↔
      ∃ q, Prime q ∧ q < p ∧ tau q < n % p ∧ q ∣ n / p := by
  constructor
  · intro hlate
    have hp0 : 0 < p := by have := hp.1; omega
    have hd := prime_deadline (ledger_to_schedule h) hp (by omega : p ≤ n)
    have hsub : n - p < n := by omega
    have hbn : tau p < n := by omega
    obtain ⟨q,hq,hqp,hqbefore,hqk,_⟩ :=
      first_residue_cofactor_descent h hp rfl hlate hbn
    exact ⟨q,hq,hqp,hqbefore,hqk⟩
  · rintro ⟨q,hq,hqp,hqbefore,hqk⟩
    have hp0 : 0 < p := by have := hp.1; omega
    have hrp : n % p < p := Nat.mod_lt n hp0
    have hrpos : 0 < n % p := by omega
    have hdeadline := prime_deadline (ledger_to_schedule h) hp (by omega : p ≤ n)
    have hpt : tau p < n := by omega
    have hinc : p ∣ n - tau p := h.incidence p hp hpt
    have hsum : (n - tau p) + tau p = n := by omega
    have hmod : tau p % p = n % p := by
      have hx := congrArg (fun z : Nat => z % p) hsum
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hinc] at hx
      simpa using hx
    have hdecomp := Nat.mod_add_div n p
    have he : n - n % p = p * (n / p) := by omega
    have hqnr : q ∣ n - n % p := by
      rw [he]
      obtain ⟨t,ht⟩ := hqk
      refine ⟨p*t, ?_⟩
      simp [ht, Nat.mul_left_comm]
    by_cases hlate : p < tau p
    · exact hlate
    · have hle : tau p ≤ p := by omega
      have hlt : tau p < p := by
        by_cases ht : tau p = p
        · rw [ht] at hmod
          simp at hmod
          omega
        · omega
      have ht : tau p = n % p := by
        rw [Nat.mod_eq_of_lt hlt] at hmod
        exact hmod
      have hsyn : tau q = tau p :=
        h.synchrony p q hp hq hpt (by simpa [ht] using hqnr)
      omega


/-- A quotient with no prime divisor below p cannot support a delayed
acquisition of p.  This is a pointwise deterministic sieve criterion. -/
theorem early_of_cofactor_rough {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hpn : p < n)
    (hrough : ∀ q, Prime q → q ∣ n / p → p ≤ q) :
    tau p ≤ p := by
  by_cases hlate : p < tau p
  · obtain ⟨q,hq,hqp,_,hqk⟩ :=
      (late_iff_prepaid_cofactor h hp hpn).mp hlate
    have hqbound := hrough q hq hqk
    omega
  · omega

/-- Equivalent history-free first-hit test, except for the required
already-acquired-prime timestamps. It uses only divisors of the quotient
of n by p (and not a scan of all previous p-hits). -/
theorem early_iff_no_prepaid_cofactor {n p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (hpn : p < n) :
    tau p ≤ p ↔
      ∀ q, Prime q → q < p → q ∣ n / p → n % p ≤ tau q := by
  constructor
  · intro hearly q hq hqp hqk
    by_cases hqbefore : tau q < n % p
    · have hlate := (late_iff_prepaid_cofactor h hp hpn).mpr
          ⟨q,hq,hqp,hqbefore,hqk⟩
      omega
    · omega
  · intro htest
    by_cases hlate : p < tau p
    · obtain ⟨q,hq,hqp,hqbefore,hqk⟩ :=
        (late_iff_prepaid_cofactor h hp hpn).mp hlate
      have hh := htest q hq hqp hqk
      omega
    · omega

#print axioms early_of_cofactor_rough
#print axioms early_iff_no_prepaid_cofactor

#print axioms first_residue_cofactor_descent
#print axioms late_iff_prepaid_cofactor

#print axioms first_residue_descent
#print axioms first_residue_positive_descent

end Erdos460.Acquisition