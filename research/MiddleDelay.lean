import Init

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.MiddleDelay

/-- Two earlier hits of a fixed delayed prime cannot be blocked by
the same coprime prime within one product-length window. The divisibility
hypotheses are on the actual marks, not the offsets. -/
theorem repeated_blocker_gap {n d e p q : Nat}
    (hde : d < e) (hen : e ≤ n)
    (hcop : Nat.Coprime p q)
    (hpd : p ∣ n-d) (hpe : p ∣ n-e)
    (hqd : q ∣ n-d) (hqe : q ∣ n-e) :
    p*q ≤ e-d := by
  have hgap : n-d-(n-e) = e-d := by omega
  have hp : p ∣ e-d := hgap ▸ Nat.dvd_sub hpd hpe
  have hq : q ∣ e-d := hgap ▸ Nat.dvd_sub hqd hqe
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hde)
    (hcop.mul_dvd_of_dvd_of_dvd hp hq)

/-- Odd offsets and odd coprime blockers double the spacing.
We take coprimality with 2 explicitly (no primality library needed). -/
theorem repeated_blocker_gap_odd {n d e p q : Nat}
    (hde : d < e) (hen : e ≤ n)
    (hcop : Nat.Coprime p q) (h2p : Nat.Coprime 2 p)
    (h2q : Nat.Coprime 2 q) (heven : 2 ∣ e-d)
    (hpd : p ∣ n-d) (hpe : p ∣ n-e)
    (hqd : q ∣ n-d) (hqe : q ∣ n-e) :
    2*(p*q) ≤ e-d := by
  have hgap : n-d-(n-e) = e-d := by omega
  have hp : p ∣ e-d := hgap ▸ Nat.dvd_sub hpd hpe
  have hq : q ∣ e-d := hgap ▸ Nat.dvd_sub hqd hqe
  have hpq := hcop.mul_dvd_of_dvd_of_dvd hp hq
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hde)
    ((h2p.mul_right h2q).mul_dvd_of_dvd_of_dvd heven hpq)

/-- Within a window of diameter < p*(Y+1) (twice this for odd offsets),
one fixed delayed prime requires distinct blockers for distinct hits.
The assignment need not choose the smallest blocker. -/
theorem fixed_prime_assignment_injective {n p Y L H : Nat}
    (hH : H ≤ n) (hspan : H-L < 2*(p*(Y+1)))
    (h2p : Nat.Coprime 2 p)
    (blocker : Nat → Nat) (eligible : Nat → Prop)
    (hrange : ∀ d, eligible d → L ≤ d ∧ d ≤ H ∧ d % 2 = 1)
    (hpd : ∀ d, eligible d → p ∣ n-d)
    (hblock : ∀ d, eligible d →
      Y < blocker d ∧ Nat.Coprime p (blocker d) ∧
      Nat.Coprime 2 (blocker d) ∧ blocker d ∣ n-d) :
    ∀ d e, eligible d → eligible e → blocker d = blocker e → d = e := by
  have step : ∀ d e, eligible d → eligible e →
      blocker d = blocker e → d < e → False := by
    intro d e hd he heq hde
    obtain ⟨hdl, hdh, hdo⟩ := hrange d hd
    obtain ⟨hel, heh, heo⟩ := hrange e he
    obtain ⟨hqY, hcop, h2q, hqd⟩ := hblock d hd
    have hqe : blocker d ∣ n-e := heq ▸ (hblock e he).2.2.2
    have heven : 2 ∣ e-d := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    have hgap := repeated_blocker_gap_odd hde (by omega : e ≤ n)
      hcop h2p h2q heven (hpd d hd) (hpd e he) hqd hqe
    have hmul : p*(Y+1) ≤ p*blocker d :=
      Nat.mul_le_mul_left p (by omega)
    omega
  intro d e hd he heq
  by_cases hne : d = e
  · exact hne
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact False.elim (step d e hd he heq hlt)
    · exact False.elim (step e d he hd heq.symm hgt)

/-- The earlier blocker is not the delayed prime: two distinct selected
marks cannot both be divisible by a nonunit. This is the only owner
uniqueness input; it does not say distinct primes have distinct owners. -/
theorem distinct_blocker_of_coprime_marks {p q u v : Nat}
    (hp : 1 < p) (hcop : Nat.Coprime u v)
    (hpu : p ∣ u) (hqv : q ∣ v) : p ≠ q := by
  intro h
  have hg := Nat.dvd_gcd hpu (h ▸ hqv)
  rw [hcop] at hg
  have hle := Nat.le_of_dvd (by decide) hg
  omega

/-- Pure arithmetic of the observed cross-prime reuse. Greedy membership
and unique blocker status are checked independently by the replay. -/
theorem cross_prime_reuse_arithmetic :
    41 ∣ 510510-19 ∧ 41 ∣ 510510-101 ∧
    59 ∣ 510510-101 ∧ 59 ∣ 510510-337 ∧
    211 ∣ 510510-101 ∧ 211 ∣ 510510-523 ∧
    337-101 < 2*(59*18) ∧ 523-101 < 2*(211*18) := by decide

/-- Independent executable prefix scanner: offset zero is the anchor.
Each positive offset is tested against every earlier accepted mark.
The strict-cutoff condition is part of the executable definition. -/
def scan (n D : Nat) : List Nat :=
  (List.range D).foldl (fun acc k =>
    let d := k+1
    if d < n && acc.all (fun a => Nat.gcd (n-a) (n-d) == 1)
      then d :: acc else acc) [0]

def blockers (n d : Nat) : List (Nat × Nat) :=
  ((scan n (d-1)).filter (fun a => Nat.gcd (n-a) (n-d) > 1)).map
    (fun a => (a, Nat.gcd (n-a) (n-d)))

/-- A stronger counterexample: different delayed primes, different
rejected offsets, SAME forced blocker prime at the SAME actual owner.
No assignment of a single blocking prime can avoid this reuse. -/
theorem distinct_hit_reuse_arithmetic :
    59 ∣ 9699690-31 ∧ 59 ∣ 9699690-149 ∧ 59 ∣ 9699690-1093 ∧
    79 ∣ 9699690-149 ∧ 79 ∣ 9699690-307 ∧
    89 ∣ 9699690-1093 ∧ 89 ∣ 9699690-1271 ∧
    307-149 < 2*(79*20) ∧ 1271-1093 < 2*(89*20) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem distinct_hit_reuse_scan :
    blockers 9699690 149 = [(31,59)] ∧
    blockers 9699690 1093 = [(31,59)] ∧
    (scan 9699690 1271).contains 307 = true ∧
    (scan 9699690 1271).contains 1271 = true := by decide

end Erdos460.MiddleDelay

#print axioms Erdos460.MiddleDelay.repeated_blocker_gap
#print axioms Erdos460.MiddleDelay.repeated_blocker_gap_odd
#print axioms Erdos460.MiddleDelay.fixed_prime_assignment_injective
#print axioms Erdos460.MiddleDelay.distinct_blocker_of_coprime_marks
#print axioms Erdos460.MiddleDelay.cross_prime_reuse_arithmetic

#print axioms Erdos460.MiddleDelay.distinct_hit_reuse_arithmetic
#print axioms Erdos460.MiddleDelay.distinct_hit_reuse_scan
