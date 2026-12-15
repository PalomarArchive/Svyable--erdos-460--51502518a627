import WeightedReuse
import Lean.Elab.Tactic.Omega

namespace Erdos460.DelayOwnership

/-- Sharing a prime across two distinct rejected marks spends divisibility
of their gap as well as of either mark. -/
theorem common_product_dvd_gap {n d e : Nat} (hde : d < e) (hen : e < n)
    (ps : List Nat) (hc : ps.Pairwise Nat.Coprime)
    (hd : ∀ p ∈ ps, p ∣ n-d) (he : ∀ p ∈ ps, p ∣ n-e) :
    ps.prod ∣ Nat.gcd (n-d) (e-d) := by
  apply Nat.dvd_gcd (coprime_product_dvd _ ps hc hd)
  exact conflict_dvd_gap hen hde
    (coprime_product_dvd _ ps hc he) (coprime_product_dvd _ ps hc hd)

/-- The budget for a common family uses the gap, not the endpoint height. -/
theorem common_gap_cap {n d e L : Nat} (hde : d < e) (hen : e < n)
    (ps : List Nat) (hc : ps.Pairwise Nat.Coprime)
    (hL : ∀ p ∈ ps, L ≤ p)
    (hd : ∀ p ∈ ps, p ∣ n-d) (he : ∀ p ∈ ps, p ∣ n-e) :
    L ^ ps.length ≤ e-d := by
  have hp : ∀ p ∈ ps, p ∣ e-d := fun p hp =>
    conflict_dvd_gap hen hde (he p hp) (hd p hp)
  have h : L ^ ps.length ≤ (e-d)-0 :=
    single_rejection_power_bound (by omega) ps hc hL (by simpa using hp)
  simpa using h

/-- Below the wheel threshold distinct rows have disjoint large-prime
support. Thus overlap credit cannot come from these row pairs. -/
theorem no_nearby_common_prime {n d e Y p : Nat} (hde : d < e) (hen : e < n)
    (hp : Y < p) (h : e-d ≤ Y) (hd : p ∣ n-d) (he : p ∣ n-e) : False := by
  have hl := Nat.le_of_dvd (by omega : 0 < e-d) (conflict_dvd_gap hen hde he hd)
  omega

/-- In a row band narrower than L², no pair of rows can share two
coprime large primes. This is the exact no-rectangle condition. -/
theorem no_large_rectangle {n d e L p q : Nat} (hde : d < e) (hen : e < n)
    (h : e-d < L^2) (hp : L ≤ p) (hq : L ≤ q) (hc : Nat.Coprime p q)
    (hpd : p ∣ n-d) (hpe : p ∣ n-e) (hqd : q ∣ n-d) (hqe : q ∣ n-e) : False := by
  have h' := common_gap_cap hde hen [p,q] (by
      simpa using hc)
    (by intro r hr; simp at hr; rcases hr with rfl|rfl <;> assumption)
    (by intro r hr; simp at hr; rcases hr with rfl|rfl <;> assumption)
    (by intro r hr; simp at hr; rcases hr with rfl|rfl <;> assumption)
  change L ^ 2 ≤ e-d at h'
  omega

/-- Count raw prime incidence by rows or by primes, including order-independent
integer-scaled weights. Lists should contain each sampled row and prime once. -/
def rowLoad (hit : Nat → Nat → Bool) (w : Nat → Nat) (d : Nat) (ps : List Nat) : Nat :=
  (ps.map fun p => if hit d p then w p else 0).sum

theorem transpose_load (hit : Nat → Nat → Bool) (w : Nat → Nat) (ds ps : List Nat) :
    (ds.map fun d => rowLoad hit w d ps).sum =
      (ps.map fun p => (ds.countP (fun d => hit d p))*w p).sum := by
  induction ds with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa using ih
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases h : hit d p <;>
        simp [rowLoad, h, List.countP_cons, Nat.add_mul] at ih ⊢ <;> omega

/-- For primes with at least K witness rows, raw row load can be divided
by K. No contribution from the low-degree class may be divided this way. -/
theorem degree_discount (hit : Nat → Nat → Bool) (w : Nat → Nat)
    (ds ps : List Nat) (K : Nat)
    (h : ∀ p ∈ ps, K ≤ ds.countP (fun d => hit d p)) :
    K*(ps.map w).sum ≤ (ds.map fun d => rowLoad hit w d ps).sum := by
  rw [transpose_load]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hf := Nat.mul_le_mul_right (w p) (h p (by simp))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

end Erdos460.DelayOwnership

#print axioms Erdos460.DelayOwnership.common_product_dvd_gap
#print axioms Erdos460.DelayOwnership.common_gap_cap
#print axioms Erdos460.DelayOwnership.no_nearby_common_prime
#print axioms Erdos460.DelayOwnership.no_large_rectangle
#print axioms Erdos460.DelayOwnership.transpose_load
#print axioms Erdos460.DelayOwnership.degree_discount
