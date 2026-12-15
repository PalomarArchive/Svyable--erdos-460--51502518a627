import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

set_option autoImplicit false
namespace ActualPrimeOwner460

/-- For n=2p+1 and a=p+1, the sole earlier offset that fails the
coprimality test is 1, even when the anchor 0 is allowed. -/
theorem rejected_iff_owner_one {p b : ℕ} (hp : p.Prime) (hb : b < p + 1) :
    ¬ Nat.Coprime (2*p+1-(p+1)) (2*p+1-b) ↔ b = 1 := by
  have hp2 := hp.two_le
  have ha : 2*p+1-(p+1) = p := by omega
  rw [ha, hp.coprime_iff_not_dvd, not_not]
  constructor
  · rintro ⟨k,hk⟩
    have lo : p + 1 ≤ p*k := by omega
    have hi : p*k ≤ 2*p+1 := by omega
    have hklo : 2 ≤ k := by
      by_contra! h
      have e := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
      omega
    have hkhi : k ≤ 2 := by
      by_contra! h
      have e := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
      omega
    have ke : k = 2 := by omega
    rw [ke] at hk
    omega
  · rintro rfl
    exact ⟨2,by omega⟩

theorem all_large_prime_owners (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ 0 < p+1 ∧ p+1 < 2*p+1 ∧
      (∀ b < p+1, ¬ Nat.Coprime (2*p+1-(p+1)) (2*p+1-b) ↔ b=1) := by
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (B+1)
  have htwo := hp.two_le
  exact ⟨p,hp,by omega,by omega,by omega,fun b hb => rejected_iff_owner_one hp hb⟩

end ActualPrimeOwner460
#print axioms ActualPrimeOwner460.rejected_iff_owner_one
#print axioms ActualPrimeOwner460.all_large_prime_owners

namespace ActualPrimeOwner460
open Finset

/-- Exact upstream finite scan, including the prescribed first offset. -/
def greedyPrefix (includeZero : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => if includeZero then {0} else ∅
  | t + 1 =>
      let s := greedyPrefix includeZero n t
      if t + 1 = 1 ∨ ∀ b ∈ s, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) s else s

def selected (includeZero : Bool) (n : ℕ) : Finset ℕ :=
  (greedyPrefix includeZero n (n - 1)).filter (fun a => 0 < a ∧ a < n)

theorem mem_le (anchor : Bool) (n t a : ℕ) :
    a ∈ greedyPrefix anchor n t → a ≤ t := by
  induction t with
  | zero =>
    cases anchor <;> simp [greedyPrefix]
  | succ t ih =>
    rw [greedyPrefix]
    split
    · rw [mem_insert]
      rintro (eq | old)
      · omega
      · exact (ih old).trans (Nat.le_succ t)
    · exact fun old => (ih old).trans (Nat.le_succ t)

theorem one_mem (anchor : Bool) (n t : ℕ) (ht : 0 < t) :
    1 ∈ greedyPrefix anchor n t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [greedyPrefix]
    split
    · rw [mem_insert]
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (ih h)
    · rename_i he
      exact ih (by
        by_contra! q
        exact he (.inl (by omega)))

theorem never_after (anchor : Bool) (n a t : ℕ) (ha : a ≤ t)
    (h0 : a ∉ greedyPrefix anchor n a) : a ∉ greedyPrefix anchor n t := by
  induction t with
  | zero => simpa [show a = 0 by omega] using h0
  | succ t ih =>
    rcases eq_or_lt_of_le ha with h | h
    · simpa [h] using h0
    · have old : a ∉ greedyPrefix anchor n t := ih (by omega)
      rw [greedyPrefix]
      split
      · rw [mem_insert]
        exact fun h => h.elim (by omega) old
      · exact old

theorem actual_rejection (anchor : Bool) {p : ℕ} (hp : p.Prime) :
    1 ∈ selected anchor (2*p+1) ∧ p+1 ∉ selected anchor (2*p+1) ∧
    (∀ b ∈ greedyPrefix anchor (2*p+1) p,
      ¬ Nat.Coprime (2*p+1-(p+1)) (2*p+1-b) ↔ b = 1) := by
  have hp2 := hp.two_le
  have predecessor := one_mem anchor (2*p+1) p (by omega)
  have fail : p+1 ∉ greedyPrefix anchor (2*p+1) (p+1) := by
    rw [greedyPrefix]
    split
    · rename_i h
      exact fun _ => h.elim (by omega) fun all =>
        (rejected_iff_owner_one hp (by omega : 1 < p+1)).mpr rfl (all 1 predecessor)
    · exact fun e => by have := mem_le anchor (2*p+1) p (p+1) e; omega
  refine ⟨mem_filter.mpr ⟨one_mem anchor _ _ (by omega), by omega, by omega⟩,
    fun h => never_after anchor (2*p+1) (p+1) (2*p+1-1) (by omega) fail
      (mem_filter.mp h).1, fun b hb => rejected_iff_owner_one hp (by have := mem_le anchor _ _ _ hb; omega)⟩

end ActualPrimeOwner460
#print axioms ActualPrimeOwner460.actual_rejection



namespace ActualPrimeOwner460
open Finset
open scoped BigOperators

/-- Prime values scheduled after offset one and already incompatible with it. -/
def firstBlockedPrimes (n : ℕ) : Finset ℕ :=
  (n-1).primeFactors.filter fun p => p < n-1

theorem prime_rejected_at_real_scan (anchor : Bool) {n p : ℕ}
    (hp : p.Prime) (hsmall : p < n-1) (hdiv : p ∣ n-1) :
    n-p ∉ selected anchor n := by
  have hp2 := hp.two_le
  have above : 1 < n-p := by omega
  have co : ¬ Nat.Coprime (n-(n-p)) (n-1) := by
    rw [show n-(n-p) = p by omega, hp.coprime_iff_not_dvd, not_not]
    exact hdiv
  have notin : n-p ∉ greedyPrefix anchor n (n-p) := by
    obtain ⟨t, ht⟩ : ∃ t, n-p = t+1 := ⟨n-p-1, by omega⟩
    have inside := one_mem anchor n t (by omega)
    have hco : ¬ Nat.Coprime (n-(t+1)) (n-1) := by simpa only [← ht] using co
    rw [ht,greedyPrefix]
    split
    · rename_i accepted
      exact fun _ => accepted.elim (by omega) (fun all => hco (all 1 inside))
    · exact fun bad => by have := mem_le anchor n t (t+1) bad; omega
  intro bad
  exact never_after anchor n (n-p) (n-1) (by omega) notin (mem_filter.mp bad).1

theorem mem_firstBlockedPrimes_iff (anchor : Bool) {n p : ℕ} :
    p ∈ firstBlockedPrimes n ↔
    p.Prime ∧ 1 < n-p ∧ n-p < n ∧ ¬Nat.Coprime (n-(n-p)) (n-1) ∧
      n-p ∉ selected anchor n := by
  constructor
  · intro h
    obtain ⟨hf,hs⟩ := mem_filter.mp h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hf
    have hp2 := hp.two_le
    refine ⟨hp, by omega, by omega, ?_, prime_rejected_at_real_scan anchor hp hs hd⟩
    rw [show n-(n-p)=p by omega, hp.coprime_iff_not_dvd, not_not]
    exact hd
  · rintro ⟨hp, hlarge, _, nc, _⟩
    have hs : p < n-1 := by omega
    rw [show n-(n-p)=p by omega, hp.coprime_iff_not_dvd, not_not] at nc
    exact mem_filter.mpr ⟨hp.mem_primeFactors nc (by omega),hs⟩

theorem composite_owner_exact {n : ℕ} (h : ¬ (n-1).Prime) :
    firstBlockedPrimes n = (n-1).primeFactors := by
  apply filter_eq_self.mpr
  intro p hp
  have le := Nat.le_of_mem_primeFactors hp
  rcases lt_or_eq_of_le le with q|q
  · exact q
  · exact (h (q ▸ Nat.prime_of_mem_primeFactors hp)).elim

theorem prime_owner_empty {n : ℕ} (h : (n-1).Prime) : firstBlockedPrimes n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hf, hs⟩ := mem_filter.mp hp
  have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hf) h).mp
      (Nat.dvd_of_mem_primeFactors hf)
  omega

theorem first_owner_product_dvd (n : ℕ) : (∏ p ∈ firstBlockedPrimes n, p) ∣ n-1 :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd (n-1))

theorem first_owner_product_sharp {n : ℕ} (hc : ¬ (n-1).Prime)
    (hs : Squarefree (n-1)) : (∏ p ∈ firstBlockedPrimes n, p) = n-1 := by
  rw [composite_owner_exact hc, Nat.prod_primeFactors_of_squarefree hs]

end ActualPrimeOwner460
#print axioms ActualPrimeOwner460.mem_firstBlockedPrimes_iff
#print axioms ActualPrimeOwner460.prime_owner_empty
#print axioms ActualPrimeOwner460.first_owner_product_dvd
#print axioms ActualPrimeOwner460.first_owner_product_sharp


namespace ActualPrimeOwner460
open Finset

theorem coprime_one_of_later_mem (anchor : Bool) (n t b : ℕ) (hb : 1 < b) :
    b ∈ greedyPrefix anchor n t → Nat.Coprime (n-b) (n-1) := by
  induction t with
  | zero =>
      intro mem
      have := mem_le anchor n 0 b mem
      omega
  | succ t ih =>
      rw [greedyPrefix]
      split
      · rename_i allowed
        rw [mem_insert]
        rintro (rfl | old)
        · exact (allowed.resolve_left (by omega)) 1 (one_mem anchor n t (by omega))
        · exact ih old
      · exact ih

theorem routed_prime_unique (anchor : Bool) {n p b : ℕ} (hp : p.Prime)
    (hsmall : p < n-1) (divone : p ∣ n-1)
    (mem : b ∈ greedyPrefix anchor n (n-p-1)) :
    ¬Nat.Coprime (n-(n-p)) (n-b) ↔ b = 1 := by
  have hp2 := hp.two_le
  rw [show n-(n-p) = p by omega, hp.coprime_iff_not_dvd, not_not]
  constructor
  · intro db
    rcases Nat.lt_trichotomy b 1 with h | h | h
    · have hb : b = 0 := by omega
      rw [hb,Nat.sub_zero] at db
      have one := Nat.dvd_sub db divone
      rw [show n-(n-1)=1 by omega] at one
      exact (hp.ne_one (Nat.dvd_one.mp one)).elim
    · exact h
    · have hg := coprime_one_of_later_mem anchor n (n-p-1) b h mem
      have one := Nat.dvd_gcd db divone
      change Nat.gcd (n-b) (n-1) = 1 at hg
      rw [hg] at one
      exact (hp.ne_one (Nat.dvd_one.mp one)).elim
  · rintro rfl
    exact divone

end ActualPrimeOwner460
#print axioms ActualPrimeOwner460.routed_prime_unique
