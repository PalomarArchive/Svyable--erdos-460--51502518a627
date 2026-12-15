import Finite

/-! Strict primorial middle. Only finite reductions are proved here. -/
open scoped BigOperators
namespace Erdos460.Middle

def prim (Y : ℕ) : ℕ := ∏ p ∈ (Finset.range (Y+1)).filter Nat.Prime, p

def band (Y n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter fun m => Y < n-m ∧ (n-m)^2 < n

/-- Arbitrarily large natural cutoffs. Greedy uniqueness is in Finite. -/
def BoundedSubsequence : Prop :=
  ∃ C : ℝ, ∀ K : ℕ, ∃ Y ≥ K, ∃ A : Finset ℕ,
    Greedy true (prim Y) A ∧ weight (prim Y) (band Y (prim Y) A) ≤ C

/-- Every rejected translate in the strict middle has a prime witness
at zero, one, or an earlier selected middle offset. -/
theorem rejected {Y n m : ℕ} {A : Finset ℕ}
    (h : Greedy true n A) (hsmall : ∀ p : ℕ, p.Prime → p ≤ Y → p ∣ n)
    (hm : m ∈ Finset.Ico 1 n) (hs : (n-m)^2 < n) (hne : m ∉ A) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ n-m ∧
      (p ∣ n ∨ p ∣ n-1 ∨ ∃ b ∈ band Y n A, m < b ∧ p ∣ b) := by
  obtain ⟨hm1,hmn⟩ := Finset.mem_Ico.mp hm
  by_cases hc : Nat.Coprime m n
  · have hex : ∃ b ∈ A, m < b ∧ ¬ Nat.Coprime m b := by
      by_contra! hno
      exact hne (h.2.2 m hm (fun _ => hc) hno)
    obtain ⟨b,hb,hmb,hnc⟩ := hex
    obtain ⟨p,hp,hpm,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hbn := (Finset.mem_Ico.mp (h.1.1 hb)).2
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmb) (Nat.dvd_sub hpb hpm)
    refine ⟨p,hp,hpm,by omega,Or.inr ?_⟩
    by_cases he : n-b = 1
    · left
      rwa [show n-1 = b by omega]
    right
    have hy : Y < n-b := by
      by_contra! hy
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd he
      have hqn := hsmall q hq ((Nat.le_of_dvd (by omega : 0 < n-b) hqd).trans hy)
      have hqb : q ∣ b := by
        have hh := Nat.dvd_sub hqn hqd
        rwa [show n-(n-b) = b by omega] at hh
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqb,hqn⟩) (h.2.1 b hb rfl)
    have hsq : (n-b)^2 ≤ (n-m)^2 := Nat.pow_le_pow_left (by omega) 2
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,hy,hsq.trans_lt hs⟩,hmb,hpb⟩
  obtain ⟨p,hp,hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact ⟨p,hp,hpm,Nat.le_of_dvd (Nat.sub_pos_of_lt hmn)
    (Nat.dvd_sub hpn hpm),Or.inl hpn⟩

/-- Owner disjointness makes the prime sum count distinct primes. -/
theorem owner_unique {n b c p : ℕ} {A : Finset ℕ}
    (h : Greedy true n A) (hb : b ∈ A) (hc : c ∈ A)
    (hp : p.Prime) (hpb : p ∣ b) (hpc : p ∣ c) : b = c := by
  by_contra hne
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpb,hpc⟩) (h.1.2 hb hc hne)

/-- Exact transfer with the excess above a prescribed load T.
Take H b to be the reciprocal sum of distinct assigned primes at b. -/
theorem transfer (Y n : ℕ) (A : Finset ℕ) (T : ℝ) (H : ℕ → ℝ) :
    (∑ b ∈ band Y n A, H b) ≤ T * weight n (band Y n A) +
      ∑ b ∈ band Y n A, max (H b - T * (1 / ((n-b : ℕ) : ℝ))) 0 := by
  unfold weight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  exact sub_le_iff_le_add'.mp (le_max_left _ _)

/-- Restrict R at each owner to at most K primes for which the
    acquisition delay (offset / prime) is at most K. This part alone
    can carry at most K² times the actual middle weight. -/
theorem light_charge {Y n K : ℕ} {A : Finset ℕ} (h : Greedy true n A)
    (R : ℕ → Finset ℕ)
    (hc : ∀ m ∈ band Y n A, (R m).card ≤ K)
    (hd : ∀ m ∈ band Y n A, ∀ p ∈ R m, n-m ≤ K*p) :
    (∑ m ∈ band Y n A, ∑ p ∈ R m, (1:ℝ) / p) ≤
      (K:ℝ)^2 * weight n (band Y n A) := by
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hmn := (Finset.mem_Ico.mp (h.1.1 (Finset.mem_filter.mp hm).1)).2
  have ha : (0:ℝ) < ((n-m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  calc
    _ ≤ ∑ _p ∈ R m, (K:ℝ) / ((n-m : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hn := hd m hm p hp
      have hpos : 0 < p := Nat.pos_of_ne_zero (by
        intro he
        rw [he, mul_zero] at hn
        omega)
      apply (div_le_div_iff₀ (by exact_mod_cast hpos : (0:ℝ) < p) ha).mpr
      rw [one_mul]
      exact_mod_cast hn
    _ = ((R m).card : ℝ) * ((K:ℝ) / ((n-m : ℕ) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K:ℝ) * ((K:ℝ) / ((n-m : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc m hm) (by positivity)
    _ = _ := by ring

end Erdos460.Middle

#print axioms Erdos460.Middle.rejected
#print axioms Erdos460.Middle.owner_unique
#print axioms Erdos460.Middle.transfer
#print axioms Erdos460.Middle.light_charge
