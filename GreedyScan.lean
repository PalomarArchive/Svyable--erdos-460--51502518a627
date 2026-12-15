module
public import Finite

@[expose] public section

namespace Erdos460

/-- Executable descending greedy scan. The counter counts positive offsets
already visited; zero translates and exhausted inputs are never inserted. -/
def scan (b : Bool) (n : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 =>
    let S := scan b n k
    let m := n-(k+1)
    if 0 < m ∧ (b = true → Nat.Coprime m n) ∧
        (∀ t ∈ S, Nat.Coprime m t) then insert m S else S

/-- Loop invariant for EVERY prefix, not just the terminal scan.
The mathematical specification determines exactly the accepted translates. -/
theorem scan_mem_iff {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (k t : ℕ) :
    t ∈ scan b n k ↔ t ∈ A ∧ n-k ≤ t := by
  induction k generalizing t with
  | zero =>
    constructor
    · intro h
      exact (Finset.notMem_empty t h).elim
    · rintro ⟨ht,hcut⟩
      have hi := Finset.mem_Ico.mp (hG.1.1 ht)
      have : n ≤ t := by omega
      exact (not_le_of_gt hi.2 this).elim
  | succ k ih =>
    let m := n-(k+1)
    have hmdef : m = n-(k+1) := rfl
    have hstep :
        (0 < m ∧ (b = true → Nat.Coprime m n) ∧
          (∀ y ∈ scan b n k, Nat.Coprime m y)) ↔ m ∈ A := by
      constructor
      · rintro ⟨hpos,hzero,hcop⟩
        apply hG.2.2 m (Finset.mem_Ico.mpr (by omega)) hzero
        intro y hy hmy
        exact hcop y ((ih y).mpr ⟨hy,by omega⟩)
      · intro hm
        have hi := Finset.mem_Ico.mp (hG.1.1 hm)
        refine ⟨by omega,hG.2.1 m hm,?_⟩
        intro y hy
        obtain ⟨hyA,hycut⟩ := (ih y).mp hy
        exact hG.1.2 hm hyA (by omega)
    change (t ∈ (if 0 < m ∧ (b = true → Nat.Coprime m n) ∧
      (∀ y ∈ scan b n k, Nat.Coprime m y)
      then insert m (scan b n k) else scan b n k)) ↔
      t ∈ A ∧ n-(k+1) ≤ t
    by_cases hm : m ∈ A
    · rw [ite_eq_left (hstep.mpr hm), Finset.mem_insert, ih t]
      constructor
      · rintro (he | ⟨ht,hcut⟩)
        · exact ⟨he.symm ▸ hm,by omega⟩
        · exact ⟨ht,by omega⟩
      · rintro ⟨ht,hcut⟩
        by_cases he : t = m
        · exact Or.inl he
        · exact Or.inr ⟨ht,by omega⟩
    · rw [ite_eq_right (fun h => hm (hstep.mp h)), ih t]
      constructor
      · rintro ⟨ht,hcut⟩
        exact ⟨ht,by omega⟩
      · rintro ⟨ht,hcut⟩
        have hne : t ≠ m := fun he => hm (he ▸ ht)
        exact ⟨ht,by omega⟩

/-- The executable scan is extensionally equal to any specified greedy set. -/
theorem scan_eq_greedy {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) : scan b n (n-1) = A := by
  ext t
  rw [scan_mem_iff hG]
  constructor
  · exact And.left
  · intro ht
    have hi := Finset.mem_Ico.mp (hG.1.1 ht)
    exact ⟨ht,by omega⟩

/-- Total correctness, including n=0 and n=1, for both conventions. -/
theorem scan_greedy (b : Bool) (n : ℕ) : Greedy b n (scan b n (n-1)) := by
  obtain ⟨A,hA⟩ := greedy_exists b n
  rw [scan_eq_greedy hA]
  exact hA

/-- Existence AND uniqueness of the proper translate consuming a
nonreserved prime. This is the exact block-allocation statement. -/
theorem nonreserved_prime_unique {b : Bool} {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime) (hpn : p < n)
    (hnot : ¬ ReservedPrime b n p) :
    ∃! m : ℕ, m ∈ A \ roughSet n ∧ p ∣ m := by
  classical
  obtain ⟨m,hm,hpm⟩ := nonreserved_prime_used_proper hG hp hpn hnot
  refine ⟨m,⟨hm,hpm⟩,?_⟩
  rintro t ⟨ht,hpt⟩
  by_contra hne
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpt,hpm⟩)
    (hG.1.2 (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp hm).1 hne)

/-- A single nonreserved prime yields a positive quantitative lower
bound. No sieve, asymptotic estimate or extra hypothesis on n is used. -/
theorem nonreserved_prime_weight_lower {b : Bool} {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime) (hpn : p < n)
    (hnot : ¬ ReservedPrime b n p) :
    1/((n-p:ℕ):ℝ) ≤ properWeight n A := by
  classical
  obtain ⟨m,hm,hpm⟩ := nonreserved_prime_used_proper hG hp hpn hnot
  have hi := Finset.mem_Ico.mp (hG.1.1 (Finset.mem_sdiff.mp hm).1)
  have hpm' := Nat.le_of_dvd (by omega : 0 < m) hpm
  unfold properWeight weight
  calc
    1/((n-p:ℕ):ℝ) ≤ 1/((n-m:ℕ):ℝ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n-m by omega)
      · exact_mod_cast (show n-m ≤ n-p by omega)
    _ ≤ _ := Finset.single_le_sum
      (f := fun t : ℕ ↦ 1 / ((n-t : ℕ) : ℝ))
      (fun t _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg (n-t))) hm

/-- The real-valued exact-zero problem is equivalent to the finite
reservation predicate, rather than a numerical approximation. -/
theorem properWeight_zero_iff_reserved {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) :
    properWeight n A = 0 ↔ ∀ p : ℕ, p.Prime → p < n → ReservedPrime b n p := by
  classical
  constructor
  · intro hz p hp hpn
    by_contra hnot
    have h := nonreserved_prime_weight_lower hG hp hpn hnot
    have hpos : 0 < (1/((n-p:ℕ):ℝ)) := by
      have hd : (0:ℝ) < ((n-p:ℕ):ℝ) := by
        exact_mod_cast (show 0 < n-p by omega)
      exact one_div_pos.mpr hd
    linarith
  · intro h
    have he := (proper_empty_iff_all_reserved hG).mpr h
    simp [properWeight,weight,he]

end Erdos460

#print axioms Erdos460.scan_mem_iff
#print axioms Erdos460.scan_eq_greedy
#print axioms Erdos460.scan_greedy
#print axioms Erdos460.nonreserved_prime_unique
#print axioms Erdos460.nonreserved_prime_weight_lower
#print axioms Erdos460.properWeight_zero_iff_reserved
