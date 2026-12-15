module
public import Finite

@[expose] public section

open scoped BigOperators
namespace Erdos460.PrimeCapacity

/-- A translate whose only possible prime divisor is p, with p actually
dividing it. The argument does not require an explicit exponent. -/
def PureWitness (n p t : ℕ) : Prop :=
  t ∈ Finset.Ico 1 n ∧ p ∣ t ∧
    ∀ q : ℕ, q.Prime → q ∣ t → q = p

/-- Any pure prime witness must have been selected or blocked by an
earlier translate carrying that same prime. This strengthens prime_used
by certifying the acquisition deadline. -/
theorem owner_before_witness {b : Bool} {n p t : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (ht : PureWitness n p t)
    (hinit : b = true → ¬ p ∣ n) :
    ∃ m ∈ A, p ∣ m ∧ t ≤ m := by
  classical
  by_cases hmem : t ∈ A
  · exact ⟨t,hmem,ht.2.1,le_rfl⟩
  · by_contra hnone
    apply hmem
    apply hG.2.2 t ht.1
    · intro hb
      by_contra hc
      obtain ⟨q,hq,hqt,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have he := ht.2.2 q hq hqt
      exact hinit hb (by simpa only [he] using hqn)
    · intro m hm htm
      by_contra hc
      obtain ⟨q,hq,hqt,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have he := ht.2.2 q hq hqt
      exact hnone ⟨m,hm,by simpa only [he] using hqm,htm.le⟩

/-- Two distinct primes whose product reaches n cannot consume
the same positive translate strictly below n. -/
theorem separated_primes_distinct_owners {n p q m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : m ∈ Finset.Ico 1 n) (hsep : n ≤ p*q)
    (hpm : p ∣ m) (hqm : q ∣ m) : False := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hd : p*q ∣ m := hc.mul_dvd_of_dvd_of_dvd hpm hqm
  have hi := Finset.mem_Ico.mp hm
  have hle := Nat.le_of_dvd (show 0 < m by omega) hd
  omega

/-- A certificate of no shared owner is sufficient; the numeric separation
criterion is only one way to establish it. -/
theorem witness_budget_of_no_shared_owner {n : ℕ} (Q B : Finset ℕ) (t : ℕ → ℕ)
    (hB : B ⊆ Finset.Ico 1 n)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ m ∈ B,
      p ∣ m → q ∣ m → t p ≤ m → t q ≤ m → False)
    (hown : ∀ p ∈ Q, ∃ m ∈ B, p ∣ m ∧ t p ≤ m) :
    (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ weight n B := by
  classical
  have htotal : ∀ p : ℕ, ∃ m : ℕ, p ∈ Q →
      m ∈ B ∧ p ∣ m ∧ t p ≤ m := by
    intro p
    by_cases h : p ∈ Q
    · obtain ⟨m,hm,hd,ht⟩ := hown p h
      exact ⟨m,fun _ => ⟨hm,hd,ht⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose owner howner using htotal
  have hinj : Set.InjOn owner (↑Q : Set ℕ) := by
    intro p hpQ q hqQ he
    by_contra hne
    have h1 := howner p hpQ
    have h2 := howner q hqQ
    rw [← he] at h2
    exact hsep p hpQ q hqQ hne _ h1.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2
  have hsub : Q.image owner ⊆ B := by
    intro m hm
    obtain ⟨p,hpQ,rfl⟩ := Finset.mem_image.mp hm
    exact (howner p hpQ).1
  calc
    _ ≤ ∑ p ∈ Q, 1/((n-owner p:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hpQ
      have h := howner p hpQ
      have hi := Finset.mem_Ico.mp (hB h.1)
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n-owner p by omega)
      · exact_mod_cast (show n-owner p ≤ n-t p by omega)
    _ = ∑ m ∈ Q.image owner, 1/((n-m:ℕ):ℝ) := by
      rw [Finset.sum_image hinj]
    _ ≤ weight n B := by
      unfold weight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- The original product-separation bound is recovered as a special case. -/
theorem witness_budget {n : ℕ} (Q B : Finset ℕ) (t : ℕ → ℕ)
    (hB : B ⊆ Finset.Ico 1 n)
    (hp : ∀ p ∈ Q, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → n ≤ p*q)
    (hown : ∀ p ∈ Q, ∃ m ∈ B, p ∣ m ∧ t p ≤ m) :
    (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ weight n B := by
  apply witness_budget_of_no_shared_owner Q B t hB _ hown
  intro p hpQ q hqQ hne m hm hpm hqm _ _
  exact separated_primes_distinct_owners (hp p hpQ) (hp q hqQ) hne
    (hB hm) (hsep p hpQ q hqQ hne) hpm hqm

/-- A common owner of distinct primes cannot exceed the last multiple
of their product strictly below the endpoint. -/
theorem shared_owner_ceiling {n p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hm : m < n) (hpm : p ∣ m) (hqm : q ∣ m) :
    m ≤ ((n-1)/(p*q))*(p*q) := by
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hd : p*q ∣ m := hc.mul_dvd_of_dvd_of_dvd hpm hqm
  have hle : m ≤ n-1 := by omega
  calc
    m = (m/(p*q))*(p*q) := (Nat.div_mul_cancel hd).symm
    _ ≤ ((n-1)/(p*q))*(p*q) :=
      Nat.mul_le_mul_right _ (Nat.div_le_div_right hle)

/-- Deadline separation strictly extends product separation: even when
p*q<n, no common multiple may be late enough in translated order. -/
theorem deadline_witness_budget {n : ℕ} (Q B : Finset ℕ) (t : ℕ → ℕ)
    (hB : B ⊆ Finset.Ico 1 n)
    (hp : ∀ p ∈ Q, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      n ≤ p*q ∨ ((n-1)/(p*q))*(p*q) < max (t p) (t q))
    (hown : ∀ p ∈ Q, ∃ m ∈ B, p ∣ m ∧ t p ≤ m) :
    (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ weight n B := by
  apply witness_budget_of_no_shared_owner Q B t hB _ hown
  intro p hpQ q hqQ hne m hm hpm hqm htp htq
  rcases hsep p hpQ q hqQ hne with hs | hs
  · exact separated_primes_distinct_owners (hp p hpQ) (hp q hqQ) hne
      (hB hm) hs hpm hqm
  · have hlt := (Finset.mem_Ico.mp (hB hm)).2
    have hc := shared_owner_ceiling (hp p hpQ) (hp q hqQ) hne hlt hpm hqm
    exact (not_lt_of_ge ((max_le htp htq).trans hc)) hs

/-- Full greedy weight dominates the reciprocal deadlines of any
separated family of pure prime witnesses not reserved by offset zero. -/
theorem full_witness_budget {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (Q : Finset ℕ) (t : ℕ → ℕ)
    (hp : ∀ p ∈ Q, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → n ≤ p*q)
    (ht : ∀ p ∈ Q, PureWitness n p (t p))
    (hinit : ∀ p ∈ Q, b = true → ¬ p ∣ n) :
    (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ weight n A := by
  apply witness_budget Q A t hG.1.1 hp hsep
  intro p hpQ
  exact owner_before_witness hG (ht p hpQ) (hinit p hpQ)

/-- The deadline-separated bound applied to actual pure witnesses. -/
theorem full_deadline_witness_budget {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (Q : Finset ℕ) (t : ℕ → ℕ)
    (hp : ∀ p ∈ Q, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q →
      n ≤ p*q ∨ ((n-1)/(p*q))*(p*q) < max (t p) (t q))
    (ht : ∀ p ∈ Q, PureWitness n p (t p))
    (hinit : ∀ p ∈ Q, b = true → ¬ p ∣ n) :
    (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ weight n A := by
  apply deadline_witness_budget Q A t hG.1.1 hp hsep
  intro p hpQ
  exact owner_before_witness hG (ht p hpQ) (hinit p hpQ)

/-- If a witness prime is not reserved by ANY rough translate or
offset zero, its acquisition deadline is paid by the proper component.
This gives an additive lower bound alongside the forced rough weight. -/
theorem proper_witness_budget {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (Q : Finset ℕ) (t : ℕ → ℕ)
    (hp : ∀ p ∈ Q, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → n ≤ p*q)
    (ht : ∀ p ∈ Q, PureWitness n p (t p))
    (hres : ∀ p ∈ Q, ¬ ReservedPrime b n p) :
    (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ properWeight n A := by
  classical
  unfold properWeight
  apply witness_budget Q (A \ roughSet n) t
    (fun _ hm => hG.1.1 (Finset.mem_sdiff.mp hm).1) hp hsep
  intro p hpQ
  obtain ⟨m,hm,hpm,hle⟩ := owner_before_witness hG (ht p hpQ)
    (fun hb hd => hres p hpQ (Or.inl ⟨hb,hd⟩))
  exact ⟨m,Finset.mem_sdiff.mpr ⟨hm,fun hr =>
    hres p hpQ (Or.inr ⟨m,hr,hpm⟩)⟩,hpm,hle⟩

theorem prime_is_witness {n p : ℕ} (hp : p.Prime) (hpn : p < n) :
    PureWitness n p p := by
  refine ⟨Finset.mem_Ico.mpr ⟨hp.one_le,hpn⟩,dvd_refl _,?_⟩
  intro q hq hqp
  exact ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm

/-- Every prime at or above sqrt(n), below n, and not consumed at
zero is charged to a distinct selected translate no later than itself.
No hypotheses on the distribution of primes are needed. -/
theorem large_prime_budget {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (Q : Finset ℕ)
    (hp : ∀ p ∈ Q, p.Prime) (hpn : ∀ p ∈ Q, p < n)
    (hsq : ∀ p ∈ Q, n ≤ p*p)
    (hinit : ∀ p ∈ Q, b = true → ¬ p ∣ n) :
    (∑ p ∈ Q, 1/((n-p:ℕ):ℝ)) ≤ weight n A := by
  apply full_witness_budget hG Q id hp _ (fun p h => prime_is_witness (hp p h) (hpn p h)) hinit
  intro p hpQ q hqQ _
  rcases le_total p q with h | h
  · exact (hsq p hpQ).trans (Nat.mul_le_mul_left p h)
  · exact (hsq q hqQ).trans (Nat.mul_le_mul_right q h)

/-- Full weight includes the forced rough contribution AND the
nonreserved witness budget, without double counting. -/
theorem rough_add_proper_budget {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (Q : Finset ℕ) (t : ℕ → ℕ)
    (hp : ∀ p ∈ Q, p.Prime)
    (hsep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → n ≤ p*q)
    (ht : ∀ p ∈ Q, PureWitness n p (t p))
    (hres : ∀ p ∈ Q, ¬ ReservedPrime b n p) :
    weight n (roughSet n) + (∑ p ∈ Q, 1/((n-t p:ℕ):ℝ)) ≤ weight n A := by
  classical
  have hs : properWeight n A + weight n (roughSet n) = weight n A := by
    unfold properWeight weight
    exact Finset.sum_sdiff (rough_forced hG)
  have hb := proper_witness_budget hG Q t hp hsep ht hres
  linarith

/-- The actual finite large-prime set is definable without a choice
of witnesses. Only primes consumed by initial zero are removed. -/
noncomputable def largePrimes (b : Bool) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p =>
    p.Prime ∧ n ≤ p*p ∧ (b = true → ¬ p ∣ n)

/-- Pointwise lower bound for every input and both conventions.
All constraints on the witness family have been discharged. -/
theorem full_ge_largePrimeSum {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) :
    (∑ p ∈ largePrimes b n, 1/((n-p:ℕ):ℝ)) ≤ weight n A := by
  classical
  apply large_prime_budget hG (largePrimes b n)
  · intro p h
    exact (Finset.mem_filter.mp h).2.1
  · intro p h
    exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  · intro p h
    exact (Finset.mem_filter.mp h).2.2.1
  · intro p h
    exact (Finset.mem_filter.mp h).2.2.2

/-- The exact interval from the earlier single-witness lemma, now
summed over every prime in the interval without double counting. -/
noncomputable def intervalPrimes (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun p =>
    p.Prime ∧ 2*p+2 ≤ n ∧ n < 3*p

/-- Unconditional collective lower bound for the proper weight once
n >= 9. The bound is a reciprocal sum, not merely one witness. -/
theorem proper_ge_intervalPrimeSum {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hn : 9 ≤ n) :
    (∑ p ∈ intervalPrimes n, 1/((n-p:ℕ):ℝ)) ≤ properWeight n A := by
  classical
  have hdata (p : ℕ) (hp : p ∈ intervalPrimes n) :
      p.Prime ∧ 2*p+2 ≤ n ∧ n < 3*p := (Finset.mem_filter.mp hp).2
  unfold properWeight
  apply witness_budget (intervalPrimes n) (A \ roughSet n) id
    (fun _ hm => hG.1.1 (Finset.mem_sdiff.mp hm).1)
    (fun p hp => (hdata p hp).1)
  · intro p hp q hq _
    have hp3 : 3 ≤ p := by have := (hdata p hp).2.2; omega
    have hq3 : 3 ≤ q := by have := (hdata q hq).2.2; omega
    have hmul : 3*p ≤ p*q := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hq3
    exact (le_of_lt (hdata p hp).2.2).trans hmul
  · intro p hp
    obtain ⟨m,hm,hpm⟩ := prime_interval_forces_proper hG
      (hdata p hp).1 (hdata p hp).2.1 (hdata p hp).2.2
    have hi := Finset.mem_Ico.mp (hG.1.1 (Finset.mem_sdiff.mp hm).1)
    exact ⟨m,hm,hpm,Nat.le_of_dvd (by omega) hpm⟩

/-- Cardinality form of the interval bound, useful for importing
a prime-counting lower bound without touching the greedy proof. -/
theorem proper_ge_intervalPrimeCount {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hn : 9 ≤ n) :
    ((intervalPrimes n).card:ℝ)/(n:ℝ) ≤ properWeight n A := by
  classical
  calc
    _ = ∑ _p ∈ intervalPrimes n, 1/(n:ℝ) := by
      simp [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ ∑ p ∈ intervalPrimes n, 1/((n-p:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpn := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n-p by omega)
      · exact_mod_cast (Nat.sub_le n p)
    _ ≤ _ := proper_ge_intervalPrimeSum hG hn

/-- The pure-witness definition includes every positive prime power
below n. This connects the deadline theorem to actual powers. -/
theorem prime_power_is_witness {n p k : ℕ} (hp : p.Prime)
    (hk : 0 < k) (ht : p^k < n) : PureWitness n p (p^k) := by
  refine ⟨Finset.mem_Ico.mpr ⟨by
    have hpos : 0 < p^k := pow_pos hp.pos _
    omega,ht⟩,?_,?_⟩
  · cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      exact dvd_mul_left _ _
  · intro q hq hqd
    have hdiv : ∀ j : ℕ, q ∣ p^j → q ∣ p := by
      intro j
      induction j with
      | zero =>
        intro h
        exact (hq.not_dvd_one (by simpa using h)).elim
      | succ j ih =>
        rw [pow_succ]
        intro h
        rcases (show q ∣ p^j ∨ q ∣ p from (hq.dvd_mul).mp h) with h | h
        · exact ih h
        · exact h
    exact ((hp.dvd_iff_eq hq.ne_one).mp (hdiv k hqd)).symm

/-- A prime power cannot be reached before its prime has been acquired,
except if the initial zero has already acquired it. -/
theorem prime_power_deadline {b : Bool} {n p k : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime) (hk : 0 < k)
    (ht : p^k < n) (hinit : b = true → ¬ p ∣ n) :
    ∃ m ∈ A, p ∣ m ∧ p^k ≤ m :=
  owner_before_witness hG (prime_power_is_witness hp hk ht) hinit

end Erdos460.PrimeCapacity

#print axioms Erdos460.PrimeCapacity.owner_before_witness
#print axioms Erdos460.PrimeCapacity.separated_primes_distinct_owners
#print axioms Erdos460.PrimeCapacity.witness_budget
#print axioms Erdos460.PrimeCapacity.full_witness_budget
#print axioms Erdos460.PrimeCapacity.proper_witness_budget
#print axioms Erdos460.PrimeCapacity.prime_is_witness
#print axioms Erdos460.PrimeCapacity.large_prime_budget
#print axioms Erdos460.PrimeCapacity.rough_add_proper_budget

#print axioms Erdos460.PrimeCapacity.full_ge_largePrimeSum
#print axioms Erdos460.PrimeCapacity.proper_ge_intervalPrimeSum
#print axioms Erdos460.PrimeCapacity.proper_ge_intervalPrimeCount

#print axioms Erdos460.PrimeCapacity.prime_power_is_witness
#print axioms Erdos460.PrimeCapacity.prime_power_deadline

#print axioms Erdos460.PrimeCapacity.witness_budget_of_no_shared_owner
#print axioms Erdos460.PrimeCapacity.shared_owner_ceiling
#print axioms Erdos460.PrimeCapacity.deadline_witness_budget
#print axioms Erdos460.PrimeCapacity.full_deadline_witness_budget
