/- Erdős 460 — middle-band first block: finite core (standalone).
   Core-only Lean 4.36.0, no Mathlib.  Compile: `lean MiddleBandWallCore.lean`.

   Certified here (unconditional, finite):
   * classification: a Y-rough offset in (Y, Y^2] is prime;
   * owner characterization: a rejected prime offset p (anchored greedy,
     anchor-coprime, rough mark) has an earlier selected owner c < p and a
     blocking prime ℓ with Y < ℓ < p, ℓ ∣ n - p, ℓ ∣ n - c, ℓ ∣ p - c;
   * active-prime uniqueness: one prime divides at most one selected mark;
   * CRT modulus cost: distinct active primes for one owner have product
     dividing that owner's mark, hence product ≤ mark.  Activating many
     primes for owner 1 therefore forces n to be at least their product + 1.
   NOT certified: any analytic estimate (Mertens, Brun–Titchmarsh, sieve
   shell bound), the first-block lower bound, or divergence.  See
   MiddleBandWall.md for the exact analytic wall. -/

namespace Erdos460MiddleBandWall

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem Prime.two_le {p : Nat} (hp : Prime p) : 2 ≤ p := hp.1

theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p, Prime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hp : Prime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hnot : ¬ ∀ d : Nat, d ∣ m → d = 1 ∨ d = m :=
        fun h => hp ⟨hm, h⟩
      have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hcon
        apply hnot
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hcon
      obtain ⟨d, hdvd, hd1, hdm⟩ := hex
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · rw [h] at hdvd; simp at hdvd; omega
        · exact h
      have hd2 : 2 ≤ d := by omega
      have hdlt : d < m := by
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-- Coprimality checked prime by prime. -/
theorem coprime_of_forall_prime {x y : Nat} (hx : x ≠ 0)
    (h : ∀ p : Nat, Prime p → p ∣ x → p ∣ y → False) :
    Nat.Coprime x y := by
  apply Classical.byContradiction
  intro hcop
  have hgcd_pos : 0 < Nat.gcd x y := by
    rcases Nat.eq_zero_or_pos (Nat.gcd x y) with h0 | h0
    · exfalso; apply hx
      have := Nat.gcd_dvd_left x y
      rw [h0] at this
      exact Nat.eq_zero_of_zero_dvd this
    · exact h0
  have hgcd2 : 2 ≤ Nat.gcd x y := by
    rcases Nat.lt_or_ge (Nat.gcd x y) 2 with hlt | hge
    · exfalso; apply hcop; omega
    · exact hge
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd (Nat.gcd x y) hgcd2
  exact h p hp (Nat.dvd_trans hpd (Nat.gcd_dvd_left x y))
    (Nat.dvd_trans hpd (Nat.gcd_dvd_right x y))

/-! ## Classification of the first middle block (Y, Y^2] -/

/-- `Y`-rough: every prime divisor exceeds `Y`. -/
def Rough (Y a : Nat) : Prop :=
  ∀ p : Nat, Prime p → p ∣ a → Y < p

/-- A rough offset in `(Y, Y^2]` is prime.  Boundary is sharp:
    `49` is `5`-rough and composite, but `49 > 5^2`. -/
theorem rough_le_sq_prime {Y a : Nat} (ha1 : 1 < a) (_haY : Y < a)
    (hle : a ≤ Y * Y) (hr : Rough Y a) : Prime a := by
  obtain ⟨p, hp, hpa⟩ := exists_prime_dvd a (by omega)
  have hpY : Y < p := hr p hp hpa
  obtain ⟨k, hk⟩ := hpa
  -- a = p * k; if k ≥ 2 then a prime divisor of k exceeds Y, so a > Y^2.
  have hk1 : k = 1 := by
    apply Classical.byContradiction
    intro hkne
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; simp at hk; omega
      · exact h
    have hk2 : 2 ≤ k := by omega
    obtain ⟨q, hq, hqk⟩ := exists_prime_dvd k hk2
    have hqa : q ∣ a := by
      obtain ⟨t, ht⟩ := hqk
      exact ⟨p * t, by rw [hk, ht]; exact Nat.mul_left_comm p q t⟩
    have hqY : Y < q := hr q hq hqa
    have hqk_le : q ≤ k := Nat.le_of_dvd hkpos hqk
    have hgt : Y * Y < a := by
      rw [hk]
      calc Y * Y < p * q := Nat.mul_lt_mul_of_lt_of_le hpY (Nat.le_of_lt hqY) (by have := hq.two_le; omega)
        _ ≤ p * k := Nat.mul_le_mul_left p hqk_le
    omega
  rw [hk, hk1, Nat.mul_one]
  exact hp

/-! ## Greedy, owners, active primes -/

def Eligible (n : Nat) (sel : Nat → Bool) (a : Nat) : Prop :=
  1 ≤ a ∧ a < n ∧ Nat.Coprime (n - a) n ∧
    ∀ c : Nat, c < a → sel c = true → Nat.Coprime (n - a) (n - c)

def Greedy (n : Nat) (sel : Nat → Bool) : Prop :=
  ∀ a : Nat, sel a = true ↔ Eligible n sel a

/-- Owner characterization of a rejected prime offset in the first block.
    Hypotheses are exactly what primorial starts supply: anchor coprimality
    and a rough mark (no prime divisor of `n - p` is `≤ Y`). -/
theorem rejected_prime_has_owner {n Y p : Nat} {sel : Nat → Bool}
    (hg : Greedy n sel) (hp : Prime p) (_hpY : Y < p) (hpn : p < n)
    (hanchor : Nat.Coprime (n - p) n)
    (hrough : ∀ ℓ : Nat, Prime ℓ → ℓ ∣ n - p → Y < ℓ)
    (hrej : sel p = false) :
    ∃ c ℓ : Nat, c < p ∧ sel c = true ∧ Prime ℓ ∧ Y < ℓ ∧ ℓ < p ∧
      ℓ ∣ n - p ∧ ℓ ∣ n - c ∧ ℓ ∣ p - c := by
  -- Eligibility must fail in the pairwise-coprime clause.
  have hnotelig : ¬ Eligible n sel p := by
    intro he
    have := (hg p).mpr he
    rw [hrej] at this
    exact Bool.false_ne_true this
  have hex : ∃ c : Nat, c < p ∧ sel c = true ∧
      ¬ Nat.Coprime (n - p) (n - c) := by
    apply Classical.byContradiction
    intro hcon
    apply hnotelig
    refine ⟨by have := hp.two_le; omega, hpn, hanchor, ?_⟩
    intro c hcp hsel
    apply Classical.byContradiction
    intro hncop
    exact hcon ⟨c, hcp, hsel, hncop⟩
  obtain ⟨c, hcp, hsel, hncop⟩ := hex
  have hgcd_pos : 0 < Nat.gcd (n - p) (n - c) := by
    rcases Nat.eq_zero_or_pos (Nat.gcd (n - p) (n - c)) with h0 | h0
    · exfalso
      have hdvd := Nat.gcd_dvd_left (n - p) (n - c)
      rw [h0] at hdvd
      have : n - p = 0 := Nat.eq_zero_of_zero_dvd hdvd
      omega
    · exact h0
  have hgcd2 : 2 ≤ Nat.gcd (n - p) (n - c) := by
    rcases Nat.lt_or_ge (Nat.gcd (n - p) (n - c)) 2 with hlt | hge
    · exfalso; apply hncop; omega
    · exact hge
  obtain ⟨ℓ, hℓ, hℓgcd⟩ := exists_prime_dvd _ hgcd2
  have hℓp : ℓ ∣ n - p := Nat.dvd_trans hℓgcd (Nat.gcd_dvd_left _ _)
  have hℓc : ℓ ∣ n - c := Nat.dvd_trans hℓgcd (Nat.gcd_dvd_right _ _)
  have hℓY : Y < ℓ := hrough ℓ hℓ hℓp
  have hℓdiff : ℓ ∣ p - c := by
    have h := Nat.dvd_sub hℓc hℓp
    have heq : (n - c) - (n - p) = p - c := by omega
    rwa [heq] at h
  have hc1 : 1 ≤ c := ((hg c).mp hsel).1
  have hℓlt : ℓ < p := by
    have hle : ℓ ≤ p - c := Nat.le_of_dvd (by omega) hℓdiff
    omega
  exact ⟨c, ℓ, hcp, hsel, hℓ, hℓY, hℓlt, hℓp, hℓc, hℓdiff⟩

/-- One prime divides at most one selected mark (active-prime uniqueness). -/
theorem active_prime_unique {n : Nat} {sel : Nat → Bool}
    (hg : Greedy n sel) {c c' ℓ : Nat} (hc : sel c = true)
    (hc' : sel c' = true) (hlt : c < c') (hℓ : Prime ℓ)
    (hℓc : ℓ ∣ n - c) (hℓc' : ℓ ∣ n - c') : False := by
  have hcop : Nat.Coprime (n - c') (n - c) :=
    ((hg c').mp hc').2.2.2 c hlt hc
  have hℓgcd : ℓ ∣ Nat.gcd (n - c') (n - c) :=
    Nat.dvd_gcd hℓc' hℓc
  rw [hcop] at hℓgcd
  have := Nat.le_of_dvd (by omega) hℓgcd
  have := hℓ.two_le
  omega

/-! ## CRT modulus cost for one owner -/

theorem Prime.coprime_of_not_dvd {ℓ M : Nat} (hℓ : Prime ℓ)
    (h : ¬ ℓ ∣ M) : Nat.Coprime ℓ M := by
  apply coprime_of_forall_prime (by have := hℓ.two_le; omega)
  intro q hq hqℓ hqM
  rcases hℓ.2 q hqℓ with h1 | hq_eq
  · have := hq.two_le; omega
  · rw [hq_eq] at hqM; exact h hqM

theorem prime_not_dvd_prod {ℓ : Nat} (hℓ : Prime ℓ) :
    ∀ L : List Nat, (∀ q ∈ L, Prime q) → ℓ ∉ L → ¬ ℓ ∣ L.prod := by
  intro L
  induction L with
  | nil =>
    intro _ _ hdvd
    simp only [List.prod_nil] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have h2 := hℓ.two_le
    omega
  | cons a L ih =>
    intro hprimes hmem hdvd
    have ha : Prime a := hprimes a (by simp)
    have hℓa : ¬ ℓ ∣ a := by
      intro hd
      rcases ha.2 ℓ hd with h1 | hℓ_eq
      · have := hℓ.two_le; omega
      · apply hmem; simp [hℓ_eq]
    have hcop : Nat.Coprime ℓ a := hℓ.coprime_of_not_dvd hℓa
    rw [List.prod_cons] at hdvd
    have hdvd' : ℓ ∣ L.prod := hcop.dvd_of_dvd_mul_left hdvd
    exact ih (fun q hq => hprimes q (by simp [hq]))
      (fun h => hmem (by simp [h])) hdvd'

/-- Distinct active primes for one owner: their product divides the mark. -/
theorem prod_dvd_of_forall_prime_dvd {m : Nat} :
    ∀ L : List Nat, L.Nodup → (∀ q ∈ L, Prime q) →
      (∀ q ∈ L, q ∣ m) → L.prod ∣ m := by
  intro L
  induction L with
  | nil => intro _ _ _; simp
  | cons a L ih =>
    intro hnodup hprimes hdvd
    rw [List.nodup_cons] at hnodup
    have ha : Prime a := hprimes a (by simp)
    have hprod : L.prod ∣ m :=
      ih hnodup.2 (fun q hq => hprimes q (by simp [hq]))
        (fun q hq => hdvd q (by simp [hq]))
    have hcop : Nat.Coprime a L.prod :=
      ha.coprime_of_not_dvd
        (prime_not_dvd_prod ha L
          (fun q hq => hprimes q (by simp [hq])) hnodup.1)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (by simp)) hprod

/-- Modulus cost, owner 1 form: if distinct primes `L` are all active for
    owner `1` (each divides `n - 1`), then `L.prod ≤ n - 1`, i.e.
    `n ≥ L.prod + 1`.  CRT activation is never free. -/
theorem crt_cost_owner_one {n : Nat} {L : List Nat} (hn : 1 < n)
    (hnodup : L.Nodup) (hprimes : ∀ q ∈ L, Prime q)
    (hactive : ∀ q ∈ L, q ∣ n - 1) : L.prod + 1 ≤ n := by
  have hdvd : L.prod ∣ n - 1 :=
    prod_dvd_of_forall_prime_dvd L hnodup hprimes hactive
  have hle : L.prod ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ## Finite controls (positive / falsifier / boundary) -/

theorem prime_seven : Prime 7 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hd_le : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at hd ⊢ <;> omega

theorem prime_five : Prime 5 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hd_le : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at hd ⊢ <;> omega

theorem prime_eleven : Prime 11 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hd_le : d ≤ 11 := Nat.le_of_dvd (by decide) hd
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at hd ⊢ <;> omega

-- Positive: 7 is 5-rough, 5 < 7 ≤ 25, and prime.
example : Prime 7 := by
  apply rough_le_sq_prime (Y := 5) (a := 7) (by decide) (by decide) (by decide)
  intro p hp hpd
  have hp_le : p ≤ 7 := Nat.le_of_dvd (by decide) hpd
  have hp2 := hp.two_le
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at hpd ⊢ <;> omega

-- Falsifier for dropping roughness: 25 ≤ 5^2 but 25 is not prime,
-- and indeed 25 is not 5-rough (prime divisor 5 is not > 5).
example : ¬ Prime 25 := by
  intro h
  rcases h.2 5 (by decide) with h1 | h2 <;> omega
example : ¬ Rough 5 25 := by
  intro hr
  have h := hr 5 prime_five (by decide)
  omega

-- Boundary: 49 is 5-rough and composite; the bound a ≤ Y^2 is essential.
example : Rough 5 49 := by
  intro p hp hpd
  have hp2 := hp.two_le
  apply Classical.byContradiction
  intro hnot
  have hp_le : p ≤ 5 := by omega
  have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  all_goals simp at hpd
example : ¬ Prime 49 := by
  intro h
  rcases h.2 7 (by decide) with h1 | h2 <;> omega

-- CRT cost control: primes 7, 11 active for owner 1 force n ≥ 78.
example {n : Nat} (hn : 1 < n) (h7 : 7 ∣ n - 1) (h11 : 11 ∣ n - 1) :
    78 ≤ n := by
  have h := crt_cost_owner_one (L := [7, 11]) hn (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl
        · exact prime_seven
        · exact prime_eleven)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> assumption)
  simpa using h

#print axioms rough_le_sq_prime
#print axioms rejected_prime_has_owner
#print axioms active_prime_unique
#print axioms crt_cost_owner_one

end Erdos460MiddleBandWall
