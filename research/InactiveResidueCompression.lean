import Init

set_option autoImplicit false

namespace Erdos460InactiveCompression

/-- Independent divisor formulation of prime, with no Mathlib dependency. -/
def PrimeDiv (p : Nat) : Prop :=
  1 < p ∧ ∀ d, 1 < d → d ∣ p → d = p

/-- Exact deep-rough predicate; the unit is vacuously deep. -/
def Deep (n F a : Nat) : Prop :=
  ∀ p, 1 < p → p ∣ n-a → F*a < p

/-- A nonunit positive integer has a prime factor. -/
theorem prime_factor : ∀ m : Nat, 1 < m →
    ∃ p, PrimeDiv p ∧ p ∣ m := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpr : PrimeDiv m
    · exact ⟨m,hpr, Nat.dvd_refl m⟩
    · have hproper : ∃ d, 1 < d ∧ d ∣ m ∧ d < m := by
        apply Classical.byContradiction
        intro hnone
        apply hpr
        refine ⟨hm, ?_⟩
        intro d hd hdm
        by_cases he : d = m
        · exact he
        · have hle := Nat.le_of_dvd (by omega : 0 < m) hdm
          exact False.elim (hnone ⟨d,hd,hdm,by omega⟩)
      obtain ⟨d,hd,hdm,hdlt⟩ := hproper
      obtain ⟨p,hp,hpd⟩ := ih d hdlt hd
      exact ⟨p,hp, Nat.dvd_trans hpd hdm⟩

/-- An inactive prime actually hits a prime offset q in a specific
    congruence class. It is not merely a missing anchor factor. -/
def ActualInactiveHit (n F q p : Nat) : Prop :=
  PrimeDiv p ∧ p ≤ F*q ∧ p ∣ n-q ∧ ¬ p ∣ n ∧ p ≠ q

/-- Exact inactive-residue alternative. If q is prime and does not divide
    n, failing deep-roughness produces an *actual* inactive prime p
    dividing n-q; conversely such a hit kills deep-roughness. -/
theorem not_deep_iff_actual_inactive {n F q : Nat}
    (hq : PrimeDiv q) (hqn : q < n) (hnq : ¬ q ∣ n) :
    ¬ Deep n F q ↔ ∃ p, ActualInactiveHit n F q p := by
  constructor
  · intro hnot
    have hbad : ∃ d, 1 < d ∧ d ∣ n-q ∧ d ≤ F*q := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      intro d hd hdiv
      apply Classical.byContradiction
      intro hsmall
      exact hnone ⟨d,hd,hdiv,Nat.le_of_not_gt hsmall⟩
    obtain ⟨d,hd,hdiv,hdF⟩ := hbad
    obtain ⟨p,hp,hpd⟩ := prime_factor d hd
    have hpnq : p ∣ n-q := Nat.dvd_trans hpd hdiv
    have hpF : p ≤ F*q := by
      have hle := Nat.le_of_dvd (by omega : 0 < d) hpd
      omega
    have hpnotn : ¬ p ∣ n := by
      intro hpn
      have hqdiv : p ∣ q := by
        have hh := Nat.dvd_sub hpn hpnq
        rw [Nat.sub_sub_self (Nat.le_of_lt hqn)] at hh
        exact hh
      have he : p = q := hq.2 p hp.1 hqdiv
      exact hnq (he ▸ hpn)
    have hpneq : p ≠ q := by
      intro he
      subst p
      have hqdiv : q ∣ n := by
        have hh := Nat.dvd_add hpnq (Nat.dvd_refl q)
        rw [Nat.sub_add_cancel (Nat.le_of_lt hqn)] at hh
        exact hh
      exact hnq hqdiv
    exact ⟨p,hp,hpF,hpnq,hpnotn,hpneq⟩
  · intro ⟨p,hp,hpF,hpnq,_,_⟩
    intro hdeep
    have hgt := hdeep p hp.1 hpnq
    omega

/-- Once an inactive factor hits a prime offset, its residue must be
    the exact nonzero prime-offset residue (not an arbitrary CRT label). -/
theorem inactive_hit_residue {n F q p : Nat}
    (h : ActualInactiveHit n F q p) (hqp : q < p) (hqn : q ≤ n) :
    n % p = q := by
  obtain ⟨_,_,hd,_,_⟩ := h
  obtain ⟨k,hk⟩ := hd
  have hn : n = q + p*k := by omega
  rw [hn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hqp]

/-- Every actual inactive hit lies on the *fixed* residue n mod p,
    even when p is smaller than the prime offset q. -/
theorem inactive_hit_mod {n F q p : Nat}
    (hit : ActualInactiveHit n F q p) (hqn : q ≤ n) :
    n % p = q % p := by
  have hd : p ∣ n-q := hit.2.2.1
  obtain ⟨k,hk⟩ := hd
  have hn : n = q + p*k := by omega
  rw [hn,Nat.add_mul_mod_self_left]

/-- Deep residues with a>=2 are parity-opposite to n whenever F>=1.
    In particular, one inactive factor 2 may kill every odd prime
    offset for an odd n; unconditioned prime AP budgets cannot work. -/
theorem deep_parity_opposite {n F a : Nat} (ha : 2 ≤ a)
    (han : a < n) (hF : 1 ≤ F) (hd : Deep n F a) :
    n % 2 ≠ a % 2 := by
  intro hsame
  have heven : 2 ∣ n-a := by omega
  have hcut : 2 ≤ F*a := by
    have hh := Nat.mul_le_mul_right a hF
    omega
  have hdeep := hd 2 (by decide) heven
  omega

/-- The parity wall applies directly to odd prime offsets: an odd
    anchor n kills all odd offsets q>=3 through inactive p=2. -/
theorem odd_anchor_odd_offset_not_deep {n F q : Nat}
    (hn : n % 2 = 1) (hq : q % 2 = 1)
    (hq3 : 3 ≤ q) (hqn : q < n) (hF : 1 ≤ F) :
    ¬ Deep n F q := by
  intro hd
  have hsame : n % 2 = q % 2 := by omega
  exact (deep_parity_opposite (by omega) hqn hF hd) hsame

/-- Above the half-open block-width threshold p≥Q, a single prime
    factor cannot kill two different offsets in (Q,2Q]. This sharpens
    the earlier p>2Q interface: the actual gap is strictly less than Q. -/
theorem high_hit_unique {n Q p q₁ q₂ : Nat}
    (hp : Q ≤ p) (hq₁ : Q < q₁) (hq₁' : q₁ ≤ 2*Q)
    (hq₂ : Q < q₂) (hq₂' : q₂ ≤ 2*Q)
    (hn₁ : q₁ ≤ n) (hn₂ : q₂ ≤ n)
    (hd₁ : p ∣ n-q₁) (hd₂ : p ∣ n-q₂) : q₁ = q₂ := by
  rcases Nat.lt_trichotomy q₁ q₂ with hlt | he | hgt
  · have hdiv : p ∣ q₂-q₁ := by
      have hh := Nat.dvd_sub hd₁ hd₂
      have hs : (n-q₁)-(n-q₂)=q₂-q₁ := by omega
      rw [hs] at hh
      exact hh
    have hle := Nat.le_of_dvd (by omega : 0 < q₂-q₁) hdiv
    omega
  · exact he
  · have hdiv : p ∣ q₁-q₂ := by
      have hh := Nat.dvd_sub hd₂ hd₁
      have hs : (n-q₂)-(n-q₁)=q₁-q₂ := by omega
      rw [hs] at hh
      exact hh
    have hle := Nat.le_of_dvd (by omega : 0 < q₁-q₂) hdiv
    omega

/-- Every non-deep prime q not dividing n in a dyadic block must be
    covered by either an actual *small inactive residue* p<Q, or an
    actual high inactive residue p≥Q, whose reuse is forbidden by the
    preceding theorem. This dichotomy is not a sieve bound. -/
theorem prime_block_inactive_cover {n F Q q : Nat}
    (hq : PrimeDiv q) (hqn : q < n) (hnq : ¬ q ∣ n)
    (_hblock : Q < q ∧ q ≤ 2*Q)
    (hnot : ¬ Deep n F q) :
    (∃ p, p < Q ∧ ActualInactiveHit n F q p) ∨
    (∃ p, Q ≤ p ∧ ActualInactiveHit n F q p) := by
  obtain ⟨p,hp⟩ := (not_deep_iff_actual_inactive hq hqn hnq).mp hnot
  rcases Nat.lt_or_ge p Q with hlt | hge
  · exact Or.inl ⟨p,hlt,hp⟩
  · exact Or.inr ⟨p,hge,hp⟩

/-- The high-residue injectivity is sharp as a *half-block threshold*.
    A small inactive factor 3<Q=10 hits two distinct PRIME offsets
    11 and 17 at n=20 (the 3-residue is 2). -/
theorem small_factor_reuse_falsifier :
    10 < 11 ∧ 11 ≤ 2*10 ∧
    10 < 17 ∧ 17 ≤ 2*10 ∧
    3 < 10 ∧ 3 ∣ 20-11 ∧ 3 ∣ 20-17 ∧ ¬ (3 ∣ 20) := by
  decide

/-- CRT-height alone cannot obstruct simultaneous actual inactive hits:
    n=30, p=17,19,23 hit the prime offsets q=13,11,7, respectively.
    Their product is >n, yet they divide the same n-q's and no p|n. -/
theorem oversized_crt_falsifier :
    30 < 17*19*23 ∧
    17 ∣ 30-13 ∧ 19 ∣ 30-11 ∧ 23 ∣ 30-7 ∧
    ¬ 17 ∣ 30 ∧ ¬ 19 ∣ 30 ∧ ¬ 23 ∣ 30 ∧
    17 ≤ 4*13 ∧ 19 ≤ 4*11 ∧ 23 ≤ 4*7 := by
  decide

/-- This primality audit is finite but genuinely proves the
    divisor-based prime predicate, rather than assuming a prime oracle. -/
theorem prime_7 : PrimeDiv 7 := by
  refine ⟨by decide, ?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 7) hdiv
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_11 : PrimeDiv 11 := by
  refine ⟨by decide, ?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 11) hdiv
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_13 : PrimeDiv 13 := by
  refine ⟨by decide, ?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 13) hdiv
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_17 : PrimeDiv 17 := by
  refine ⟨by decide, ?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 17) hdiv
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_19 : PrimeDiv 19 := by
  refine ⟨by decide, ?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 19) hdiv
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_23 : PrimeDiv 23 := by
  refine ⟨by decide, ?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 23) hdiv
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23
  all_goals subst d
  all_goals first | exact rfl | omega

/-- The exact CRT-height falsifier uses genuine primes for both the
    offset coordinates and the inactive factor coordinates. -/
theorem oversized_crt_prime_falsifier :
    PrimeDiv 7 ∧ PrimeDiv 11 ∧ PrimeDiv 13 ∧
    PrimeDiv 17 ∧ PrimeDiv 19 ∧ PrimeDiv 23 ∧
    30 < 17*19*23 ∧
    ActualInactiveHit 30 4 13 17 ∧
    ActualInactiveHit 30 4 11 19 ∧
    ActualInactiveHit 30 4 7 23 := by
  refine ⟨prime_7,prime_11,prime_13,prime_17,prime_19,prime_23,
    by decide,?_,?_,?_⟩
  · exact ⟨prime_17,by decide,by decide,by decide,by decide⟩
  · exact ⟨prime_19,by decide,by decide,by decide,by decide⟩
  · exact ⟨prime_23,by decide,by decide,by decide,by decide⟩

#print axioms oversized_crt_prime_falsifier
#print axioms prime_7
#print axioms prime_11
#print axioms prime_13
#print axioms prime_17
#print axioms prime_19
#print axioms prime_23

#print axioms prime_factor
#print axioms not_deep_iff_actual_inactive
#print axioms inactive_hit_residue
#print axioms inactive_hit_mod
#print axioms deep_parity_opposite
#print axioms odd_anchor_odd_offset_not_deep
#print axioms high_hit_unique
#print axioms prime_block_inactive_cover
#print axioms small_factor_reuse_falsifier
#print axioms oversized_crt_falsifier

end Erdos460InactiveCompression
