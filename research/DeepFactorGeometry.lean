import Init

set_option autoImplicit false

namespace Erdos460DeepGeometry

/-- Strict offset convention: the anchor a=0 is not charged, and a=n is excluded. -/
def StrictOffset (n a : Nat) : Prop := 0 < a ∧ a < n

/-- A divisor-based primality predicate, independent of Mathlib's prime API. -/
def PrimeDiv (m : Nat) : Prop :=
  1 < m ∧ ∀ d, 1 < d → d ∣ m → d = m

/-- Exact large-least-factor predicate, including m=1 vacuously.
    For a<n this is equivalent to P⁻(n-a)>F*a with P⁻(1)=∞. -/
def Deep (n F a : Nat) : Prop :=
  ∀ d, 1 < d → d ∣ n-a → F*a < d

/-- A factor occurring in a list divides its product. -/
theorem member_divides_product (ps : List Nat) (d : Nat)
    (hd : d ∈ ps) : d ∣ ps.prod := by
  induction ps with
  | nil => simp at hd
  | cons p ps ih =>
    obtain (rfl | hmem) := List.mem_cons.mp hd
    · simp only [List.prod_cons]
      exact Nat.dvd_mul_right _ _
    · simp only [List.prod_cons]
      obtain ⟨t, ht⟩ := ih hmem
      refine ⟨p*t,?_⟩
      rw [ht]
      ac_rfl

/-- Factor-count geometry: if every factor exceeds b, then the product
    dominates (b+1)^k, counting repeated factors with multiplicity. -/
theorem power_le_product (b : Nat) (ps : List Nat)
    (h : ∀ p, p ∈ ps → b ≤ p) : b ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : b ≤ p := h p (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ q, q ∈ ps → b ≤ q := by
      intro q hq
      exact h q (List.mem_cons.mpr (Or.inr hq))
    have hp' := Nat.mul_le_mul hp (ih ht)
    simpa only [List.prod_cons, List.length_cons, Nat.pow_succ,
      Nat.mul_comm b (b ^ ps.length)] using hp'

/-- Every proposed factorization of an actual deep translate lies
    strictly below the height n in its factor-count geometry. -/
theorem deep_factor_capacity {n F a : Nat} (ha : StrictOffset n a)
    (hdeep : Deep n F a) (ps : List Nat)
    (hfac : ∀ p, p ∈ ps → 1 < p) (he : ps.prod = n-a) :
    (F*a+1) ^ ps.length < n := by
  have ht : ∀ p, p ∈ ps → F*a+1 ≤ p := by
    intro p hp
    have hpdiv : p ∣ n-a := he ▸ member_divides_product ps p hp
    exact Nat.succ_le_of_lt (hdeep p (hfac p hp) hpdiv)
  have hprod := power_le_product (F*a+1) ps ht
  rw [he] at hprod
  obtain ⟨ha0,han⟩ := ha
  omega

/-- The exact critical square boundary prohibits composite translates.
    No analytic sieve or greedy hypothesis enters this lemma. -/
theorem deep_no_two_factors {n F a p q : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hp : 1 < p) (hq : 1 < q) (he : n-a = p*q)
    (hroot : n ≤ (F*a+1)*(F*a+1)) : False := by
  have hpp : p ∣ n-a := by rw [he]; exact Nat.dvd_mul_right p q
  have hqq : q ∣ n-a := by rw [he]; exact Nat.dvd_mul_left q p
  have hpl : F*a+1 ≤ p := Nat.succ_le_of_lt (hdeep p hp hpp)
  have hql : F*a+1 ≤ q := Nat.succ_le_of_lt (hdeep q hq hqq)
  have hmul := Nat.mul_le_mul hpl hql
  obtain ⟨ha0,han⟩ := ha
  omega

/-- Deep translates at or above the square-root boundary are unit or prime.
    This does not assert that all deep translates are prime. -/
theorem deep_prime_or_unit {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot : n ≤ (F*a+1)*(F*a+1)) :
    n-a = 1 ∨ PrimeDiv (n-a) := by
  obtain ⟨ha0,han⟩ := ha
  have ha' : StrictOffset n a := ⟨ha0,han⟩
  by_cases hunit : n-a = 1
  · exact Or.inl hunit
  · right
    have hm : 1 < n-a := by
      have : 0 < n-a := by omega
      omega
    apply Classical.byContradiction
    intro hnot
    have hproper : ∃ p, 1 < p ∧ p ∣ n-a ∧ p < n-a := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      refine ⟨hm,?_⟩
      intro p hp hpdiv
      by_cases he : p = n-a
      · exact he
      · have hpbound := Nat.le_of_dvd (by omega : 0 < n-a) hpdiv
        exact False.elim (hno ⟨p,hp,hpdiv,by omega⟩)
    obtain ⟨p,hp,hpdiv,hplt⟩ := hproper
    obtain ⟨q,hqeq⟩ := hpdiv
    have hq : 1 < q := by
      apply Classical.byContradiction
      intro hqbad
      have hcase : q = 0 ∨ q = 1 := by omega
      rcases hcase with hz | ho
      · rw [hz] at hqeq; simp at hqeq; omega
      · rw [ho] at hqeq; simp at hqeq; omega
    exact deep_no_two_factors ha' hdeep hp hq hqeq hroot

/-- For every divisor of a deep translate the common integer n has
    least positive residue exactly the offset a, not a random residue. -/
theorem deep_divisor_residue {n F a p : Nat}
    (ha : StrictOffset n a) (hF : 1 ≤ F) (hdeep : Deep n F a)
    (hp : 1 < p) (hd : p ∣ n-a) : n % p = a := by
  obtain ⟨ha0,han⟩ := ha
  have hlt : a < p := by
    have hh := hdeep p hp hd
    have hf := Nat.mul_le_mul_right a hF
    omega
  obtain ⟨t, ht⟩ := hd
  have hn : n = a + p*t := by omega
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Any two distinct deep offsets have coprime translates, provided F≥1.
    Thus every deep set is globally admissible before a greedy scan. -/
theorem deep_pairwise_coprime {n F a b : Nat}
    (hF : 1 ≤ F) (hab : a < b) (hbn : b < n)
    (hdeep : Deep n F b) : Nat.Coprime (n-a) (n-b) := by
  change (n-a).gcd (n-b) = 1
  by_cases h : (n-a).gcd (n-b) = 1
  · exact h
  · let p := (n-a).gcd (n-b)
    have hpdiva : p ∣ n-a := Nat.gcd_dvd_left _ _
    have hpdivb : p ∣ n-b := Nat.gcd_dvd_right _ _
    have hpos : 0 < p := by
      apply Classical.byContradiction
      intro hh
      have hzero : p = 0 := by omega
      have hd : 0 ∣ n-b := hzero ▸ hpdivb
      simp at hd
      omega
    have hgt : 1 < p := by omega
    have hdeep' := hdeep p hgt hpdivb
    have hgap : (n-a)-(n-b) = b-a := by omega
    have hg : p ∣ b-a := by
      rw [← hgap]
      exact Nat.dvd_sub hpdiva hpdivb
    have hle : p ≤ b-a := Nat.le_of_dvd (by omega) hg
    have hFbound := Nat.mul_le_mul_right b hF
    exact False.elim (by omega)

/-- Deep translates have no collision with any earlier translated mark,
    including the anchor at b=0. This is valid in both greedy conventions,
    without identifying or switching their schedules. -/
theorem deep_admissible_after_any_history {n F a : Nat}
    (ha : StrictOffset n a) (hF : 1 ≤ F) (hdeep : Deep n F a) :
    ∀ b : Nat, b < a → Nat.Coprime (n-b) (n-a) := by
  intro b hb
  exact deep_pairwise_coprime hF hb ha.2 hdeep

/-- A k-factor deep translate cannot exist at or beyond its
    k-th-root threshold. Repeated prime factors are counted. -/
theorem deep_factor_exclusion {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (ps : List Nat) (hfac : ∀ p, p ∈ ps → 1 < p)
    (he : ps.prod = n-a)
    (hroot : n ≤ (F*a+1)^ps.length) : False := by
  have hc := deep_factor_capacity ha hdeep ps hfac he
  omega

/-- A composite integer greater than one has a genuine two-factor
    decomposition; the complementary factor is also nonunit. -/
theorem factor_nonprime {m : Nat} (hm : 1 < m)
    (hcomp : ¬ PrimeDiv m) :
    ∃ p q, 1 < p ∧ 1 < q ∧ m = p*q := by
  have hproper : ∃ p, 1 < p ∧ p ∣ m ∧ p < m := by
    apply Classical.byContradiction
    intro hno
    apply hcomp
    refine ⟨hm,?_⟩
    intro p hp hpdiv
    by_cases he : p = m
    · exact he
    · have hle := Nat.le_of_dvd (by omega : 0 < m) hpdiv
      exact False.elim (hno ⟨p,hp,hpdiv,by omega⟩)
  obtain ⟨p,hp,hpdiv,hplt⟩ := hproper
  obtain ⟨q,hqeq⟩ := hpdiv
  refine ⟨p,q,hp,?_,hqeq⟩
  apply Classical.byContradiction
  intro hqbad
  have hcase : q = 0 ∨ q = 1 := by omega
  rcases hcase with hz | ho
  · rw [hz] at hqeq
    simp at hqeq
    omega
  · rw [ho] at hqeq
    simp at hqeq
    omega

/-- The entire upper third-root region consists of units, primes or
    semiprimes. Crucially, semiprimes include squares p*p. -/
theorem deep_unit_prime_semiprime {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot3 : n ≤ (F*a+1)^3) :
    n-a = 1 ∨ PrimeDiv (n-a) ∨
      ∃ p q, PrimeDiv p ∧ PrimeDiv q ∧ n-a = p*q := by
  by_cases hunit : n-a = 1
  · exact Or.inl hunit
  have hm : 1 < n-a := by
    have hn : 0 < n-a := by
      obtain ⟨ha0, han⟩ := ha
      omega
    omega
  by_cases hp : PrimeDiv (n-a)
  · exact Or.inr (Or.inl hp)
  obtain ⟨p,q,hp1,hq1,hmul⟩ := factor_nonprime hm hp
  have hpprime : PrimeDiv p := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨u,v,hu,hv,he⟩ := factor_nonprime hp1 hnot
    have hfac : ([u,v,q] : List Nat).prod = n-a := by
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
      rw [hmul, he]
      ac_rfl
    exact deep_factor_exclusion ha hdeep [u,v,q]
      (by simp [hu,hv,hq1]) hfac (by simpa using hroot3)
  have hqprime : PrimeDiv q := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨u,v,hu,hv,he⟩ := factor_nonprime hq1 hnot
    have hfac : ([p,u,v] : List Nat).prod = n-a := by
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
      rw [hmul, he]
    exact deep_factor_exclusion ha hdeep [p,u,v]
      (by simp [hu,hv,hp1]) hfac (by simpa using hroot3)
  exact Or.inr (Or.inr ⟨p,q,hpprime,hqprime,hmul⟩)

/-- In the semiprime belt at F*a+1 above the cube root of n, a
    deep composite is forced to be a product of *two actual primes*. -/
theorem deep_composite_semiprime {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot3 : n ≤ (F*a+1)^3)
    (hunit : n-a ≠ 1) (hcomp : ¬ PrimeDiv (n-a)) :
    ∃ p q, PrimeDiv p ∧ PrimeDiv q ∧ n-a = p*q := by
  rcases deep_unit_prime_semiprime ha hdeep hroot3 with hu | hp | hpq
  · exact False.elim (hunit hu)
  · exact False.elim (hcomp hp)
  · exact hpq

/-- The exact unsieved pair row for the cubic-root semiprime belt.
    It is a statement about factors of the same n-a, not random residues. -/
def SemiPairRow (n F a p q : Nat) : Prop :=
  StrictOffset n a ∧ PrimeDiv p ∧ PrimeDiv q ∧ p ≤ q ∧
  n-a = p*q ∧ F*a < p ∧ F*a < q

/-- Every deep composite above the cubic-root boundary occupies a
    genuine semiprime pair row; no greedy or sieve input is necessary. -/
theorem deep_composite_pair_row {n F a : Nat}
    (ha : StrictOffset n a) (hdeep : Deep n F a)
    (hroot3 : n ≤ (F*a+1)^3)
    (hunit : n-a ≠ 1) (hcomp : ¬ PrimeDiv (n-a)) :
    ∃ p q, SemiPairRow n F a p q := by
  obtain ⟨p,q,hp,hq,he⟩ :=
    deep_composite_semiprime ha hdeep hroot3 hunit hcomp
  have hpl : F*a < p := by
    apply hdeep p hp.1
    rw [he]
    exact Nat.dvd_mul_right p q
  have hql : F*a < q := by
    apply hdeep q hq.1
    rw [he]
    exact Nat.dvd_mul_left q p
  rcases Nat.le_total p q with hpq | hqp
  · exact ⟨p,q,ha,hp,hq,hpq,he,hpl,hql⟩
  · refine ⟨q,p,ha,hq,hp,hqp,?_,hql,hpl⟩
    rw [he]
    exact Nat.mul_comm p q

/-- A pair row pins its offset uniquely at a fixed n. This is the
    arithmetic injection needed for a pair-counting upper envelope. -/
theorem pair_row_offset_unique {n F a b p q : Nat}
    (ha : SemiPairRow n F a p q)
    (hb : SemiPairRow n F b p q) : a = b := by
  have h1 := ha.1.2
  have h2 := hb.1.2
  have hpqa := ha.2.2.2.2.1
  have hpqb := hb.2.2.2.2.1
  omega

/-- The pair row is an honest n-specific product equation and gives
    the same least-positive-residue fingerprint for both prime factors. -/
theorem pair_row_residues {n F a p q : Nat}
    (hr : SemiPairRow n F a p q) (hF : 1 ≤ F) :
    n % p = a ∧ n % q = a := by
  obtain ⟨ha,hp,hq,hpq,he,hpl,hql⟩ := hr
  have hFbound : a ≤ F*a := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a hF
  have hltp : a < p := by omega
  have hltq : a < q := by omega
  have hn : n = a+p*q := by
    obtain ⟨ha0,han⟩ := ha
    omega
  constructor
  · rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltp]
  · rw [hn, Nat.mul_comm p q, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hltq]

/-- No divisor exceeding the later offset can divide two translates
    at distinct offsets before n. This is arithmetic, not probabilistic. -/
theorem shared_factor_gap {n a b p : Nat}
    (hab : a < b) (hbn : b < n)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) (hbig : b < p) : False := by
  have hgap : (n-a)-(n-b) = b-a := by omega
  have hdiv : p ∣ b-a := by
    rw [← hgap]
    exact Nat.dvd_sub hpa hpb
  have hle := Nat.le_of_dvd (by omega : 0 < b-a) hdiv
  omega

/-- Different deep semiprime candidate rows form a prime-factor
    matching: the two rows cannot share *any* prime factor, even if
    the factors repeat within either row. Their common n is essential. -/
theorem pair_row_no_shared_factor {n F a b p q r s x : Nat}
    (ha : SemiPairRow n F a p q) (hb : SemiPairRow n F b r s)
    (hab : a < b) (hF : 1 ≤ F)
    (hxA : x = p ∨ x = q) (hxB : x = r ∨ x = s) : False := by
  obtain ⟨hsa,hpp,hqq,hpq,heA,hpa,hqa⟩ := ha
  obtain ⟨hsb,hrr,hss,hrs,heB,hrb,hsb'⟩ := hb
  have hdA : x ∣ n-a := by
    rw [heA]
    rcases hxA with he | he
    · rw [he]
      exact Nat.dvd_mul_right p q
    · rw [he]
      exact Nat.dvd_mul_left q p
  have hdB : x ∣ n-b := by
    rw [heB]
    rcases hxB with he | he
    · rw [he]
      exact Nat.dvd_mul_right r s
    · rw [he]
      exact Nat.dvd_mul_left s r
  have hfb : b ≤ F*b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right b hF
  have hxgt : b < x := by
    rcases hxB with he | he
    · rw [he]; omega
    · rw [he]; omega
  exact shared_factor_gap hab hsb.2 hdA hdB hxgt

/-- The integer-cleared reciprocal tariff of any genuine semiprime
    row. Each prime factor exceeds F*a. -/
theorem pair_integer_tariff {F a p q : Nat}
    (hpa : F*a < p) (hqa : F*a < q) :
    F*a*(p+q) ≤ 2*(p*q) := by
  have hp := Nat.mul_le_mul_left p (Nat.le_of_lt hqa)
  have hq := Nat.mul_le_mul_left q (Nat.le_of_lt hpa)
  calc
    F*a*(p+q) = (F*a)*p+(F*a)*q := Nat.mul_add _ _ _
    _ = p*(F*a)+q*(F*a) := by ac_rfl
    _ ≤ p*q+q*p := Nat.add_le_add hp hq
    _ = 2*(p*q) := by simp only [Nat.mul_comm q p, Nat.two_mul]

/-- Rational reciprocal transfer: a lower bound on p forces an upper
    bound on F/p in exactly the direction needed for the tariff. -/
theorem reciprocal_cross {F a p : Nat} (ha : 0 < a) (hp : 0 < p)
    (hFp : F*a ≤ p) :
    (F : Rat)*((1:Rat)/(p:Rat)) ≤ (1:Rat)/(a:Rat) := by
  have har : (0:Rat) < a := Rat.natCast_pos.mpr ha
  have hpr : (0:Rat) < p := Rat.natCast_pos.mpr hp
  have hdivp : (1:Rat)/(p:Rat)*(p:Rat) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt hpr)
  have hdiva : (1:Rat)/(a:Rat)*(a:Rat) = 1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt har)
  apply Rat.le_of_mul_le_mul_left (c := (a:Rat)*(p:Rat)) _
    (Rat.mul_pos har hpr)
  have hl : ((a:Rat)*(p:Rat))*((F:Rat)*((1:Rat)/(p:Rat))) = (F*a:Nat) := by
    calc
      _ = ((1:Rat)/(p:Rat)*(p:Rat))*((F:Rat)*(a:Rat)) := by
        grind [Rat.mul_comm, Rat.mul_assoc]
      _ = _ := by rw [hdivp]; simp [Rat.natCast_mul, Rat.mul_comm]
  have hr : ((a:Rat)*(p:Rat))*((1:Rat)/(a:Rat)) = (p:Rat) := by
    calc
      _ = ((1:Rat)/(a:Rat)*(a:Rat))*(p:Rat) := by
        grind [Rat.mul_comm, Rat.mul_assoc]
      _ = _ := by rw [hdiva]; simp
  rw [hl,hr]
  exact Rat.natCast_le_natCast.mpr hFp

/-- Each row's weighted factor mass is bounded by twice the owner cost. -/
theorem pair_reciprocal_tariff {F a p q : Nat}
    (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hFp : F*a ≤ p) (hFq : F*a ≤ q) :
    (F : Rat)*((1:Rat)/(p:Rat)+(1:Rat)/(q:Rat)) ≤
      (1:Rat)/(a:Rat)+(1:Rat)/(a:Rat) := by
  have h1 := reciprocal_cross ha hp hFp
  have h2 := reciprocal_cross ha hq hFq
  rw [Rat.mul_add]
  have h3 : (F:Rat)*((1:Rat)/(p:Rat)) + (F:Rat)*((1:Rat)/(q:Rat)) ≤
      (1:Rat)/(a:Rat) + (F:Rat)*((1:Rat)/(q:Rat)) :=
    (Rat.add_le_add_right).mpr h1
  have h4 : (1:Rat)/(a:Rat)+(F:Rat)*((1:Rat)/(q:Rat)) ≤
      (1:Rat)/(a:Rat) + (1:Rat)/(a:Rat) :=
    (Rat.add_le_add_left).mpr h2
  exact Rat.le_trans h3 h4

/-- Rows in the pair matching are tied to the actual same n and F.
    Neither an arbitrary assignment of prime labels nor a greedy
    convention switch is permitted by this structure. -/
structure ActualPairRow (n F : Nat) where
  a : Nat
  p : Nat
  q : Nat
  valid : SemiPairRow n F a p q

def pairPrimeMass (n F : Nat) (rows : List (ActualPairRow n F)) : Rat :=
  (rows.map fun row => (1:Rat)/(row.p:Rat)+(1:Rat)/(row.q:Rat)).sum

def pairOwnerCost (n F : Nat) (rows : List (ActualPairRow n F)) : Rat :=
  (rows.map fun row => (1:Rat)/(row.a:Rat)).sum

/-- The weighted pair-mass budget, with no asymptotic sieve input. -/
theorem pair_mass_cost_bound (n F : Nat) (rows : List (ActualPairRow n F)) :
    (F:Rat)*pairPrimeMass n F rows ≤ 2*pairOwnerCost n F rows := by
  induction rows with
  | nil => simp [pairPrimeMass,pairOwnerCost]
  | cons row rows ih =>
    obtain ⟨a,p,q,hrow⟩ := row
    obtain ⟨ha,hpp,hqq,hpq,he,hpa,hqa⟩ := hrow
    have hrowbound := pair_reciprocal_tariff ha.1
      (by omega : 0 < p) (by omega : 0 < q)
      (Nat.le_of_lt hpa) (Nat.le_of_lt hqa)
    simp only [pairPrimeMass,pairOwnerCost,List.map_cons,List.sum_cons] at *
    grind [Rat.mul_add, Rat.add_mul, Rat.add_assoc, Rat.add_comm]

/-- The geometry is sharp as a restriction: n=50, a=1, F=2 gives the
    genuinely deep composite translate 49=7*7 below the square threshold. -/
theorem composite_falsifier :
    StrictOffset 50 1 ∧ Deep 50 2 1 ∧
    ¬ PrimeDiv (50-1) ∧
    (2*1+1)*(2*1+1) < 50 := by
  refine ⟨⟨by decide,by decide⟩,?_,?_,by decide⟩
  · intro d hd hdiv
    apply Classical.byContradiction
    intro hbad
    have he : d = 2 := by omega
    subst d
    simp at hdiv
  · intro h
    have he := h.2 7 (by decide) (by decide : 7 ∣ 50-1)
    omega

#print axioms member_divides_product
#print axioms power_le_product
#print axioms deep_factor_capacity
#print axioms deep_no_two_factors
#print axioms deep_prime_or_unit
#print axioms deep_divisor_residue
#print axioms deep_pairwise_coprime
#print axioms deep_admissible_after_any_history
#print axioms deep_factor_exclusion
#print axioms composite_falsifier
#print axioms factor_nonprime
#print axioms deep_unit_prime_semiprime
#print axioms deep_composite_semiprime
#print axioms deep_composite_pair_row
#print axioms pair_row_offset_unique
#print axioms pair_row_residues
#print axioms shared_factor_gap
#print axioms pair_row_no_shared_factor
#print axioms pair_integer_tariff
#print axioms reciprocal_cross
#print axioms pair_reciprocal_tariff
#print axioms pair_mass_cost_bound
end Erdos460DeepGeometry
