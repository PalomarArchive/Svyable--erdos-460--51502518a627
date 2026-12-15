import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.PrimorialRigidity
open Erdos460.Acquisition

/-- Every strict anchored history contains offset 1. -/
theorem one_selected {n : Nat} (hn : 1 < n) : selected n 1 := by
  have hg := selected_greedy n
  apply (hg 1).mpr
  refine ⟨hn, ?_⟩
  intro b hb _
  have hb0 : b = 0 := by omega
  subst b
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro q hq hqnm hqn
  simp only [Nat.sub_zero] at hqn
  have hd := Nat.dvd_sub hqn hqnm
  have heq : n-(n-1)=1 := by omega
  rw [heq] at hd
  have hq1 := Nat.dvd_one.mp hd
  have hqgt : 1 < q := hq.1
  omega

/-- Coprimality with the anchored mark excludes every positive offset
whose value shares a prime factor with the endpoint. -/
theorem anchor_blocks {n a q : Nat} (ha : 0 < a)
    (hq : Prime q) (hqa : q ∣ a) (hqn : q ∣ n) : ¬ selected n a := by
  intro hs
  have hg := selected_greedy n
  have han : a < n := ((hg a).mp hs).1
  have h0 : selected n 0 := greedy_zero hg (by omega)
  have hc : Nat.Coprime (n-a) n := by
    simpa using greedy_pairwise hg hs h0 (by omega : a ≠ 0)
  have hqna : q ∣ n-a := Nat.dvd_sub hqn hqa
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqna hqn hc

/-- If all primes below P divide the endpoint, every composite (and
indeed every offset) strictly between 1 and P is anchor-blocked. -/
theorem small_blocked {n P : Nat}
    (hsmall : ∀ q, Prime q → q < P → q ∣ n)
    {a : Nat} (ha : 2 ≤ a) (hap : a < P) : ¬ selected n a := by
  obtain ⟨q,hq,hqa⟩ := prime_factor (by omega : 1 < a)
  have hqle : q ≤ a := Nat.le_of_dvd (by omega) hqa
  exact anchor_blocks (by omega) hq hqa (hsmall q hq (by omega))

/-- The first prime not dividing n cannot be blocked by the previously
selected offsets 0 and 1. This is an exact chronology lemma. -/
theorem first_missing_prime_selected {n p : Nat}
    (hp : Prime p) (hpn : p < n)
    (hsmall : ∀ q, Prime q → q < p → q ∣ n)
    (hnot : ¬ p ∣ n) : selected n p := by
  have hg := selected_greedy n
  apply (hg p).mpr
  refine ⟨hpn, ?_⟩
  intro b hb hSb
  apply (coprime_iff_no_common_prime (by omega : 0 < n-p)).mpr
  intro q hq hqnp hqnb
  have hb01 : b = 0 ∨ b = 1 := by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · by_cases h1 : b = 1
      · exact Or.inr h1
      · have h2 : 2 ≤ b := by omega
        exact False.elim (small_blocked hsmall h2 hb hSb)
  have hqgt : 1 < q := hq.1
  rcases hb01 with h0 | h1
  · subst b
    simp only [Nat.sub_zero] at hqnb
    have hd := Nat.dvd_sub hqnb hqnp
    have heq : n-(n-p)=p := by omega
    rw [heq] at hd
    have he : q = p := (hp.2 q hd).resolve_left (by omega)
    exact hnot (he ▸ hqnb)
  · subst b
    have hd := Nat.dvd_sub hqnb hqnp
    have heq : (n-1)-(n-p)=p-1 := by omega
    rw [heq] at hd
    have hqle : q ≤ p-1 := Nat.le_of_dvd (by omega) hd
    have hqn : q ∣ n := hsmall q hq (by omega)
    have hqp : q ∣ p := by
      have hz := Nat.dvd_sub hqn hqnp
      rwa [show n-(n-p)=p by omega] at hz
    have he : q = p := (hp.2 q hqp).resolve_left (by omega)
    omega

/-- One direction of primorial rigidity: a quiet strict prefix forces
every prime in that prefix to divide the endpoint. The induction is on
prime values, not on artificial blocker assignments. -/
theorem prefix_forces_primes {n D : Nat} (hDn : D < n)
    (hquiet : ∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) :
    ∀ p, Prime p → p ≤ D → p ∣ n := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp hpD
    by_cases hdiv : p ∣ n
    · exact hdiv
    · have hsmall : ∀ q, Prime q → q < p → q ∣ n := by
        intro q hq hqp
        exact ih q hqp hq (by omega)
      have hsel := first_missing_prime_selected hp (by omega) hsmall hdiv
      exact False.elim (hquiet p (by have := hp.1; omega) hpD hsel)

/-- The converse: every offset 2..D has a prime divisor <=D,
which the anchor already owns. -/
theorem primes_force_quiet {n D : Nat}
    (hall : ∀ p, Prime p → p ≤ D → p ∣ n) :
    ∀ a, 2 ≤ a → a ≤ D → ¬ selected n a := by
  intro a ha haD
  obtain ⟨q,hq,hqa⟩ := prime_factor (by omega : 1 < a)
  have hqD : q ≤ D :=
    Nat.le_trans (Nat.le_of_dvd (by omega : 0 < a) hqa) haD
  exact anchor_blocks (by omega) hq hqa (hall q hq hqD)

/-- A finite initial interval has no selected positive offsets after 1
if and only if the endpoint contains every prime through D. -/
theorem quiet_prefix_iff {n D : Nat} (hDn : D < n) :
    (∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) ↔
    (∀ p, Prime p → p ≤ D → p ∣ n) := by
  exact ⟨prefix_forces_primes hDn, primes_force_quiet⟩

/-- Pairwise coprimality of distinct primes, for the core-only Prime predicate. -/
private theorem primes_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0 < p)).mpr
  intro r hr hrp hrq
  have er : r = p := (hp.2 r hrp).resolve_left (by have := hr.1; omega)
  have eq : r = q := (hq.2 r hrq).resolve_left (by have := hr.1; omega)
  exact hne (er.symm.trans eq)

/-- Product of distinct prime divisors of one integer divides it. -/
private theorem product_prime_dvd (qs : List Nat) (k : Nat)
    (hp : ∀ q ∈ qs, Prime q) (hn : qs.Nodup) (hd : ∀ q ∈ qs, q ∣ k) :
    qs.prod ∣ k := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    have hq := hp q (by simp)
    have hr : ∀ r ∈ qs, q.Coprime r := by
      intro r h
      exact primes_coprime hq (hp r (by simp [h])) (by
        intro e
        exact hnot (e.symm ▸ h))
    have hc : q.Coprime qs.prod := by
      clear ih hnot hp hd hnd hn
      induction qs with
      | nil => simp
      | cons r rs ih =>
        rw [List.prod_cons]
        exact (hr r (by simp)).mul_right (ih (fun s hs => hr s (by simp [hs])))
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd (hd q (by simp))
      (ih (fun r h => hp r (by simp [h])) hnd
        (fun r h => hd r (by simp [h])))

/-- List of the primes at most D, using only the core prime predicate. -/
noncomputable def primeList (D : Nat) : List Nat := by
  classical
  exact (List.range (D+1)).filter (fun p => decide (Prime p))

noncomputable def primorial (D : Nat) : Nat := (primeList D).prod

private theorem mem_primeList {p D : Nat} :
    p ∈ primeList D ↔ Prime p ∧ p ≤ D := by
  classical
  simp [primeList, Nat.lt_succ_iff, and_comm]

private theorem primeList_nodup (D : Nat) : (primeList D).Nodup := by
  classical
  unfold primeList
  exact List.Pairwise.filter _ (show (List.range (D+1)).Nodup from List.nodup_range)

private theorem mem_dvd_product (q : Nat) :
    ∀ qs : List Nat, q ∈ qs → q ∣ qs.prod
  | [], h => by simp at h
  | r :: rs, h => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with h0 | htail
    · subst r
      exact ⟨rs.prod, rfl⟩
    · obtain ⟨k,hk⟩ := mem_dvd_product q rs htail
      refine ⟨r*k, ?_⟩
      rw [hk]
      simp only [Nat.mul_left_comm]

/-- Exact arithmetic form of the primorial modulus; no asymptotic
theorem or custom axiom enters this statement. -/
theorem primorial_dvd_iff {n D : Nat} :
    primorial D ∣ n ↔ ∀ p, Prime p → p ≤ D → p ∣ n := by
  constructor
  · intro hd p hp hpD
    have hm : p ∈ primeList D := mem_primeList.mpr ⟨hp,hpD⟩
    exact Nat.dvd_trans (mem_dvd_product p (primeList D) hm) hd
  · intro hall
    unfold primorial
    apply product_prime_dvd (primeList D) n
    · intro q hq
      exact (mem_primeList.mp hq).1
    · exact primeList_nodup D
    · intro q hq
      obtain ⟨hqprime,hqD⟩ := mem_primeList.mp hq
      exact hall q hqprime hqD

/-- Exact primorial rigidity in the strict, anchored greedy history. -/
theorem quiet_prefix_primorial_iff {n D : Nat} (hDn : D < n) :
    (∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) ↔ primorial D ∣ n := by
  rw [quiet_prefix_iff hDn, primorial_dvd_iff]

/-- The entire prefix support is exactly {1} iff the primorial divides n. -/
theorem exact_positive_prefix_iff {n D : Nat} (hDn : D < n) (hD : 1 ≤ D) :
    (∀ a, 1 ≤ a → a ≤ D → (selected n a ↔ a = 1)) ↔ primorial D ∣ n := by
  rw [← quiet_prefix_primorial_iff hDn]
  constructor
  · intro h a ha haD hs
    have he := (h a (by omega) haD).mp hs
    omega
  · intro h a ha haD
    constructor
    · intro hs
      by_cases h1 : a = 1
      · exact h1
      · exact False.elim (h a (by omega) haD hs)
    · intro ha1
      subst a
      exact one_selected (by omega)

/-- The first missing prime is exactly the first possible escape after 1. -/
theorem first_escape {n p : Nat} (hp : Prime p) (hpn : p < n)
    (hsmall : ∀ q, Prime q → q < p → q ∣ n) (hnot : ¬ p ∣ n) :
    selected n p ∧ ∀ a, 2 ≤ a → a < p → ¬ selected n a := by
  exact ⟨first_missing_prime_selected hp hpn hsmall hnot,
    fun _ ha hap => small_blocked hsmall ha hap⟩

/-- Suppressing a finite prefix forces the endpoint to have at least
the primorial's integer height. It does not bound the deep tail. -/
theorem quiet_prefix_height {n D : Nat} (hDn : D < n)
    (hquiet : ∀ a, 2 ≤ a → a ≤ D → ¬ selected n a) :
    primorial D ≤ n := by
  exact Nat.le_of_dvd (by omega : 0 < n)
    ((quiet_prefix_primorial_iff hDn).mp hquiet)

#print axioms one_selected
#print axioms anchor_blocks
#print axioms small_blocked
#print axioms first_missing_prime_selected
#print axioms prefix_forces_primes
#print axioms primes_force_quiet
#print axioms quiet_prefix_iff
#print axioms primorial_dvd_iff
#print axioms quiet_prefix_primorial_iff
#print axioms exact_positive_prefix_iff
#print axioms first_escape
#print axioms quiet_prefix_height

/-- Absolute offset gap; avoids signed arithmetic in the core-only model. -/
def gap (a b : Nat) : Nat := (a-b)+(b-a)

theorem gap_dvd_mark {n a c q : Nat} (ha : a < n) (hc : c < n)
    (hqa : q ∣ n-a) (hqg : q ∣ gap a c) : q ∣ n-c := by
  by_cases h : a ≤ c
  · have hg : gap a c = c-a := by unfold gap; omega
    rw [hg] at hqg
    have hd := Nat.dvd_sub hqa hqg
    rwa [show (n-a)-(c-a)=n-c by omega] at hd
  · have hg : gap a c = a-c := by unfold gap; omega
    rw [hg] at hqg
    have hd := Nat.dvd_add hqa hqg
    rwa [show n-a+(a-c)=n-c by omega] at hd

/-- A proposed blocker residue cannot contain two actual selections,
even when one of them occurs after the rejected offset. -/
theorem two_shadows_exclude {n a q b c : Nat} (ha : a < n)
    (hq : Prime q) (hb : selected n b) (hc : selected n c)
    (hne : b ≠ c) (hgb : q ∣ gap a b) (hgc : q ∣ gap a c) :
    ¬ q ∣ n-a := by
  intro hd
  have hg := selected_greedy n
  have hqb := gap_dvd_mark ha ((hg b).mp hb).1 hd hgb
  have hqc := gap_dvd_mark ha ((hg c).mp hc).1 hd hgc
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqb hqc
    (greedy_pairwise hg hb hc hne)

/-- A residue-compatible blocker, as inferred solely from the observed
prefix, with at most one selected offset in that residue class. -/
def ShadowCandidate (n D a q b : Nat) : Prop :=
  Prime q ∧ b < a ∧ selected n b ∧ q ∣ a-b ∧
  ∀ c, c ≤ D → selected n c → q ∣ gap a c → c = b

theorem rejection_has_blocker {n a : Nat} (ha : a < n)
    (hno : ¬ selected n a) :
    ∃ q b, Prime q ∧ b < a ∧ selected n b ∧ q ∣ n-a ∧ q ∣ n-b := by
  by_cases hex : ∃ q b, Prime q ∧ b < a ∧ selected n b ∧ q ∣ n-a ∧ q ∣ n-b
  · exact hex
  · exfalso
    apply hno
    apply (selected_greedy n a).mpr
    refine ⟨ha, ?_⟩
    intro b hb hs
    apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
    intro q hq hqa hqb
    exact hex ⟨q,b,hq,hb,hs,hqa,hqb⟩

/-- Exact backward reconstruction: rejection is equivalent to a
unique-shadow candidate whose residue is realized by the endpoint. -/
theorem rejection_iff_shadow {n D a : Nat} (ha : a < n) (_haD : a ≤ D) :
    ¬ selected n a ↔ ∃ q b, ShadowCandidate n D a q b ∧ q ∣ n-a := by
  constructor
  · intro hno
    obtain ⟨q,b,hq,hba,hb,hqa,hqb⟩ := rejection_has_blocker ha hno
    have hgap := Nat.dvd_sub hqb hqa
    rw [show (n-b)-(n-a)=a-b by omega] at hgap
    have hg : q ∣ gap a b := by
      rw [show gap a b = a-b by unfold gap; omega]
      exact hgap
    refine ⟨q,b,⟨hq,hba,hb,hgap,?_⟩,hqa⟩
    intro c _ hc hgc
    by_cases h : c=b
    · exact h
    · exact False.elim (two_shadows_exclude ha hq hb hc (Ne.symm h) hg hgc hqa)
  · rintro ⟨q,b,⟨hq,hba,hb,hgap,_⟩,hqa⟩ hs
    have hg := selected_greedy n
    have hgb : q ∣ gap a b := by
      rw [show gap a b = a-b by unfold gap; omega]
      exact hgap
    have hqb := gap_dvd_mark ha ((hg b).mp hb).1 hqa hgb
    exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqa hqb (((hg a).mp hs).2 b hba hb)

/-- A known anchor prime cannot label a positive actual owner. -/
theorem positive_owner_excludes_anchor {n b q : Nat}
    (hb : selected n b) (hbpos : 0 < b) (hq : Prime q)
    (hqb : q ∣ n-b) : ¬ q ∣ n := by
  intro hqn
  have hg := selected_greedy n
  have h0 := greedy_zero hg (by have := ((hg b).mp hb).1; omega)
  have hc : Nat.Coprime (n-b) n := by
    simpa using greedy_pairwise hg hb h0 (by omega : b ≠ 0)
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqb hqn hc

/-- After eliminating candidates at known anchor primes for positive
owners, a singleton remaining candidate forces its exact residue. -/
theorem singleton_shadow_residue {n D a p b : Nat} {known : List Nat}
    (ha : a < n) (haD : a ≤ D) (hno : ¬ selected n a)
    (hknown : ∀ q ∈ known, q ∣ n)
    (hunique : ∀ q c, ShadowCandidate n D a q c →
      (c=0 ∨ q ∉ known) → q=p ∧ c=b) :
    p ∣ n-a ∧ selected n b ∧ p ∣ n-b := by
  obtain ⟨q,c,hcand,hqa⟩ := (rejection_iff_shadow ha haD).mp hno
  obtain ⟨hq,hca,hc,hgap,hshadow⟩ := hcand
  have hg : q ∣ gap a c := by
    rw [show gap a c = a-c by unfold gap; omega]
    exact hgap
  have hqc := gap_dvd_mark ha ((selected_greedy n c).mp hc).1 hqa hg
  have hsurvive : c=0 ∨ q ∉ known := by
    by_cases h : c=0
    · exact Or.inl h
    · exact Or.inr (fun hm => positive_owner_excludes_anchor hc (by omega) hq hqc (hknown q hm))
  obtain ⟨he,hce⟩ := hunique q c ⟨hq,hca,hc,hgap,hshadow⟩ hsurvive
  subst q
  subst c
  exact ⟨hqa,hc,hqc⟩

/-- If the rejected offset has only one prime factor and every
possible positive blocker is eliminated, that prime is an anchor.
The offset need not be prime (prime powers are permitted). -/
theorem shadow_infers_anchor {n D a p : Nat} {known : List Nat}
    (ha : a < n) (haD : a ≤ D) (hno : ¬ selected n a)
    (hsupport : ∀ q, Prime q → q ∣ a → q = p)
    (hknown : ∀ q ∈ known, q ∣ n)
    (hmask : ∀ q b, ShadowCandidate n D a q b → 0 < b → q ∈ known) :
    p ∣ n := by
  obtain ⟨q,b,hcand,hqa⟩ := (rejection_iff_shadow ha haD).mp hno
  have hb0 : b=0 := by
    by_cases he : b=0
    · exact he
    · have hpos : 0 < b := by omega
      have hg : q ∣ gap a b := by
        rw [show gap a b = a-b by unfold gap; have := hcand.2.1; omega]
        exact hcand.2.2.2.1
      have hqb := gap_dvd_mark ha ((selected_greedy n b).mp hcand.2.2.1).1 hqa hg
      exact False.elim (positive_owner_excludes_anchor hcand.2.2.1 hpos hcand.1 hqb
        (hknown q (hmask q b hcand hpos)))
  subst b
  have hd : q ∣ a := by simpa using hcand.2.2.2.1
  have he := hsupport q hcand.1 hd
  subst q
  have hdiv := Nat.dvd_add hqa hd
  rwa [show n-a+a=n by omega] at hdiv

/-- Each trace step is certified from the same actual prefix and
previously inferred anchors, with no assumed endpoint factorization. -/
inductive AnchorTrace (n D : Nat) : List Nat → Prop
  | nil : AnchorTrace n D []
  | step {known : List Nat} {p a : Nat} :
      AnchorTrace n D known → Prime p → a < n → a ≤ D → ¬ selected n a →
      (∀ q, Prime q → q ∣ a → q = p) →
      (∀ q b, ShadowCandidate n D a q b → 0 < b → q ∈ known) →
      AnchorTrace n D (p::known)



theorem trace_sound {n D : Nat} {known : List Nat}
    (h : AnchorTrace n D known) :
    ∀ q ∈ known, Prime q ∧ q ∣ n := by
  induction h with
  | nil => simp
  | @step known p a ht hp ha haD hno hs hm ih =>
    have hd := shadow_infers_anchor ha haD hno hs (fun q hq => (ih q hq).2) hm
    intro q hq
    rcases List.mem_cons.mp hq with he | htail
    · subst q
      exact ⟨hp,hd⟩
    · exact ih q htail

/-- A sparse-prefix certificate yields an explicit CRT modulus and
endpoint height lower bound even if many offsets are selected. -/
theorem trace_modulus {n D : Nat} {known : List Nat}
    (h : AnchorTrace n D known) (hnodup : known.Nodup) :
    known.prod ∣ n :=
  product_prime_dvd known n (fun q hq => (trace_sound h q hq).1)
    hnodup (fun q hq => (trace_sound h q hq).2)

theorem trace_height {n D : Nat} {known : List Nat}
    (h : AnchorTrace n D known) (hnodup : known.Nodup) (hn : 0 < n) :
    known.prod ≤ n :=
  Nat.le_of_dvd hn (trace_modulus h hnodup)

#print axioms gap_dvd_mark
#print axioms two_shadows_exclude
#print axioms rejection_has_blocker
#print axioms rejection_iff_shadow
#print axioms positive_owner_excludes_anchor
#print axioms singleton_shadow_residue
#print axioms shadow_infers_anchor
#print axioms trace_sound
#print axioms trace_modulus
#print axioms trace_height

private theorem prime2 : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
  have h0 : d ≠ 0 := by intro h; subst d; simp at hd
  omega

private theorem prime3 : Prime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0 < 3) hd
  have h0 : d ≠ 0 := by intro h; subst d; simp at hd
  by_cases h : d=2
  · subst d; simp at hd
  · omega

private theorem prime7 : Prime 7 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hl := Nat.le_of_dvd (by decide : 0 < 7) hd
  have h0 : d ≠ 0 := by intro h; subst d; simp at hd
  have h : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

/-- One rejected offset at 2 certifies the first anchor. -/
theorem trace_seed_two {n D : Nat} (hn : 2<n) (hD : 2≤D)
    (hno : ¬ selected n 2) : AnchorTrace n D [2] := by
  apply AnchorTrace.step (known:=[]) (p:=2) (a:=2) AnchorTrace.nil prime2 hn hD hno
  · intro q hq hd
    exact (prime2.2 q hd).resolve_left (by have := hq.1; omega)
  · intro q b hc hb
    obtain ⟨hq,hba,_,hd,_⟩ := hc
    have hqle := Nat.le_of_dvd (by omega : 0<2-b) hd
    have := hq.1
    omega

private theorem mask_seven {n : Nat} (hn : 13<n) (h2 : 2∣n)
    (h13 : selected n 13) :
    ∀ q b, ShadowCandidate n 13 7 q b → 0 < b → q ∈ [2] := by
  intro q b hc hb
  obtain ⟨hq,hba,hbs,hgap,hunique⟩ := hc
  have hqle := Nat.le_of_dvd (by omega : 0<7-b) hgap
  have hqmin := hq.1
  have hcases : q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 := by omega
  rcases hcases with h|h|h|h|h
  · subst q; simp
  · subst q
    have h1 := hunique 1 (by decide) (one_selected (by omega)) (by decide)
    have h13' := hunique 13 (by decide) h13 (by decide)
    omega
  · subst q
    have hh := hq.2 2 (by decide)
    omega
  · subst q
    have hb2 : b=2 := by omega
    subst b
    exact False.elim (anchor_blocks (by decide) prime2 (by decide : 2∣2) h2 hbs)
  · subst q
    have hh := hq.2 2 (by decide)
    omega

/-- A two-rejection sparse prefix with a later shadow forces 14|n,
without supplying either prime factor of n as input. -/
theorem trace_two_seven {n : Nat} (hn : 13<n)
    (h2 : ¬ selected n 2) (h7 : ¬ selected n 7)
    (h13 : selected n 13) : AnchorTrace n 13 [7,2] := by
  have ht : AnchorTrace n 13 [2] := trace_seed_two (by omega) (by decide) h2
  have hd : 2∣n := (trace_sound ht 2 (by simp)).2
  apply AnchorTrace.step ht prime7 (a:=7) (by omega) (by decide) h7
  · intro q hq hdiv
    exact (prime7.2 q hdiv).resolve_left (by have := hq.1; omega)
  · exact mask_seven hn hd h13

theorem sparse_prefix_fourteen_dvd {n : Nat} (hn : 13<n)
    (h2 : ¬ selected n 2) (h7 : ¬ selected n 7)
    (h13 : selected n 13) : 14∣n := by
  have ht := trace_two_seven hn h2 h7 h13
  exact trace_modulus ht (by decide)

private theorem n14_last : selected 14 13 :=
  (greedy_iff_fresh (selected_greedy 14) 13).mpr (unit_mark_selected (by decide : 0<14))

private theorem n14_reject_seven : ¬ selected 14 7 :=
  anchor_blocks (by decide) prime7 (by decide) (by decide)

/-- A genuine endpoint shows why later selected offsets, not just the
earliest-owner chronology, matter. At cutoff 7, the label 3 / owner 1
survives the geometric candidate test; at cutoff 13 it does not. -/
theorem n14_late_shadow_control :
    ShadowCandidate 14 7 7 3 1 ∧ ¬ ShadowCandidate 14 13 7 3 1 := by
  constructor
  · refine ⟨prime3,by decide,one_selected (by decide),by decide,?_⟩
    intro c hcd hcs hgc
    have hh : c=1 ∨ c=4 ∨ c=7 := by unfold gap at hgc; omega
    rcases hh with h|h|h
    · exact h
    · subst c
      exact False.elim (anchor_blocks (by decide) prime2 (by decide : 2∣4)
        (by decide : 2∣14) hcs)
    · subst c
      exact False.elim (n14_reject_seven hcs)
  · intro hc
    have he := hc.2.2.2.2 13 (by decide) n14_last (by decide)
    omega

theorem n14_trace_control : AnchorTrace 14 13 [7,2] :=
  trace_two_seven (by decide)
    (anchor_blocks (by decide) prime2 (by decide) (by decide))
    n14_reject_seven n14_last

#print axioms trace_seed_two
#print axioms trace_two_seven
#print axioms sparse_prefix_fourteen_dvd
#print axioms n14_late_shadow_control
#print axioms n14_trace_control

/-- Dropping the later selected shadow is not valid: the actual
n=16 history rejects both 2 and 7 without 14 dividing the endpoint. -/
theorem n16_missing_shadow_falsifier :
    ¬ selected 16 2 ∧ ¬ selected 16 7 ∧ ¬ selected 16 13 ∧ ¬ 14∣16 := by
  have h1 : selected 16 1 := one_selected (by decide)
  have no3 (a : Nat) (ha : 1<a) (hd : 3∣16-a) : ¬ selected 16 a := by
    intro hs
    exact Nat.not_coprime_of_dvd_of_dvd prime3.1 hd (by decide : 3∣16-1)
      (((selected_greedy 16 a).mp hs).2 1 ha h1)
  exact ⟨anchor_blocks (by decide) prime2 (by decide) (by decide),
    no3 7 (by decide) (by decide), no3 13 (by decide) (by decide), by decide⟩

#print axioms n16_missing_shadow_falsifier

end Erdos460.PrimorialRigidity
