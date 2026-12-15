import Init

set_option autoImplicit false
namespace Erdos460PrimeWindow

/-- An independent divisor-based primality predicate. -/
def PrimeDiv (p : Nat) : Prop :=
  1 < p ∧ ∀ d, 1 < d → d ∣ p → d = p

/-- Exact anchored greedy schedule, with offset zero selected.
    Pairwise prime exclusion enforces acceptance constraints;
    the rejection witness enforces greedy maximality in scan order. -/
def Schedule (n : Nat) (S : Nat → Prop) : Prop :=
  S 0 ∧
  (∀ a, S a → a < n) ∧
  (∀ a b p, S a → S b → 1 < p → p ∣ n-a → p ∣ n-b → a=b) ∧
  (∀ d, 0 < d → d < n → ¬S d →
    ∃ b p, S b ∧ b < d ∧ 1 < p ∧ p ∣ n-d ∧ p ∣ n-b)

/-- The literal anchored greedy scan as a well-founded relation:
    offset zero is included and every later offset tests all earlier
    selected translates, with the *strict* d<n endpoint. -/
def Run (n d : Nat) : Prop :=
  d < n ∧ (d = 0 ∨ ¬∃ b, ∃ _h : b < d,
    Run n b ∧ ∃ p, 1 < p ∧ p ∣ n-d ∧ p ∣ n-b)
termination_by d

/-- The literal recursive run satisfies both sides of the greedy rule,
    including the requirement that each rejection have a real owner. -/
theorem run_schedule (n : Nat) (hn : 0 < n) :
    Schedule n (Run n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Run]; exact ⟨hn,Or.inl rfl⟩
  · intro a ha
    rw [Run] at ha
    exact ha.1
  · intro a b p ha hb hp hpa hpb
    rcases Nat.lt_trichotomy a b with hab | he | hab
    · have hb' := hb
      rw [Run] at hb'
      rcases hb'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨a,hab,ha,p,hp,hpb,hpa⟩)
    · exact he
    · have ha' := ha
      rw [Run] at ha'
      rcases ha'.2 with hz | hno
      · omega
      · exact False.elim (hno ⟨b,hab,hb,p,hp,hpa,hpb⟩)
  · intro d hd hdn hnot
    apply Classical.byContradiction
    intro hnone
    apply hnot
    rw [Run]
    refine ⟨hdn,Or.inr ?_⟩
    intro ⟨b,hbd,hb,p,hp,hpd,hpb⟩
    exact hnone ⟨b,p,hb,hbd,hp,hpd,hpb⟩

/-- The integer one has no nonunit divisor. -/
theorem not_divides_one {p : Nat} (hp : 1 < p) : ¬p ∣ 1 := by
  intro h
  have he := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

/-- The first positive offset is forced in every anchored history. -/
theorem one_selected {n : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hn : 1 < n) : S 1 := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨b,p,hb,hb1,hp,hpd,hpb⟩ := hs.2.2.2 1 (by omega) hn hno
  have he : b=0 := by omega
  subst b
  have hdiv : p ∣ n-(n-1) := Nat.dvd_sub hpb hpd
  have hval : n-(n-1) = 1 := by omega
  rw [hval] at hdiv
  exact not_divides_one hp hdiv

/-- A prime divisor exists for every positive nonunit. -/
theorem prime_factor : ∀ m : Nat, 1 < m →
    ∃ p, PrimeDiv p ∧ p ∣ m := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hpr : PrimeDiv m
    · exact ⟨m,hpr,Nat.dvd_refl m⟩
    · have hproper : ∃ d, 1 < d ∧ d ∣ m ∧ d < m := by
        apply Classical.byContradiction
        intro hno
        apply hpr
        refine ⟨hm, ?_⟩
        intro d hd hdm
        by_cases he : d=m
        · exact he
        · have hle := Nat.le_of_dvd (by omega : 0 < m) hdm
          exact False.elim (hno ⟨d,hd,hdm,by omega⟩)
      obtain ⟨d,hd,hdm,hdlt⟩ := hproper
      obtain ⟨p,hp,hpd⟩ := ih d hdlt hd
      exact ⟨p,hp,Nat.dvd_trans hpd hdm⟩

/-- A nonunit divisor of the offset cannot be among the primes
    preloaded into the anchor (the argument uses actual greedy ownership). -/
theorem selected_no_anchor_divisor {n a d : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (ha : S a) (ha0 : 0 < a)
    (hd : 1 < d) (hda : d ∣ a) (hdn : d ∣ n) : False := by
  have hdna : d ∣ n-a := Nat.dvd_sub hdn hda
  have he := hs.2.2.1 0 a d hs.1 ha hd hdn hdna
  omega

/-- A selected positive offset cannot lie in [2,Y] when every
    prime up to Y divides the anchor. -/
theorem selected_above_prefix {n a Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (ha : S a) (ha2 : 1 < a) : Y < a := by
  apply Classical.byContradiction
  intro hnot
  have haY : a ≤ Y := by omega
  obtain ⟨p,hp,hpa⟩ := prime_factor a ha2
  have hpY : p ≤ Y :=
    Nat.le_trans (Nat.le_of_dvd (by omega : 0 < a) hpa) haY
  exact selected_no_anchor_divisor hs ha (by omega) hp.1 hpa (hprim p hp hpY)

/-- A selected positive offset is odd when 2 divides the anchor. -/
theorem selected_odd {n a : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (h2n : 2 ∣ n)
    (ha : S a) (ha0 : 0 < a) : a % 2 = 1 := by
  by_cases he : a % 2=0
  · have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero he
    exact False.elim (selected_no_anchor_divisor hs ha ha0 (by decide) hda h2n)
  · have hm := Nat.mod_lt a (by decide : 0 < 2)
    omega

/-- Every prime greater than the prime-loaded prefix Y>=2 is odd. -/
theorem large_prime_odd {Y p : Nat}
    (hY : 2 ≤ Y) (hp : PrimeDiv p) (hpy : Y < p) : p % 2 = 1 := by
  by_cases he : p % 2=0
  · have h2div : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
    have hp2 := hp.2 2 (by decide) h2div
    omega
  · have hm := Nat.mod_lt p (by decide : 0 < 2)
    omega

/-- An odd divisor >Y cannot divide a positive even difference <2Y.
    This is the geometric fact that prohibits a second positive owner. -/
theorem odd_divisor_even_short {Y p d : Nat}
    (hpY : Y < p) (hpo : p % 2 = 1)
    (hd0 : 0 < d) (hde : d % 2 = 0)
    (hdY : d < 2*Y) (hpd : p ∣ d) : False := by
  obtain ⟨k,hk⟩ := hpd
  have hkpos : 0 < k := by
    by_cases hz : k=0
    · subst k
      simp at hk
      omega
    · omega
  have hklt : k < 2 := by
    apply Classical.byContradiction
    intro hnot
    have hlow := Nat.mul_le_mul_left p (by omega : 2 ≤ k)
    omega
  have hkone : k=1 := by omega
  subst k
  simp only [Nat.mul_one] at hk
  omega

/-- Odd prime divisors of an even difference at most 3Y must occupy
    exactly the double stride, not a freely assignable CRT class. -/
theorem odd_divisor_double_stride {Y p d : Nat}
    (hpY : Y < p) (hpo : p % 2 = 1)
    (hd0 : 0 < d) (hde : d % 2 = 0)
    (hdY : d < 3*Y) (hpd : p ∣ d) : d = 2*p := by
  obtain ⟨k,hk⟩ := hpd
  have hkpos : 0 < k := by
    by_cases hz : k=0
    · subst k
      simp at hk
      omega
    · omega
  have hklt : k < 3 := by
    apply Classical.byContradiction
    intro hnot
    have hlow := Nat.mul_le_mul_left p (by omega : 3 ≤ k)
    omega
  have hkone_or_two : k=1 ∨ k=2 := by omega
  rcases hkone_or_two with he | he
  · subst k
    simp only [Nat.mul_one] at hk
    omega
  · subst k
    omega

/-- An earlier prime witness for a prime offset q not dividing n
    cannot be among the anchor primes <=Y. -/
theorem witness_above_prefix {n q p Y : Nat}
    (hprim : ∀ r, PrimeDiv r → r ≤ Y → r ∣ n)
    (hq : PrimeDiv q) (_hqY : Y < q) (hqn : q ≤ n)
    (hnq : ¬q ∣ n)
    (hp : PrimeDiv p) (hpd : p ∣ n-q) : Y < p := by
  apply Classical.byContradiction
  intro hnot
  have hpY : p ≤ Y := by omega
  have hpn := hprim p hp hpY
  have hpq : p ∣ q := by
    have hh := Nat.dvd_sub hpn hpd
    rw [Nat.sub_sub_self hqn] at hh
    exact hh
  have he := hq.2 p hp.1 hpq
  exact hnq (he ▸ hpn)

/-- No selected owner b>=2 can reject a prime offset q<=3Y
    if the anchor contains all primes <=Y and q does not divide n.
    The proof uses the *actual earlier selected b*, parity, and one
    common integer n; no free blocker-label assignment is permitted. -/
theorem no_late_owner_in_prime_window {n Y q b d : Nat}
    {S : Nat → Prop} (hs : Schedule n S)
    (hY : 2 ≤ Y) (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) (hnq : ¬q ∣ n)
    (hb : S b) (hb2 : 1 < b) (hbq : b < q)
    (hd : 1 < d) (hdnq : d ∣ n-q) (hdnb : d ∣ n-b) : False := by
  obtain ⟨r,hr,hrd⟩ := prime_factor d hd
  have hrnq : r ∣ n-q := Nat.dvd_trans hrd hdnq
  have hrnb : r ∣ n-b := Nat.dvd_trans hrd hdnb
  have hrY := witness_above_prefix hprim hq hqY
    (Nat.le_of_lt hqn) hnq hr hrnq
  have h2n : 2 ∣ n := hprim 2 ⟨by decide,by
    intro x hx hxd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hxd
    omega⟩ (by omega)
  have hbY := selected_above_prefix hs hprim hb hb2
  have hbo := selected_odd hs h2n hb (by omega)
  have hqo := large_prime_odd hY hq hqY
  have hro := large_prime_odd hY hr hrY
  have hgap : (n-b)-(n-q) = q-b := by omega
  have hdiv : r ∣ q-b := by
    rw [←hgap]
    exact Nat.dvd_sub hrnb hrnq
  have heven : (q-b)%2 = 0 := by omega
  have hsmall : q-b < 2*Y := by omega
  exact odd_divisor_even_short hrY hro (by omega) heven hsmall hdiv

/-- The sole surviving positive owner in the short prime window is 1.
    Its prime factor must be at the doubled stride q=2p+1. -/
theorem short_prime_rejection_necessary {n Y q : Nat}
    {S : Nat → Prop} (hs : Schedule n S)
    (hY : 2 ≤ Y) (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) (hnq : ¬q ∣ n) (hnot : ¬S q) :
    ∃ p, PrimeDiv p ∧ Y < p ∧ p ∣ n-1 ∧ q = 2*p+1 := by
  obtain ⟨b,d,hb,hbq,hd,hdb,hdb'⟩ :=
    hs.2.2.2 q (by omega) hqn hnot
  obtain ⟨p,hp,hpd⟩ := prime_factor d hd
  have hpnq : p ∣ n-q := Nat.dvd_trans hpd hdb
  have hpnb : p ∣ n-b := Nat.dvd_trans hpd hdb'
  have hpY := witness_above_prefix hprim hq hqY
    (Nat.le_of_lt hqn) hnq hp hpnq
  by_cases hbzero : b = 0
  · subst b
    have hpn : p ∣ n := by simpa using hpnb
    have hpq : p ∣ q := by
      have hh := Nat.dvd_sub hpn hpnq
      rw [Nat.sub_sub_self (Nat.le_of_lt hqn)] at hh
      exact hh
    have hpe := hq.2 p hp.1 hpq
    exact False.elim (hnq (hpe ▸ hpn))
  by_cases hbone : b = 1
  · subst b
    have hpdiff : p ∣ q-1 := by
      have hh := Nat.dvd_sub hpnb hpnq
      have he : (n-1)-(n-q) = q-1 := by omega
      rw [he] at hh
      exact hh
    have hpodd := large_prime_odd hY hp hpY
    have hqodd := large_prime_odd hY hq hqY
    have hdeven : (q-1)%2=0 := by omega
    have hdouble := odd_divisor_double_stride hpY hpodd
      (by omega : 0 < q-1) hdeven (by omega : q-1 < 3*Y) hpdiff
    exact ⟨p,hp,hpY,hpnb,by omega⟩
  · have hb2 : 1 < b := by omega
    exact False.elim (no_late_owner_in_prime_window hs hY hprim
      hq hqY hq3 hqn hnq hb hb2 hbq hd hdb hdb')

/-- A real positive owner at offset one blocks every later offset
    2p+1 when p divides its translated mark n-1. -/
theorem one_claims_double_strides {n q p : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hqn : q < n) (hp : 1 < p)
    (hpn1 : p ∣ n-1) (he : q=2*p+1) : ¬S q := by
  intro hsq
  have hs1 := one_selected hs (by omega : 1 < n)
  have hpdiff : p ∣ q-1 := by
    rw [he]
    have hv : (2*p+1)-1= p*2 := by omega
    rw [hv]
    exact Nat.dvd_mul_right p 2
  have hpnq : p ∣ n-q := by
    have hh := Nat.dvd_sub hpn1 hpdiff
    have hv : (n-1)-(q-1) = n-q := by omega
    rw [hv] at hh
    exact hh
  have heq := hs.2.2.1 1 q p hs1 hsq hp hpn1 hpnq
  omega

/-- CLEAN-ROOM WINDOW CLASSIFICATION: all history beyond owner 1
    disappears for prime offsets q in (Y,3Y]. The only exception to
    selection for q∤n is the genuine Sophie-Germain shape 2p+1
    whose p is claimed by offset 1. -/
theorem prime_window_iff {n Y q : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2 ≤ Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) :
    S q ↔ (¬q ∣ n) ∧
      ¬∃ p, PrimeDiv p ∧ Y < p ∧ p ∣ n-1 ∧ q = 2*p+1 := by
  constructor
  · intro hsq
    have hnq : ¬q ∣ n := by
      intro hdiv
      have hd : q ∣ n-q := Nat.dvd_sub hdiv (Nat.dvd_refl q)
      have he := hs.2.2.1 0 q q hs.1 hsq hq.1 hdiv hd
      omega
    refine ⟨hnq,?_⟩
    intro ⟨p,hp,hpY,hpdiv,he⟩
    exact (one_claims_double_strides hs hqn hp.1 hpdiv he) hsq
  · intro ⟨hnq,hno⟩
    apply Classical.byContradiction
    intro hnot
    exact hno (short_prime_rejection_necessary hs hY hprim hq
      hqY hq3 hqn hnq hnot)

/-- No conditional history hypothesis remains: this is the exact
    anchored greedy recurrence, interpreted at one integer n. -/
theorem canonical_prime_window_iff {n Y q : Nat}
    (hn : 0 < n) (hY : 2 ≤ Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq3 : q ≤ 3*Y)
    (hqn : q < n) :
    Run n q ↔ (¬q ∣ n) ∧
      ¬∃ p, PrimeDiv p ∧ Y < p ∧ p ∣ n-1 ∧ q = 2*p+1 :=
  prime_window_iff (run_schedule n hn) hY hprim hq hqY hq3 hqn

/-- A genuine, not a synthetic prime-label, witness: one selected
    offset at n=5,771,315,550 blocks two distinct prime offsets in
    (20,60] through 23 and 29 dividing n-1. -/
theorem crt_two_prime_offsets_rejected :
    ¬ Run 5771315550 47 ∧ ¬ Run 5771315550 59 := by
  have hs := run_schedule 5771315550 (by decide : 0 < 5771315550)
  constructor
  · exact one_claims_double_strides hs (by decide : 47 < 5771315550)
      (by decide : 1 < 23) (by decide : 23 ∣ 5771315550-1)
      (by decide : 47 = 2*23+1)
  · exact one_claims_double_strides hs (by decide : 59 < 5771315550)
      (by decide : 1 < 29) (by decide : 29 ∣ 5771315550-1)
      (by decide : 59 = 2*29+1)

/-- A whole initial interval of primes, not just the first missing
    prime, is forced whenever the anchor contains every prime <=Y.
    Any exceptional q=2p+1 with p>Y lies strictly beyond 2Y+1. -/
theorem first_prime_window_forced {n Y q : Nat}
    (hn : 0 < n) (hY : 2 ≤ Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y < q) (hq2 : q ≤ 2*Y+1)
    (hqn : q < n) (hnq : ¬q ∣ n) : Run n q := by
  apply (canonical_prime_window_iff hn hY hprim hq hqY
    (by omega : q ≤ 3*Y) hqn).mpr
  refine ⟨hnq,?_⟩
  intro ⟨p,hp,hpY,hdiv,he⟩
  omega

#print axioms first_prime_window_forced

/-- A concrete anchor divisible by every integer from 2 through 10. -/
theorem all_small_divide_2520 :
    ∀ p, PrimeDiv p → p ≤ 10 → p ∣ 2520 := by
  intro p hp hle
  have hlo : 1 < p := hp.1
  have hcases : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨
      p=7 ∨ p=8 ∨ p=9 ∨ p=10 := by omega
  rcases hcases with h|h|h|h|h|h|h|h|h
  all_goals subst p
  all_goals decide

theorem prime_11 : PrimeDiv 11 := by
  refine ⟨by decide,?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 11) hdiv
  have hcases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
  rcases hcases with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  all_goals subst d
  all_goals first | exact rfl | omega

theorem prime_37 : PrimeDiv 37 := by
  refine ⟨by decide,?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 37) hdiv
  have hcases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 ∨ d=26 ∨ d=27 ∨ d=28 ∨ d=29 ∨ d=30 ∨ d=31 ∨ d=32 ∨ d=33 ∨ d=34 ∨ d=35 ∨ d=36 ∨ d=37 := by omega
  rcases hcases with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37
  all_goals subst d
  all_goals first | exact rfl | omega

/-- The least first prime offset beyond Y=10 is genuinely selected
    by the literal recursive anchored scan at n=2520. -/
theorem run_2520_11_selected : Run 2520 11 := by
  apply (canonical_prime_window_iff (by decide : 0 < 2520)
    (by decide : 2 ≤ 10) all_small_divide_2520
    prime_11 (by decide : 10 < 11)
    (by decide : 11 ≤ 3*10) (by decide : 11 < 2520)).mpr
  constructor
  · decide
  · intro ⟨p,hp,hpY,hdiv,he⟩
    omega

/-- The 3Y window is sharp: the actual *selected owner b=11* rejects
    the prime offset q=37>3Y at n=2520 using p=13.
    It is not blocked by owner 1, and q does not divide n. -/
theorem fourY_extension_falsifier :
    PrimeDiv 37 ∧ 3*10 < 37 ∧ 37 ≤ 4*10 ∧
    ¬ (37 ∣ 2520) ∧
    (¬∃ p, PrimeDiv p ∧ 10 < p ∧ p ∣ 2520-1 ∧ 37=2*p+1) ∧
    Run 2520 11 ∧ ¬ Run 2520 37 := by
  refine ⟨prime_37,by decide,by decide,by decide,?_,run_2520_11_selected,?_⟩
  · intro ⟨p,hp,hpY,hdiv,he⟩
    have hp18 : p = 18 := by omega
    subst p
    have hnot : ¬ (18 ∣ 2520-1) := by decide
    exact hnot hdiv
  · intro h37
    have hs := run_schedule 2520 (by decide : 0 < 2520)
    have he := hs.2.2.1 11 37 13 run_2520_11_selected h37
      (by decide : 1 < 13)
      (by decide : 13 ∣ 2520-11)
      (by decide : 13 ∣ 2520-37)
    omega

#print axioms all_small_divide_2520
#print axioms prime_11
#print axioms prime_37
#print axioms run_2520_11_selected
#print axioms fourY_extension_falsifier

#print axioms run_schedule
#print axioms canonical_prime_window_iff
#print axioms crt_two_prime_offsets_rejected

#print axioms no_late_owner_in_prime_window
#print axioms short_prime_rejection_necessary
#print axioms one_claims_double_strides
#print axioms prime_window_iff

#print axioms one_selected
#print axioms prime_factor
#print axioms selected_above_prefix
#print axioms selected_odd
#print axioms large_prime_odd
#print axioms odd_divisor_even_short
#print axioms odd_divisor_double_stride
#print axioms witness_above_prefix


/-- Any composite nonunit has two nonunit factors. -/
theorem factor_nonprime {m : Nat} (hm : 1 < m)
    (hnot : ¬ PrimeDiv m) :
    ∃ u v, 1 < u ∧ 1 < v ∧ m = u*v := by
  have hproper : ∃ u, 1 < u ∧ u ∣ m ∧ u < m := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    refine ⟨hm,?_⟩
    intro u hu hud
    by_cases he : u=m
    · exact he
    · have hle := Nat.le_of_dvd (by omega : 0<m) hud
      exact False.elim (hnone ⟨u,hu,hud,by omega⟩)
  obtain ⟨u,hu,hud,hult⟩ := hproper
  obtain ⟨v,he⟩ := hud
  refine ⟨u,v,hu,?_,he⟩
  by_cases hv : v=0
  · rw [hv] at he
    simp at he
    omega
  by_cases hv : v=1
  · rw [hv] at he
    simp at he
    omega
  · omega

/-- The anchor forces every nonunit factor of a positive selected
    offset to exceed the complete prime-loaded cutoff Y. -/
theorem selected_factor_above_Y {n Y b u : Nat} {S : Nat → Prop}
    (hs : Schedule n S)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hb : S b) (hb0 : 0<b) (hu : 1<u) (hub : u ∣ b) : Y<u := by
  obtain ⟨p,hp,hpu⟩ := prime_factor u hu
  have hpdivb : p ∣ b := Nat.dvd_trans hpu hub
  by_cases hpy : p ≤ Y
  · exact False.elim (selected_no_anchor_divisor hs hb hb0 hp.1 hpdivb
      (hprim p hp hpy))
  · have hple := Nat.le_of_dvd (by omega : 0<u) hpu
    omega

/-- No selected offset 2≤b≤3Y can be composite, since two
    nonunit factors each exceed Y and their product would exceed 3Y.
    Thus the first-window prime classification applies to *every*
    possible later positive owner, not merely to chosen prime owners. -/
theorem short_selected_prime {n Y b : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2≤Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hb : S b) (hb2 : 1<b) (hb3 : b<3*Y) : PrimeDiv b := by
  apply Classical.byContradiction
  intro hcomp
  obtain ⟨u,v,hu,hv,he⟩ := factor_nonprime hb2 hcomp
  have huY := selected_factor_above_Y hs hprim hb (by omega) hu
    (by rw [he]; exact Nat.dvd_mul_right u v)
  have hvY := selected_factor_above_Y hs hprim hb (by omega) hv
    (by rw [he]; exact Nat.dvd_mul_left v u)
  have hu3 : 3 ≤ u := by omega
  have hv1 : Y+1 ≤ v := by omega
  have hmul := Nat.mul_le_mul hu3 hv1
  rw [he] at hb3
  omega

/-- Beyond the first window, the parity of actual selected offsets
    leaves exactly the double stride for every positive owner b≥2.
    This is sharp over (Y,5Y]: q-b<4Y<4p. -/
theorem odd_divisor_double_lt_four {Y p d : Nat}
    (hpY : Y<p) (hpo : p%2=1)
    (hd0 : 0<d) (hde : d%2=0) (hdY : d<4*Y)
    (hpd : p∣d) : d=2*p := by
  obtain ⟨k,hk⟩ := hpd
  have hkpos : 0<k := by
    by_cases hz : k=0
    · subst k; simp at hk; omega
    · omega
  have hklt : k<4 := by
    apply Classical.byContradiction
    intro hnot
    have hlow := Nat.mul_le_mul_left p (by omega : 4≤k)
    omega
  have hc : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hc with hz | hz | hz
  · subst k; simp only [Nat.mul_one] at hk; omega
  · subst k; omega
  · subst k; omega

/-- Owner 1 has an additional *fourfold* stride in the 5Y window:
    positive even multiples of an odd p>Y below 5Y are 2p or 4p. -/
theorem odd_divisor_two_or_four_lt_five {Y p d : Nat}
    (hpY : Y<p) (hpo : p%2=1)
    (hd0 : 0<d) (hde : d%2=0) (hdY : d<5*Y)
    (hpd : p∣d) : d=2*p ∨ d=4*p := by
  obtain ⟨k,hk⟩ := hpd
  have hkpos : 0<k := by
    by_cases hz : k=0
    · subst k; simp at hk; omega
    · omega
  have hklt : k<5 := by
    apply Classical.byContradiction
    intro hnot
    have hlow := Nat.mul_le_mul_left p (by omega : 5≤k)
    omega
  have hc : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases hc with hz | hz | hz | hz
  · subst k; simp only [Nat.mul_one] at hk; omega
  · subst k; exact Or.inl (by omega)
  · subst k; omega
  · subst k; exact Or.inr (by omega)

/-- Any real selected owner at b kills later q whenever a prime
    dividing n-b divides the *actual* offset gap q-b. -/
theorem selected_owner_blocks_gap {n q b p : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hb : S b) (hbq : b<q) (hqn : q<n)
    (hp : 1<p) (hpb : p∣n-b) (hgap : p∣q-b) : ¬ S q := by
  intro hsq
  have hsub : (n-b)-(q-b)=n-q := by omega
  have hpq : p∣n-q := by
    rw [←hsub]
    exact Nat.dvd_sub hpb hgap
  have he := hs.2.2.1 b q p hb hsq hp hpb hpq
  omega

/-- The early first-window selection certificate requires NO Run predicate. -/
def EarlyCertificate (n Y b : Nat) : Prop :=
  PrimeDiv b ∧ Y<b ∧ b<3*Y ∧ b<n ∧ ¬b∣n ∧
    ¬∃ r, PrimeDiv r ∧ Y<r ∧ r∣n-1 ∧ b=2*r+1

/-- An exact late owner is a *prime* already decided by the initial
    window. Thus this predicate contains no independent owner choices. -/
def LateDoubleHit (n Y q : Nat) : Prop :=
  ∃ b p, EarlyCertificate n Y b ∧ PrimeDiv p ∧ Y<p ∧
    p∣n-b ∧ q=b+2*p

/-- An owner-1 hit may use either 2p or 4p before q reaches 5Y. -/
def OneHitFive (n Y q : Nat) : Prop :=
  ∃ p, PrimeDiv p ∧ Y<p ∧ p∣n-1 ∧
    (q=2*p+1 ∨ q=4*p+1)

/-- Completeness of the previously certified prime window extends to
    every possible later b satisfying EarlyCertificate. -/
theorem early_certificate_iff {n Y b : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2≤Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hbY : Y<b) (hb3 : b<3*Y) (hbn : b<n)
    (hbp : PrimeDiv b) :
    EarlyCertificate n Y b ↔ S b := by
  change (PrimeDiv b ∧ Y<b ∧ b<3*Y ∧ b<n ∧ ¬b∣n ∧
    ¬∃ r, PrimeDiv r ∧ Y<r ∧ r∣n-1 ∧ b=2*r+1) ↔ S b
  constructor
  · intro hh
    apply (prime_window_iff hs hY hprim hbp hbY (by omega) hbn).mpr
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  · intro hsb
    have hh := (prime_window_iff hs hY hprim hbp hbY (by omega) hbn).mp hsb
    exact ⟨hbp,hbY,hb3,hbn,hh.1,hh.2⟩

/-- A 5Y prime-offset rejection has precisely two kinds of positive
    actual owner: 1 with stride 2p/4p, or an earlier selected prime
    b in (Y,3Y) with the strictly doubled stride q=b+2p.
    The latter is resolved via EarlyCertificate, hence NO free
    greedy-history predicate survives in the conclusion. -/
theorem five_window_rejection_necessary {n Y q : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2≤Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y<q) (hq5 : q≤5*Y)
    (hqn : q<n) (hnq : ¬q∣n) (hnot : ¬S q) :
    OneHitFive n Y q ∨ LateDoubleHit n Y q := by
  obtain ⟨b,d,hb,hbq,hd,hpd,hpb⟩ :=
    hs.2.2.2 q (by omega) hqn hnot
  obtain ⟨p,hp,hpdiv⟩ := prime_factor d hd
  have hpnq : p∣n-q := Nat.dvd_trans hpdiv hpd
  have hpnb : p∣n-b := Nat.dvd_trans hpdiv hpb
  have hpY := witness_above_prefix hprim hq hqY
    (Nat.le_of_lt hqn) hnq hp hpnq
  have hpo := large_prime_odd hY hp hpY
  have hqo := large_prime_odd hY hq hqY
  by_cases hb0 : b=0
  · subst b
    have hpn : p∣n := by simpa using hpnb
    have hpq : p∣q := by
      have hh := Nat.dvd_sub hpn hpnq
      rw [Nat.sub_sub_self (Nat.le_of_lt hqn)] at hh
      exact hh
    have he := hq.2 p hp.1 hpq
    exact False.elim (hnq (he ▸ hpn))
  by_cases hb1 : b=1
  · subst b
    have hgap : p∣q-1 := by
      have hh := Nat.dvd_sub hpnb hpnq
      have he : (n-1)-(n-q)=q-1 := by omega
      rwa [he] at hh
    have hde : (q-1)%2=0 := by omega
    have hstr := odd_divisor_two_or_four_lt_five hpY hpo
      (by omega : 0<q-1) hde (by omega : q-1<5*Y) hgap
    left
    refine ⟨p,hp,hpY,hpnb,?_⟩
    rcases hstr with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hb2 : 1<b := by omega
  have hbY := selected_above_prefix hs hprim hb hb2
  have h2n : 2∣n := hprim 2 ⟨by decide,by
    intro x hx hxd
    have hle := Nat.le_of_dvd (by decide : 0<2) hxd
    omega⟩ (by omega)
  have hbo := selected_odd hs h2n hb (by omega)
  have hgap : p∣q-b := by
    have hh := Nat.dvd_sub hpnb hpnq
    have he : (n-b)-(n-q)=q-b := by omega
    rwa [he] at hh
  have hde : (q-b)%2=0 := by omega
  have hstr := odd_divisor_double_lt_four hpY hpo
    (by omega : 0<q-b) hde (by omega : q-b<4*Y) hgap
  have hb3 : b<3*Y := by omega
  have hbp := short_selected_prime hs hY hprim hb hb2 hb3
  have hearly : EarlyCertificate n Y b :=
    (early_certificate_iff hs hY hprim hbY hb3 (hs.2.1 b hb) hbp).mpr hb
  right
  exact ⟨b,p,hearly,hp,hpY,hpnb,by omega⟩

/-- First truly history-free 5Y closure: after the initial prime
    window, every further rejection is encoded by n, n-1, and actual
    doubled prime products. There are no arbitrary prime assignments. -/
theorem five_window_arithmetic_iff {n Y q : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2≤Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (hq : PrimeDiv q) (hqY : Y<q) (hq5 : q≤5*Y)
    (hqn : q<n) :
    S q ↔ (¬q∣n) ∧ ¬OneHitFive n Y q ∧ ¬LateDoubleHit n Y q := by
  constructor
  · intro hsq
    have hnq : ¬q∣n := by
      intro hqdiv
      have hdiv : q ∣ n-q := Nat.dvd_sub hqdiv (Nat.dvd_refl q)
      have he := hs.2.2.1 0 q q hs.1 hsq hq.1
        (by simpa using hqdiv) hdiv
      omega
    refine ⟨hnq,?_,?_⟩
    · intro ⟨p,hp,hpY,hpn1,hstr⟩
      have hs1 := one_selected hs (by omega : 1<n)
      have hpqgap : p∣q-1 := by
        rcases hstr with he | he
        · rw [he]; have h : (2*p+1)-1=p*2 := by omega
          rw [h]; exact Nat.dvd_mul_right p 2
        · rw [he]; have h : (4*p+1)-1=p*4 := by omega
          rw [h]; exact Nat.dvd_mul_right p 4
      exact (selected_owner_blocks_gap hs hs1 (by omega) hqn hp.1
        hpn1 hpqgap) hsq
    · intro ⟨b,p,hearly,hpp,hpY,hpnb,he⟩
      have hsb := (early_certificate_iff hs hY hprim
        hearly.2.1 hearly.2.2.1 hearly.2.2.2.1 hearly.1).mp hearly
      have hgap : p∣q-b := by
        rw [he]
        have hh : (b+2*p)-b=p*2 := by omega
        rw [hh]
        exact Nat.dvd_mul_right p 2
      exact (selected_owner_blocks_gap hs hsb (by omega) hqn
        hpp.1 hpnb hgap) hsq
  · intro ⟨hnq,hnone,hnolate⟩
    apply Classical.byContradiction
    intro hnot
    rcases five_window_rejection_necessary hs hY hprim hq hqY
      hq5 hqn hnq hnot with h | h
    · exact hnone h
    · exact hnolate h

/-- The three-prime-window result is recovered as the special case:
    there is no late owner b>Y with gap 2p>2Y below q≤3Y. -/
theorem late_hit_implies_beyond_threeY {n Y q : Nat}
    (h : LateDoubleHit n Y q) : 3*Y<q := by
  obtain ⟨b,p,hearly,hpp,hpY,hdiv,he⟩ := h
  have hbY := hearly.2.1
  omega

#print axioms factor_nonprime
#print axioms selected_factor_above_Y
#print axioms short_selected_prime
#print axioms odd_divisor_double_lt_four
#print axioms odd_divisor_two_or_four_lt_five
#print axioms selected_owner_blocks_gap
#print axioms early_certificate_iff
#print axioms five_window_rejection_necessary
#print axioms five_window_arithmetic_iff
#print axioms late_hit_implies_beyond_threeY


/-- Exact rational cost of a finite list of offsets, for any predicate.
    This is a finite interface, not an asymptotic statement. -/
noncomputable def weightedOffsets (P : Nat → Prop) (xs : List Nat) : Rat :=
  (xs.map fun a => @ite Rat (P a) (Classical.propDecidable _) (1/(a:Rat)) 0).sum

/-- If two predicates agree on each listed offset then their exact
    reciprocal costs agree. Unlike prefix-only CRT replay, the chosen
    list and all weights remain attached to the SAME endpoint. -/
theorem weightedOffsets_congr (P Q : Nat → Prop) :
    ∀ xs : List Nat, (∀ a, a ∈ xs → (P a ↔ Q a)) →
      weightedOffsets P xs = weightedOffsets Q xs := by
  classical
  intro xs
  induction xs with
  | nil =>
      intro _
      rfl
  | cons a xs ih =>
      intro h
      have ha := h a (by simp)
      have ht : ∀ b, b ∈ xs → (P b ↔ Q b) := by
        intro b hb
        exact h b (by simp [hb])
      have hh := ih ht
      have he : (if P a then (1:Rat)/(a:Rat) else 0) =
          (if Q a then (1:Rat)/(a:Rat) else 0) := by
        by_cases hpa : P a
        · simp [hpa,ha.mp hpa]
        · have hqa : ¬Q a := by intro hq; exact hpa (ha.mpr hq)
          simp [hpa,hqa]
      simp only [weightedOffsets,List.map_cons,List.sum_cons] at *
      rw [he,hh]

/-- An explicit, history-free arithmetic predicate for the entire
    second-level (Y,5Y] prime window. -/
def ArithmeticFive (n Y a : Nat) : Prop :=
  ¬a∣n ∧ ¬OneHitFive n Y a ∧ ¬LateDoubleHit n Y a

/-- The 5Y classification transfers *exact rational cost*, not merely
    Boolean selection, to any finite list of eligible prime offsets.
    This is a finite bridge to S(n), not a uniform lower bound. -/
theorem five_window_weight_exact {n Y : Nat} {S : Nat → Prop}
    (hs : Schedule n S) (hY : 2≤Y)
    (hprim : ∀ p, PrimeDiv p → p ≤ Y → p ∣ n)
    (xs : List Nat)
    (hxs : ∀ a, a ∈ xs → PrimeDiv a ∧ Y<a ∧ a≤5*Y ∧ a<n) :
    weightedOffsets S xs = weightedOffsets (ArithmeticFive n Y) xs := by
  apply weightedOffsets_congr
  intro a ha
  obtain ⟨hap,haY,ha5,han⟩ := hxs a ha
  exact five_window_arithmetic_iff hs hY hprim hap haY ha5 han

/-- Explicit fourfold owner-one obstruction absent from the first
    3Y classification. The endpoint 6930 is a genuine anchored run:
    13|(6930-1), 53=4*13+1, and offset 1 is selected. -/
theorem fourfold_owner_one_rejected :
    ¬Run 6930 53 ∧
    (¬∃ p, PrimeDiv p ∧ 11<p ∧ p∣6930-1 ∧ 53=2*p+1) := by
  have hs := run_schedule 6930 (by decide : 0<6930)
  have hone := one_selected hs (by decide : 1<6930)
  constructor
  · apply selected_owner_blocks_gap hs hone (by decide : 1<53)
      (by decide : 53<6930) (by decide : 1<13)
      (by decide : 13∣6930-1)
      (by decide : 13∣53-1)
  · intro ⟨p,hp,hpY,hpd,he⟩
    have hp26 : p=26 := by omega
    subst p
    have hno : ¬ (26∣6930-1) := by decide
    exact hno hpd

/-- A prime offset exposing the fourfold owner-one case. -/
theorem prime_53 : PrimeDiv 53 := by
  refine ⟨by decide,?_⟩
  intro d hd hdiv
  have hle := Nat.le_of_dvd (by decide : 0<53) hdiv
  have hc : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 ∨ d=20 ∨ d=21 ∨ d=22 ∨ d=23 ∨ d=24 ∨ d=25 ∨ d=26 ∨ d=27 ∨ d=28 ∨ d=29 ∨ d=30 ∨ d=31 ∨ d=32 ∨ d=33 ∨ d=34 ∨ d=35 ∨ d=36 ∨ d=37 ∨ d=38 ∨ d=39 ∨ d=40 ∨ d=41 ∨ d=42 ∨ d=43 ∨ d=44 ∨ d=45 ∨ d=46 ∨ d=47 ∨ d=48 ∨ d=49 ∨ d=50 ∨ d=51 ∨ d=52 ∨ d=53 := by omega
  rcases hc with h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53
  all_goals subst d
  all_goals first | exact rfl | omega

#print axioms weightedOffsets_congr
#print axioms five_window_weight_exact
#print axioms fourfold_owner_one_rejected
#print axioms prime_53


/-- A strict full-cost list: precisely offsets 1,...,n-1 (no anchor).
    This list never contains a=n or the uncharged offset zero. -/
def strictOffsets (n : Nat) : List Nat :=
  (List.range (n-1)).map Nat.succ

/-- Every member of the strict list satisfies the original inequalities. -/
theorem strictOffsets_mem {n a : Nat}
    (ha : a ∈ strictOffsets n) : 0<a ∧ a<n := by
  change a ∈ List.map Nat.succ (List.range (n-1)) at ha
  obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
  have hb' := List.mem_range.mp hb
  omega

/-- The exact history-independent candidate list of prime offsets
    in the second prime window; the list is finite but all n are allowed. -/
noncomputable def fivePrimeOffsets (n Y : Nat) : List Nat := by
  classical
  exact (strictOffsets n).filter
    (fun a => decide (PrimeDiv a ∧ Y<a ∧ a≤5*Y))

theorem fivePrimeOffsets_mem {n Y a : Nat}
    (ha : a ∈ fivePrimeOffsets n Y) :
    PrimeDiv a ∧ Y<a ∧ a≤5*Y ∧ a<n := by
  classical
  unfold fivePrimeOffsets at ha
  obtain ⟨hstrict,htrue⟩ := List.mem_filter.mp ha
  rw [decide_eq_true_eq] at htrue
  exact ⟨htrue.1,htrue.2.1,htrue.2.2,(strictOffsets_mem hstrict).2⟩

theorem reciprocal_nonneg (a:Nat) : (0:Rat) ≤ (1:Rat)/(a:Rat) := by
  by_cases ha : a=0
  · subst a
    simp [Rat.div_def]
  · have hp : (0:Rat) < (a:Rat) := Rat.natCast_pos.mpr (by omega)
    have hinv := Rat.inv_pos.mpr hp
    rw [Rat.div_def]
    simpa using Rat.le_of_lt hinv

theorem weightedOffsets_filter_le (P : Nat→Prop) (keep : Nat→Bool) :
   ∀ xs, weightedOffsets P (xs.filter keep) ≤ weightedOffsets P xs := by
  classical
  intro xs
  induction xs with
  | nil => simp [weightedOffsets]
  | cons a xs ih =>
    have hw : 0 ≤ (if P a then (1:Rat)/(a:Rat) else 0) := by
      by_cases ha : P a
      · simpa [ha] using reciprocal_nonneg a
      · simp [ha]
    by_cases hkeep : keep a = true
    · have hz : weightedOffsets P (a :: xs.filter keep) ≤ weightedOffsets P (a :: xs) := by
        change (if P a then (1:Rat)/(a:Rat) else 0) + weightedOffsets P (xs.filter keep) ≤
          (if P a then (1:Rat)/(a:Rat) else 0) + weightedOffsets P xs
        exact (Rat.add_le_add_left).mpr ih
      simpa [hkeep] using hz
    · have hk : keep a = false := by cases hv : keep a <;> simp_all
      have hz : weightedOffsets P xs ≤ weightedOffsets P (a :: xs) := by
        change weightedOffsets P xs ≤ (if P a then (1:Rat)/(a:Rat) else 0) + weightedOffsets P xs
        have hm : (0:Rat) + weightedOffsets P xs ≤
            (if P a then (1:Rat)/(a:Rat) else 0) + weightedOffsets P xs :=
          (Rat.add_le_add_right).mpr hw
        rw [Rat.zero_add] at hm
        exact hm
      have ht := Rat.le_trans ih hz
      simpa [hk] using ht

/-- The arithmetic certificate gives an EXACT, same-endpoint rational
    lower bound for the complete strict anchored greedy sum. It needs
    no unproved analytic theorem, but DOES NOT establish growth. -/
theorem five_window_le_full_cost {n Y : Nat}
    (hn : 0<n) (hY : 2≤Y)
    (hprim : ∀ p, PrimeDiv p → p≤Y → p∣n) :
    weightedOffsets (ArithmeticFive n Y) (fivePrimeOffsets n Y) ≤
      weightedOffsets (Run n) (strictOffsets n) := by
  have hwt := five_window_weight_exact (run_schedule n hn) hY hprim
    (fivePrimeOffsets n Y)
    (fun a ha => fivePrimeOffsets_mem ha)
  calc
    weightedOffsets (ArithmeticFive n Y) (fivePrimeOffsets n Y) =
        weightedOffsets (Run n) (fivePrimeOffsets n Y) := hwt.symm
    _ ≤ weightedOffsets (Run n) (strictOffsets n) := by
      classical
      unfold fivePrimeOffsets
      exact weightedOffsets_filter_le (Run n)
        (fun a => decide (PrimeDiv a ∧ Y<a ∧ a≤5*Y))
        (strictOffsets n)

#print axioms strictOffsets_mem
#print axioms fivePrimeOffsets_mem
#print axioms reciprocal_nonneg
#print axioms weightedOffsets_filter_le
#print axioms five_window_le_full_cost

end Erdos460PrimeWindow
