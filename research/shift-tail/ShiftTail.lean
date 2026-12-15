import AcquisitionFixedPoint

namespace Erdos460.Acquisition.ShiftTail

def Wheel (M Y : Nat) : Prop :=
  ∀ p, Prime p → p ≤ Y → p ∣ M

theorem prime_dvd_prime_eq {p q : Nat} (hp : Prime p) (hq : Prime q)
    (h : q ∣ p) : q = p :=
  (hp.2 q h).resolve_left (by have := hq.1; omega)

theorem gap_dvd {n a d q : Nat} (ha : a < d) (hd : d < n)
    (hqa : q ∣ n-a) (hqd : q ∣ n-d) : q ∣ d-a := by
  have h := Nat.dvd_sub hqa hqd
  rwa [show n-a-(n-d)=d-a by omega] at h

theorem prime_of_shift_mark {M Y p q : Nat} (hw : Wheel M Y)
    (hp : Prime p) (hq : Prime q) (hpM : p ≤ M)
    (hqY : q ≤ Y) (hqd : q ∣ M-p) : q=p := by
  have h := Nat.dvd_sub (hw q hq hqY) hqd
  rw [show M-(M-p)=p by omega] at h
  exact prime_dvd_prime_eq hp hq h

/-- If only one prime can cause a collision at d, that prime is
    acquired no later than d, whether or not d itself survives. -/
theorem isolated_owner_by {n d p : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hd : d<n) (_hp : Prime p)
    (hpd : p ∣ n-d)
    (honly : ∀ q, Prime q → q≤d → q∣n-d → q=p) :
    ∃ a, a≤d ∧ S a ∧ p∣n-a := by
  classical
  by_cases hn : ∃ a, a≤d ∧ S a ∧ p∣n-a
  · exact hn
  · exfalso
    have hs : S d := by
      apply (hG d).mpr
      refine ⟨hd, ?_⟩
      intro a ha hsa
      apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
      intro q hq hqd hqa
      have hqle := Nat.le_of_dvd (by omega : 0<d-a) (gap_dvd ha hd hqa hqd)
      have he := honly q hq (by omega) hqd
      exact hn ⟨a,by omega,hsa,he ▸ hqa⟩
    exact hn ⟨d,by omega,hs,hpd⟩

theorem shift_center_rejected {M Y s : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hs : 2≤s) (hsY : s≤Y) (hM : Y<M)
    (hG : Greedy (M+s) S) : ¬ S s := by
  intro hss
  obtain ⟨r,hr,hrs⟩ := prime_factor (by omega : 1<s)
  have hrle := Nat.le_of_dvd (by omega : 0<s) hrs
  have hrM := hw r hr (by omega)
  have hrn := Nat.dvd_add hrM hrs
  have h0 := greedy_zero hG (by omega)
  have hc := greedy_pairwise hG hss h0 (by omega : s≠0)
  have hmark : r∣M+s-s := by simpa using hrM
  exact Nat.not_coprime_of_dvd_of_dvd hr.1 hmark (by simpa using hrn) hc

/-- Every prime p>s is selected at offset s+p, for a positive
    nontrivial shift. No probabilistic or size assumption beyond Y<M. -/
theorem positive_prime_forced {M Y s p : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s) (hsp : s<p)
    (hp : Prime p) (hdY : s+p≤Y) (hG : Greedy (M+s) S) :
    S (s+p) := by
  apply (hG _).mpr
  refine ⟨by omega, ?_⟩
  intro a ha hsa
  apply (coprime_iff_no_common_prime (by omega : 0<M+s-(s+p))).mpr
  intro q hq hqd hqa
  have hg := gap_dvd ha (by omega : s+p<M+s) hqa hqd
  have hqle := Nat.le_of_dvd (by omega : 0<s+p-a) hg
  have hqd' : q∣M-p := by
    rwa [show M+s-(s+p)=M-p by omega] at hqd
  have he := prime_of_shift_mark hw hp hq (by omega) (by omega) hqd'
  subst q
  obtain ⟨k,hk⟩ := hg
  have hkpos : 0<k := by
    by_cases hk0 : k=0
    · simp [hk0] at hk
      omega
    · omega
  have hk1 : k=1 := by
    by_cases h : k=1
    · exact h
    · have hmul := Nat.mul_le_mul_left p (show 2≤k by omega)
      omega
  have has : a=s := by simp [hk1] at hk; omega
  subst a
  exact shift_center_rejected hw hs (by omega) hM hG hsa

theorem positive_owner_by {M Y s p : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hp : Prime p)
    (hdY : s+p≤Y) (hG : Greedy (M+s) S) :
    ∃ a, a≤s+p ∧ S a ∧ p∣M+s-a := by
  have hpd : p∣M+s-(s+p) := by
    rw [show M+s-(s+p)=M-p by omega]
    exact Nat.dvd_sub (hw p hp (by omega)) (Nat.dvd_refl p)
  apply isolated_owner_by hG (by omega) hp hpd
  intro q hq hqle hqd
  rw [show M+s-(s+p)=M-p by omega] at hqd
  exact prime_of_shift_mark hw hp hq (by omega) (by omega) hqd

/-- Exact classification throughout the wheel after twice a
    positive shift: the selected offsets are precisely shifted primes. -/
theorem positive_tail_iff {M Y s d : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s)
    (hd : 2*s<d) (hdY : d≤Y) (hG : Greedy (M+s) S) :
    S d ↔ Prime (d-s) := by
  constructor
  · intro hsd
    apply Classical.byContradiction
    intro ht
    obtain ⟨p,hp,hpt⟩ := prime_factor (by omega : 1<d-s)
    have hple := Nat.le_of_dvd (by omega : 0<d-s) hpt
    have hplt : p<d-s := by
      by_cases h : p=d-s
      · exact False.elim (ht (h ▸ hp))
      · omega
    obtain ⟨a,ha,hsa,hpa⟩ := positive_owner_by hw hM hp (by omega) hG
    have hpd : p∣M+s-d := by
      rw [show M+s-d=M-(d-s) by omega]
      exact Nat.dvd_sub (hw p hp (by omega)) hpt
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa
      (greedy_pairwise hG hsd hsa (by omega))
  · intro hp
    have he : s+(d-s)=d := by omega
    rw [← he]
    exact positive_prime_forced hw hM hs (by omega) hp (by omega) hG

/-- A negative shift exposes prime translates strictly before their
    own prime modulus, so they are forced even without a wheel on offsets. -/
theorem negative_prime_forced {M Y s p : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 0<s) (hsp : s<p)
    (hp : Prime p) (hpY : p≤Y) (hG : Greedy (M-s) S) :
    S (p-s) := by
  apply (hG _).mpr
  refine ⟨by omega, ?_⟩
  intro a ha hsa
  apply (coprime_iff_no_common_prime (by omega : 0<M-s-(p-s))).mpr
  intro q hq hqd hqa
  have hg := gap_dvd ha (by omega : p-s<M-s) hqa hqd
  have hqle := Nat.le_of_dvd (by omega : 0<p-s-a) hg
  rw [show M-s-(p-s)=M-p by omega] at hqd
  have he := prime_of_shift_mark hw hp hq (by omega) (by omega) hqd
  omega

theorem distinct_prime_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p≠q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
  intro r hr hrp hrq
  have h1 := prime_dvd_prime_eq hp hr hrp
  have h2 := prime_dvd_prime_eq hq hr hrq
  omega

theorem prime_dvd_power_eq {p q k : Nat} (hp : Prime p) (hq : Prime q)
    (hd : q∣p^k) : q=p := by
  apply Classical.byContradiction
  intro hne
  have hc := (distinct_prime_coprime hq hp hne).pow_right k
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 (Nat.dvd_refl q) hd hc

theorem power_between {p s : Nat} (hp : 1<p) (hs : 0<s) :
    ∃ k, 0<k ∧ s<p^k ∧ p^k≤p*s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hsp : s<p
    · refine ⟨1,by omega,by simpa,?_⟩
      simp only [Nat.pow_one]
      exact Nat.le_mul_of_pos_right p hs
    · have hp0 : 0<p := by omega
      have hsdiv : 0<s/p := by
        have h := (Nat.le_div_iff_mul_le hp0).mpr (by omega : 1*p≤s)
        omega
      have hlt := Nat.div_lt_self hs hp
      obtain ⟨k,hk,hlo,hhi⟩ := ih (s/p) hlt hsdiv
      refine ⟨k+1,by omega,?_,?_⟩
      · rw [Nat.pow_succ]
        have h1 := Nat.mul_le_mul_right p (show s/p+1≤p^k by omega)
        have h2 := Nat.mod_add_div s p
        have h3 := Nat.mod_lt s hp0
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (s/p) p] at h1
        omega
      · rw [Nat.pow_succ]
        have h1 := Nat.mul_le_mul_left p hhi
        have h2 := Nat.mul_le_mul_left p (Nat.mul_div_le s p)
        rw [Nat.mul_comm (p^k) p]
        exact Nat.le_trans h1 h2

/-- A prime power beyond the negative shift supplies an isolated
    acquisition deadline for its sole small prime. -/
theorem negative_power_owner_by {M Y s p k : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hp : Prime p)
    (hk : 0<k) (hsp : s<p^k) (hpY : p^k≤Y)
    (hG : Greedy (M-s) S) :
    ∃ a, a≤p^k-s ∧ S a ∧ p∣M-s-a := by
  have hpd : p∣p^k := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have hple := Nat.le_of_dvd (by omega : 0<p^k) hpd
  have hmark : p∣M-s-(p^k-s) := by
    rw [show M-s-(p^k-s)=M-p^k by omega]
    exact Nat.dvd_sub (hw p hp (by omega)) hpd
  apply isolated_owner_by hG (by omega) hp hmark
  intro q hq hqle hqd
  rw [show M-s-(p^k-s)=M-p^k by omega] at hqd
  have hdiv := Nat.dvd_sub (hw q hq (by omega)) hqd
  rw [show M-(M-p^k)=p^k by omega] at hdiv
  exact prime_dvd_power_eq hp hq hdiv

/-- Exact classification after the finite prime-power transient for
    negative shifts. Small primes have all been acquired by t=s². -/
theorem negative_tail_iff {M Y s d : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hs : 0<s) (hd : 0<d)
    (ht : s*s<s+d) (htY : s+d≤Y) (hG : Greedy (M-s) S) :
    S d ↔ Prime (s+d) := by
  constructor
  · intro hsd
    apply Classical.byContradiction
    intro hn
    obtain ⟨p,hp,hpt⟩ := prime_factor (by omega : 1<s+d)
    have hple := Nat.le_of_dvd (by omega : 0<s+d) hpt
    have hplt : p<s+d := by
      by_cases h : p=s+d
      · exact False.elim (hn (h ▸ hp))
      · omega
    have hpd : p∣M-s-d := by
      rw [Nat.sub_sub]
      exact Nat.dvd_sub (hw p hp (by omega)) hpt
    by_cases hsp : s<p
    · have hsa := negative_prime_forced hw hM hs hsp hp (by omega) hG
      have hpa : p∣M-s-(p-s) := by
        rw [show M-s-(p-s)=M-p by omega]
        exact Nat.dvd_sub (hw p hp (by omega)) (Nat.dvd_refl p)
      exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa
        (greedy_pairwise hG hsd hsa (by omega))
    · obtain ⟨k,hk,hlo,hhi⟩ := power_between hp.1 hs
      have hmul := Nat.mul_le_mul_right s (show p≤s by omega)
      obtain ⟨a,ha,hsa,hpa⟩ :=
        negative_power_owner_by hw hM hp hk hlo (by omega) hG
      exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa
        (greedy_pairwise hG hsd hsa (by omega))
  · intro hp
    have hh := negative_prime_forced hw hM hs (by omega : s<s+d) hp htY hG
    simpa using hh

#print axioms isolated_owner_by
#print axioms shift_center_rejected
#print axioms positive_prime_forced
#print axioms positive_owner_by
#print axioms positive_tail_iff
#print axioms negative_prime_forced
#print axioms power_between
#print axioms negative_power_owner_by
#print axioms negative_tail_iff

/-- The first positive offset is forced for every strict anchor. -/
theorem one_selected {n : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hn : 1<n) : S 1 := by
  apply (hG 1).mpr
  refine ⟨hn,?_⟩
  intro a ha hsa
  apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
  intro p hp hpd hpa
  have hle := Nat.le_of_dvd (by omega : 0<1-a) (gap_dvd ha hn hpa hpd)
  have := hp.1
  omega

theorem zero_shift_iff {M Y d : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hd : 0<d) (hdY : d≤Y)
    (hG : Greedy M S) : S d ↔ d=1 := by
  constructor
  · intro hsd
    by_cases he : d=1
    · exact he
    · obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1<d)
      have hple := Nat.le_of_dvd hd hpd
      have hpM := hw p hp (by omega)
      have hpmark := Nat.dvd_sub hpM hpd
      have h0 := greedy_zero hG (by omega)
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpmark
        (by simpa using hpM) (greedy_pairwise hG hsd h0 (by omega)))
  · intro h
    subst d
    exact one_selected hG (by omega)

theorem unit_shift_iff {M Y d : Nat} {S : Nat → Prop}
    (hw : Wheel M Y) (hM : Y<M) (hY : 2≤Y)
    (hd : 0<d) (hdY : d≤Y) (hG : Greedy (M+1) S) :
    S d ↔ d=1 ∨ d=2 := by
  have h1 := one_selected hG (by omega)
  have htwo : Prime 2 := by
    refine ⟨by decide,?_⟩
    intro q hq
    have hle := Nat.le_of_dvd (by decide : 0<2) hq
    have hpos : 0<q := by
      by_cases h : q=0
      · simp [h] at hq
      · omega
    omega
  have h2 : S 2 := by
    apply (hG 2).mpr
    refine ⟨by omega,?_⟩
    intro a ha hsa
    apply (coprime_iff_no_common_prime (by omega : 0<M+1-2)).mpr
    intro p hp hpd hpa
    have hg := gap_dvd ha (by omega : 2<M+1) hpa hpd
    have hp2 := Nat.le_of_dvd (by omega : 0<2-a) hg
    have hpval := hp.1
    have he : p=2 := by omega
    have ha0 : a=0 := by omega
    subst a
    subst p
    have h2M := hw 2 htwo hY
    have h2n : 2∣M+1 := by simpa using hpa
    have hdiv := Nat.dvd_sub h2n h2M
    have he : M+1-M=1 := by omega
    rw [he] at hdiv
    omega
  constructor
  · intro hsd
    by_cases h : d=1 ∨ d=2
    · exact h
    · obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1<d-1)
      have hple := Nat.le_of_dvd (by omega : 0<d-1) hpd
      have hpM := hw p hp (by omega)
      have hpmark : p∣M+1-d := by
        rw [show M+1-d=M-(d-1) by omega]
        exact Nat.dvd_sub hpM hpd
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpmark
        (by simpa using hpM) (greedy_pairwise hG hsd h1 (by omega)))
  · rintro (rfl|rfl)
    · exact h1
    · exact h2

/-- On the positive nontrivial-shift tail the forced prime marks
    are proper, so rough-only accounting misses them all. -/
theorem positive_tail_not_rough {M Y s d : Nat}
    (hw : Wheel M Y) (hM : Y<M) (hs : 2≤s)
    (hd : 2*s<d) (hdY : d≤Y) (hp : Prime (d-s)) :
    ∃ p, Prime p ∧ p≤d ∧ p∣M+s-d := by
  refine ⟨d-s,hp,by omega,?_⟩
  rw [show M+s-d=M-(d-s) by omega]
  exact Nat.dvd_sub (hw (d-s) hp (by omega)) (Nat.dvd_refl _)

/-- In fact the entire positive-shift rough tail is empty, including
    the rejected composite offsets. -/
theorem positive_shift_no_rough {M Y s d : Nat}
    (hw : Wheel M Y) (hM : Y<M) (hd : s+2≤d) (hdY : d≤Y) :
    ∃ p, Prime p ∧ p≤d ∧ p∣M+s-d := by
  obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1<d-s)
  have hple := Nat.le_of_dvd (by omega : 0<d-s) hpd
  refine ⟨p,hp,by omega,?_⟩
  rw [show M+s-d=M-(d-s) by omega]
  exact Nat.dvd_sub (hw p hp (by omega)) hpd

/-- For a negative shift every tail prime is itself rough. -/
theorem negative_prime_rough {M Y s p : Nat}
    (hw : Wheel M Y) (hM : Y<M) (hs : 0<s)
    (hsp : s<p) (hp : Prime p) (hpY : p≤Y) :
    ∀ q, Prime q → q∣M-s-(p-s) → p-s<q := by
  intro q hq hqd
  by_cases hh : q≤p-s
  · rw [show M-s-(p-s)=M-p by omega] at hqd
    have he := prime_of_shift_mark hw hp hq (by omega) (by omega) hqd
    omega
  · omega

#print axioms one_selected
#print axioms zero_shift_iff
#print axioms unit_shift_iff
#print axioms positive_tail_not_rough
#print axioms positive_shift_no_rough
#print axioms negative_prime_rough

end Erdos460.Acquisition.ShiftTail
