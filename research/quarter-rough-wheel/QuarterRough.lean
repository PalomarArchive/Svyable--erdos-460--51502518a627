import AcquisitionFixedPoint
namespace Erdos460.Acquisition.QuarterRough

def Quarter (n d : Nat) : Prop :=
  0<d ∧ d<n ∧ Nat.Coprime (n-d) n ∧
  ∀ p, Prime p → p ∣ n-d → d < 4*p

theorem prime_two : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have := Nat.le_of_dvd (by decide : 0<2) hd
  have h0 : d ≠ 0 := by intro h; subst d; simp at hd
  omega

theorem positive_owner_coprime {n a p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hp : Prime p) (ht : tau p=a)
    (ha : 0<a) (han : a<n) : Nat.Coprime (n-a) n := by
  have hs := ledger_to_schedule h
  have hf := ((hs.owns p hp a han).mp ht).1
  exact ((schedule_to_greedy hs a).mp hf).2 0 ha
    (greedy_zero (schedule_to_greedy hs) (by omega))

private theorem odd_offset {n d : Nat} (hn : n%2=0) (hd : d<n)
    (hc : Nat.Coprime (n-d) n) : d%2=1 := by
  by_cases he : d%2=0
  · have h1 : 2 ∣ n-d := ⟨(n-d)/2,by omega⟩
    have h2 : 2 ∣ n := ⟨n/2,by omega⟩
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h1 h2 hc)
  · omega

private theorem odd_prime {n d p : Nat} (hn : n%2=0) (hd : d<n)
    (hc : Nat.Coprime (n-d) n) (_hp : Prime p) (hpd : p ∣ n-d) : p%2=1 := by
  have ho := odd_offset hn hd hc
  by_cases he : p%2=0
  · have h2 : 2 ∣ p := ⟨p/2,by omega⟩
    obtain ⟨k,hk⟩ := Nat.dvd_trans h2 hpd
    omega
  · omega

/-- With an even anchor, every positive rejection of a quarter-rough
row occurs exactly two prime strides after a positive owner. -/
theorem delayed_two_strides {n d p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hn : n%2=0) (hd : Quarter n d)
    (hp : Prime p) (hpd : p ∣ n-d) (ht : tau p<d) :
    0<tau p ∧ d=tau p+2*p := by
  have hdn := hd.2.1
  have hc := hd.2.2.1
  have hlt := hd.2.2.2 p hp hpd
  have ha : 0<tau p := by
    by_cases ha : 0<tau p
    · exact ha
    · have hz : tau p=0 := by omega
      have hpn := (anchor_owner (ledger_to_schedule h) (by omega : 0<n) hp).mp hz
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpn hc)
  have hat : tau p<n := by omega
  have hac := positive_owner_coprime h hp rfl ha hat
  have hdodd := odd_offset hn hdn hc
  have haodd := odd_offset hn hat hac
  have hpodd := odd_prime hn hdn hc hp hpd
  have hdiv := Nat.dvd_sub (h.incidence p hp hat) hpd
  rw [show n-tau p-(n-d)=d-tau p by omega] at hdiv
  obtain ⟨k,hk⟩ := hdiv
  have hp0 := hp.1
  have hkpos : 0<k := by
    by_cases hz : k=0
    · subst k; simp at hk; omega
    · omega
  have hklt : k<4 := by
    by_cases h4 : 4≤k
    · have hh := Nat.mul_le_mul_left p h4
      rw [Nat.mul_comm p 4] at hh
      omega
    · omega
  have hkcases : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hkcases with rfl|rfl|rfl
  · simp at hk
    omega
  · rw [Nat.mul_comm p 2] at hk
    omega
  · have hh : p*3=p+p+p := by omega
    rw [hh] at hk
    omega

theorem quarter_reject_iff {n d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hn : n%2=0) (hd : Quarter n d) :
    ¬ Fresh n tau d ↔
      ∃ p, Prime p ∧ p ∣ n-d ∧ 2*p<d ∧ tau p=d-2*p := by
  constructor
  · intro hf
    classical
    by_cases he : ∃ p, Prime p ∧ p ∣ n-d ∧ tau p<d
    · obtain ⟨p,hp,hpd,ht⟩ := he
      have hh := delayed_two_strides h hn hd hp hpd ht
      exact ⟨p,hp,hpd,by omega,by omega⟩
    · exact False.elim (hf ⟨hd.2.1,fun p hp hpd => by
        by_cases ht : d≤tau p
        · exact ht
        · exact False.elim (he ⟨p,hp,hpd,by omega⟩)⟩)
  · rintro ⟨p,hp,hpd,hgap,ht⟩ hf
    have hh := hf.2 p hp hpd
    have := hp.1
    omega

/-- Greedy-free sufficient condition: the only possible predecessors
are all forbidden by the anchor itself. -/
theorem quarter_forced_by_wheel {n d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hn : n%2=0) (hd : Quarter n d)
    (hw : ∀ p, Prime p → p ∣ n-d → 2*p<d →
      ¬ Nat.Coprime (n-(d-2*p)) n) : Fresh n tau d := by
  classical
  by_cases hf : Fresh n tau d
  · exact hf
  · obtain ⟨p,hp,hpd,hgap,ht⟩ := (quarter_reject_iff h hn hd).mp hf
    exact False.elim (hw p hp hpd hgap
      (positive_owner_coprime h hp ht (by omega) (by have := hd.2.1; omega)))

theorem quarter_forced_mod_three {n d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hn : n%2=0) (h3 : n%3=0) (hd : Quarter n d)
    (hw : ∀ p, Prime p → p ∣ n-d → 2*p<d → d%3=(2*p)%3) :
    Fresh n tau d := by
  apply quarter_forced_by_wheel h hn hd
  intro p hp hpd hgap hc
  have hh := hw p hp hpd hgap
  have hdn := hd.2.1
  have h1 : 3 ∣ n-(d-2*p) := ⟨(n-(d-2*p))/3,by omega⟩
  have h2 : 3 ∣ n := ⟨n/3,by omega⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h1 h2 hc

private theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0<5) hd
  have h0 : d ≠ 0 := by intro h; subst d; simp at hd
  have he : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl <;> simp_all

/-- A genuine gain over the half-rough sufficient condition. -/
theorem quarter_extra {tau : Nat → Nat} (h : Ledger 18 tau) :
    Fresh 18 tau 13 ∧ ∃ p, Prime p ∧ p ∣ 18-13 ∧ 2*p≤13 := by
  have hq : Quarter 18 13 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    intro p hp hpd
    have he := prime_five.2 p hpd
    rcases he with he|he
    · have := hp.1
      omega
    · omega
  refine ⟨quarter_forced_mod_three h (by decide) (by decide) hq ?_,
    5,prime_five,by decide,by decide⟩
  intro p hp hpd _
  rcases prime_five.2 p hpd with he|he
  · have := hp.1
    omega
  · subst p
    decide

#print axioms quarter_extra
#print axioms positive_owner_coprime
#print axioms delayed_two_strides
#print axioms quarter_reject_iff
#print axioms quarter_forced_by_wheel
#print axioms quarter_forced_mod_three
end Erdos460.Acquisition.QuarterRough

