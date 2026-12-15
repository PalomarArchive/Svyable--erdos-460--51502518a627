import CofactorDepletion

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ReuseCapacity

/-- Core primality, the same definition as AcquisitionFixedPoint. -/
def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_factor {m : Nat} (hm : 1 < m) :
    ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime m
    · exact ⟨m,h,Nat.dvd_refl m⟩
    · classical
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        by_cases he : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m
        · exact he
        · exact False.elim (h ⟨hm, fun d hd => by
            by_cases h1 : d = 1
            · exact Or.inl h1
            · by_cases h2 : d = m
              · exact Or.inr h2
              · exact False.elim (he ⟨d,hd,h1,h2⟩)⟩)
      obtain ⟨d,hd,h1,h2⟩ := hex
      have hd0 : d ≠ 0 := by
        intro h0
        subst d
        simp at hd
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem prime_coprime_of_not_dvd {p m : Nat} (hp : Prime p)
    (hn : ¬ p ∣ m) : Nat.Coprime p m := by
  unfold Nat.Coprime
  rcases hp.2 _ (Nat.gcd_dvd_left p m) with hh | hh
  · exact hh
  · exact False.elim (hn (hh ▸ Nat.gcd_dvd_right p m))

theorem prime_not_dvd_of_coprime {p m : Nat} (hp : Prime p)
    (hc : Nat.Coprime p m) : ¬ p ∣ m := by
  intro hd
  have hg := Nat.dvd_gcd (Nat.dvd_refl p) hd
  rw [hc] at hg
  have hh := Nat.le_of_dvd (by decide : 0 < 1) hg
  have h2 := hp.1
  omega

/-- Every unreserved prime at a rejected mark must be acquired at a
later selected offset, by the deadline n-p (the prime mark itself).
This is a converse to future_coprime_reserve, not an assumption of
existence of future owners. -/
theorem future_owner_by_deadline {n d p : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (hd : 1 ≤ d) (hdn : d < n)
    (hrej : sel d = false) (hp : Prime p) (hpd : p ∣ n-d)
    (hfresh : Nat.Coprime p (reserve n sel d)) :
    ∃ t, d < t ∧ t ≤ n-p ∧ sel t = true ∧ p ∣ n-t := by
  have hple := Nat.le_of_dvd (by omega : 0 < n-d) hpd
  have hpp := hp.1
  have hpn : ¬ p ∣ n := by
    apply prime_not_dvd_of_coprime hp
    exact Nat.Coprime.coprime_dvd_right
      (Nat.dvd_mul_right n _) hfresh
  by_cases hex : ∃ t, d < t ∧ t ≤ n-p ∧ sel t = true ∧ p ∣ n-t
  · exact hex
  · exfalso
    have hmark : n-(n-p) = p := by omega
    have hs : sel (n-p) = true := by
      apply (h (n-p)).mpr
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hmark]
        exact prime_coprime_of_not_dvd hp hpn
      · intro b hb hbs
        rw [hmark]
        apply prime_coprime_of_not_dvd hp
        intro hpb
        by_cases hbd : b < d
        · have hdiv := Nat.dvd_trans hpb (earlier_mark_dvd_reserve hbd hbs)
          exact prime_not_dvd_of_coprime hp hfresh hdiv
        · by_cases heq : b = d
          · subst b
            rw [hrej] at hbs
            contradiction
          · exact hex ⟨b,by omega,by omega,hbs,hpb⟩
    by_cases heq : n-p = d
    · rw [heq,hrej] at hs
      contradiction
    · exact hex ⟨n-p,by omega,Nat.le_refl _,hs,by rw [hmark]; exact Nat.dvd_refl _⟩

/-- Exact support bridge: for any rejected strict offset incident to
an actual earlier nonunit owner q, a prime divides the depleted
cofactor iff it occurs in the rejected mark and has a later greedy
owner. The deadline is certified in both directions. -/
theorem live_prime_iff_future {n a d p q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ha : sel a = true) (had : a < d)
    (hdn : d < n) (hq : 2 ≤ q) (hqa : q ∣ n-a)
    (hqd : q ∣ n-d) (hp : Prime p) :
    p ∣ liveCofactor n sel q d ↔
      p ∣ n-d ∧ ∃ t, d < t ∧ t ≤ n-p ∧ sel t = true ∧ p ∣ n-t := by
  have hx : 0 < (n-d)/q := Nat.div_pos
    (Nat.le_of_dvd (by omega : 0 < n-d) hqd) (by omega)
  have hrej := actual_hit_rejected h ha had hq hqa hqd
  constructor
  · intro hl
    have hs := (strip_dvd_iff (reserve n sel d) ((n-d)/q) p hx).mp hl
    have hpd := Nat.dvd_trans hs.1 (Nat.div_dvd_of_dvd hqd)
    exact ⟨hpd,future_owner_by_deadline h (by omega) hdn hrej hp hpd hs.2⟩
  · rintro ⟨hpd,t,hdt,_,ht,hpt⟩
    have hpq := delayed_factor_coprime h ha ht (by omega : a<t) hpt hqa
    exact delayed_survives h ht hdt (by omega) hpd hqd hpt hpq

/-- Stronger than a one-way exhaustion test: a depleted rejected
cofactor is 1 exactly when there is no prime incident to a future
actual selected owner. No analytic hypotheses. -/
theorem exhaustion_iff_no_future {n a d q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ha : sel a = true) (had : a < d)
    (hdn : d < n) (hq : 2 ≤ q) (hqa : q ∣ n-a)
    (hqd : q ∣ n-d) :
    liveCofactor n sel q d = 1 ↔
      ¬ ∃ p t, Prime p ∧ p ∣ n-d ∧ d < t ∧
        t ≤ n-p ∧ sel t = true ∧ p ∣ n-t := by
  constructor
  · intro he ⟨p,t,hp,hpd,hdt,htd,ht,hpt⟩
    have hd := (live_prime_iff_future h ha had hdn hq hqa hqd hp).mpr
      ⟨hpd,t,hdt,htd,ht,hpt⟩
    rw [he] at hd
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hd
    have hp2 := hp.1
    omega
  · intro hn
    have hx : 0 < (n-d)/q := Nat.div_pos
      (Nat.le_of_dvd (by omega : 0 < n-d) hqd) (by omega)
    have hpos := (strip_spec (reserve n sel d) ((n-d)/q) hx).1
    change 0 < liveCofactor n sel q d at hpos
    by_cases he : liveCofactor n sel q d = 1
    · exact he
    · obtain ⟨p,hp,hpd⟩ := prime_factor
        (by omega : 1 < liveCofactor n sel q d)
      obtain ⟨hpn,t,hdt,htd,ht,hpt⟩ :=
        (live_prime_iff_future h ha had hdn hq hqa hqd hp).mp hpd
      exact False.elim (hn ⟨p,t,hp,hpn,hdt,htd,ht,hpt⟩)

/-- Removing a factor already in the reserve does not change the
maximal available divisor. This removes the choice of witness q
from the live cofactor completely. -/
theorem strip_remove_reserved {m x q : Nat}
    (hx : 0 < x) (hq : 0 < q) (hqx : q ∣ x) (hqm : q ∣ m) :
    strip m (x/q) = strip m x := by
  have hy : 0 < x/q := Nat.div_pos (Nat.le_of_dvd hx hqx) hq
  have hs := strip_spec m x hx
  have ht := strip_spec m (x/q) hy
  apply Nat.dvd_antisymm
  · exact hs.2.2.2 _ ht.2.2.1 (Nat.dvd_trans ht.2.1 (Nat.div_dvd_of_dvd hqx))
  · apply ht.2.2.2 _ hs.2.2.1
    have hc := Nat.Coprime.coprime_dvd_right hqm hs.2.2.1
    exact (Nat.dvd_div_iff_mul_dvd hqx).mpr
      (hc.symm.mul_dvd_of_dvd_of_dvd hqx hs.2.1)

/-- Canonical owner-free live mass at a rejected hit. -/
def residual (n : Nat) (sel : Nat → Bool) (d : Nat) : Nat :=
  strip (reserve n sel d) (n-d)

theorem live_eq_residual {n a d q : Nat} {sel : Nat → Bool}
    (ha : sel a = true) (had : a < d) (hdn : d < n)
    (hq : 0 < q) (hqa : q ∣ n-a) (hqd : q ∣ n-d) :
    liveCofactor n sel q d = residual n sel d := by
  exact strip_remove_reserved (by omega) hq hqd
    (Nat.dvd_trans hqa (earlier_mark_dvd_reserve had ha))

/-- Overlapping blocker columns have identical residuals. One must
not count them as independent capacity at the same rejected mark. -/
theorem live_owner_independent {n a b d p q : Nat} {sel : Nat → Bool}
    (ha : sel a = true) (hb : sel b = true) (had : a < d) (hbd : b < d)
    (hdn : d < n) (hp : 0 < p) (hq : 0 < q)
    (hpa : p ∣ n-a) (hqb : q ∣ n-b) (hpd : p ∣ n-d) (hqd : q ∣ n-d) :
    liveCofactor n sel p d = liveCofactor n sel q d := by
  rw [live_eq_residual ha had hdn hp hpa hpd,
      live_eq_residual hb hbd hdn hq hqb hqd]

/-- The owner-free statement works even for anchor-blocked offsets.
Exactly the unreserved prime factors are future-acquired when d
is rejected. No choice of an earlier witness is needed. -/
theorem residual_prime_iff_future {n d p : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (hd : 1 ≤ d) (hdn : d < n)
    (hrej : sel d = false) (hp : Prime p) :
    p ∣ residual n sel d ↔
      p ∣ n-d ∧ ∃ t, d < t ∧ t ≤ n-p ∧ sel t = true ∧ p ∣ n-t := by
  unfold residual
  rw [strip_dvd_iff _ _ _ (by omega : 0 < n-d)]
  constructor
  · intro hh
    exact ⟨hh.1,future_owner_by_deadline h hd hdn hrej hp hh.1 hh.2⟩
  · rintro ⟨hpd,t,hdt,_,ht,hpt⟩
    exact ⟨hpd,future_coprime_reserve h ht hdt hpt⟩

/-- Boundary and perturbation controls. Repeated reserved factors,
unreserved factors, complete exhaustion, and the neutral reserve. -/
theorem residual_controls :
    strip 6 189 = 7 ∧ strip 42 189 = 1 ∧
    strip 6 (189/3) = strip 6 189 ∧ strip 1 189 = 189 ∧
    strip 6 1 = 1 ∧ strip 6 0 = 0 := by decide

/-- Actual greedy perturbation pair at n=12. Offset 2 has a
future-owned prime 5; the adjacent rejected offset 3 is exhausted.
These are universal over genuine scans, not merely scanner samples. -/
theorem adjacent_rejection_control {sel : Nat → Bool} (h : Greedy 12 sel) :
    sel 2 = false ∧ sel 3 = false ∧
    residual 12 sel 2 = 5 ∧ residual 12 sel 3 = 1 := by
  have h0 : sel 0 = false := by
    cases he : sel 0 with
    | false => rfl
    | true => have hh := ((h 0).mp he).1; omega
  have h1 := first_selected h (by decide)
  have h2 : sel 2 = false := by
    cases he : sel 2 with
    | false => rfl
    | true =>
      have hc := ((h 2).mp he).2.2.1
      exact False.elim ((by decide : ¬ Nat.Coprime (12-2) 12) hc)
  have h3 : sel 3 = false := by
    cases he : sel 3 with
    | false => rfl
    | true =>
      have hc := ((h 3).mp he).2.2.1
      exact False.elim ((by decide : ¬ Nat.Coprime (12-3) 12) hc)
  refine ⟨h2,h3,?_,?_⟩
  · have hr : reserve 12 sel 2 = 132 := by
      change 12 * (([0,1].filter sel).map fun b => 12-b).prod = 132
      simp [h0,h1]
    unfold residual
    rw [hr]
    decide
  · have hr : reserve 12 sel 3 = 132 := by
      change 12 * (([0,1,2].filter sel).map fun b => 12-b).prod = 132
      simp [h0,h1,h2]
    unfold residual
    rw [hr]
    decide

#print axioms prime_factor
#print axioms prime_coprime_of_not_dvd
#print axioms prime_not_dvd_of_coprime
#print axioms future_owner_by_deadline
#print axioms live_prime_iff_future
#print axioms exhaustion_iff_no_future
#print axioms strip_remove_reserved
#print axioms live_eq_residual
#print axioms live_owner_independent
#print axioms residual_prime_iff_future
#print axioms residual_controls
#print axioms adjacent_rejection_control

end Erdos460.ReuseCapacity
