import Lean

/-! Core-only finite interface for the delayed single-owner CRT construction.
No assertion about strict primorial middle mass or infinite prime supply. -/
namespace Erdos460.OwnerBudgetWall

def PrimeLike (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_factor (m : Nat) (hm : 2 ≤ m) :
    ∃ p, PrimeLike p ∧ p ∣ m := by
  classical
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m
    · obtain ⟨d,hd,h1,hne⟩ := h
      have hdle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hd0 : d ≠ 0 := by
        intro he
        subst d
        simp at hd
        omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩
    · refine ⟨m,⟨hm,?_⟩,Nat.dvd_refl m⟩
      intro d hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr (by
          apply Classical.byContradiction
          intro hn
          exact h ⟨d,hd,h1,hn⟩)

theorem common_prime {x y : Nat} (h : ¬ Nat.Coprime x y)
    (hx : 0 < x) (_hy : 0 < y) :
    ∃ p, PrimeLike p ∧ p ∣ x ∧ p ∣ y := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  change Nat.gcd x y ≠ 1 at h
  obtain ⟨p,hp,hd⟩ := prime_factor (Nat.gcd x y) (by omega)
  exact ⟨p,hp,Nat.dvd_trans hd (Nat.gcd_dvd_left _ _),
    Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)⟩

theorem no_common {p x y : Nat} (hp : 2 ≤ p)
    (hx : p ∣ x) (hy : p ∣ y) : ¬ Nat.Coprime x y := by
  intro h
  have hd := Nat.dvd_gcd hx hy
  rw [h] at hd
  have := Nat.dvd_one.mp hd
  omega

/-- Strict, anchored prefix rule in offset coordinates. -/
def Prefix (n R : Nat) (B : Nat → Prop) : Prop :=
  (∀ a, B a → 0 < a ∧ a ≤ R ∧ a < n) ∧
  (∀ a, B a → Nat.Coprime (n-a) n) ∧
  (∀ a b, B a → B b → a ≠ b → Nat.Coprime (n-a) (n-b)) ∧
  (∀ a, 0 < a → a ≤ R → a < n → Nat.Coprime (n-a) n →
    (∀ b, B b → b < a → Nat.Coprime (n-a) (n-b)) → B a)

theorem factor_of_selected_offset {n R a r : Nat} {B : Nat → Prop}
    (h : Prefix n R B) (ha : B a) (hr : 2 ≤ r) (hrn : r ∣ n) :
    ¬ r ∣ a := by
  intro hra
  exact no_common hr (Nat.dvd_sub hrn hra) hrn (h.2.1 a ha)

/-- The first high omitted prime q must be accepted if p is the only
omitted prime below q and its residue differs from 1. -/
theorem delayed_owner_accepted {n R p q : Nat} {B : Nat → Prop}
    (h : Prefix n R B) (hq : 0 < q) (hqR : q ≤ R) (hqn : q < n)
    (hsmall : ∀ r, PrimeLike r → r < q → r ≠ p → r ∣ n)
    (hqa : Nat.Coprime (n-q) n)
    (hpq : ¬ p ∣ q) (hres : ¬ p ∣ n-1)
    (hpmark : p ∣ n-q) :
    B q := by
  apply h.2.2.2 q hq hqR hqn hqa
  intro b hb hbq
  apply Classical.byContradiction
  intro hc
  have hbn := (h.1 b hb).2.2
  obtain ⟨r,hr,hrq,hrb⟩ := common_prime hc (by omega) (by omega)
  have hrd := Nat.dvd_sub hrb hrq
  rw [show n-b-(n-q) = q-b by omega] at hrd
  have hrlt : r < q := by
    have := Nat.le_of_dvd (by omega : 0 < q-b) hrd
    have := (h.1 b hb).1
    omega
  have hre : r = p := by
    apply Classical.byContradiction
    intro hne
    exact no_common hr.1 hrq (hsmall r hr hrlt hne) hqa
  subst r
  by_cases hb1 : b = 1
  · exact hres (by simpa [hb1] using hrb)
  · obtain ⟨s,hs,hsb⟩ := prime_factor b (by have := (h.1 b hb).1; omega)
    have hsl := Nat.le_of_dvd (by have := (h.1 b hb).1; omega) hsb
    have hsp : s = p := by
      apply Classical.byContradiction
      intro hne
      exact factor_of_selected_offset h hb hs.1
        (hsmall s hs (by omega) hne) hsb
    subst s
    have hpn : p ∣ n := by
      have hh := Nat.dvd_add hrb hsb
      rwa [show n-b+b=n by omega] at hh
    exact hpq (by
      have hh := Nat.dvd_sub hpn hpmark
      rwa [show n-(n-q)=q by omega] at hh)

/-- An odd prime >= q cannot divide a positive even difference < 2q. -/
theorem no_large_prime_gap {r q g : Nat} (hr : PrimeLike r)
    (hq : 2 < q) (hrq : q ≤ r) (hg : 0 < g) (hbound : g < 2*q)
    (heven : 2 ∣ g) : ¬ r ∣ g := by
  rintro ⟨k,hk⟩
  have hk0 : 0 < k := by
    apply Classical.byContradiction
    intro hn
    have he : k = 0 := by omega
    simp [he] at hk
    omega
  have hk1 : k = 1 := by
    apply Classical.byContradiction
    intro hn
    have hh := Nat.mul_le_mul_left r (show 2 ≤ k by omega)
    omega
  have hrg : g = r := by simpa [hk1] using hk
  have h2r : 2 ∣ r := hrg ▸ heven
  rcases hr.2 2 h2r with h | h <;> omega

/-- In the second omitted-prime cluster, p is the only possible prime
blocker, and its already accepted owner q is the only possible owner.
This is independent of how many previous p-powers were accepted. -/
theorem unique_cluster_blocker {n R p q d : Nat} {B : Nat → Prop}
    (h : Prefix n R B) (hq : 2 < q) (hqd : q < d) (hd2 : d < 2*q)
    (hdn : d < n) (hqB : B q) (hqa : p ∣ n-q)
    (hpa : 2 ≤ p) (hda : Nat.Coprime (n-d) n)
    (hpmark : p ∣ n-d)
    (hsmall : ∀ r, PrimeLike r → r < q → r ≠ p → r ∣ n)
    (hodd : ∀ b, B b → b < d → 2 ∣ d-b) :
    ¬ B d ∧
    ∀ b r, B b → b < d → PrimeLike r → r ∣ n-d → r ∣ n-b →
      r = p ∧ b = q := by
  constructor
  · intro hdB
    exact no_common hpa hpmark hqa (h.2.2.1 d q hdB hqB (by omega))
  · intro b r hb hbd hr hrd hrb
    have hgap := Nat.dvd_sub hrb hrd
    rw [show n-b-(n-d)=d-b by omega] at hgap
    have hre : r = p := by
      apply Classical.byContradiction
      intro hne
      by_cases hlt : r < q
      · exact no_common hr.1 hrd (hsmall r hr hlt hne) hda
      · exact no_large_prime_gap hr hq (by omega) (by omega) (by omega)
          (hodd b hb hbd) hgap
    subst r
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro hne
    exact no_common hpa hrb hqa (h.2.2.1 b q hb hqB hne)

#print axioms prime_factor
#print axioms delayed_owner_accepted
#print axioms unique_cluster_blocker

end Erdos460.OwnerBudgetWall
