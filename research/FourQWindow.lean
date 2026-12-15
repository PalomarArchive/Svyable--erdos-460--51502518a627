import Init

/-! Four-q window: exact finite residue compatibility, isolated from Mathlib.
The scan-to-witness and CRT bridges are written in FourQWindow.md. -/
namespace Erdos460.FourQ

/-- The sole possible multiplier in a collision below 4q is two. -/
theorem twice_gap {q p a d : Nat}
    (hp : q ≤ p) (_hq : 5 ≤ q) (hodd : p % 2 = 1)
    (ha : a % 2 = 1) (hd : d % 2 = 1)
    (had : a < d) (hbound : d ≤ 4*q) (hdiv : p ∣ d-a) :
    d = a + 2*p ∧ a < 2*q := by
  obtain ⟨k,hk⟩ := hdiv
  have ha0 : 0 < a := by omega
  have hk0 : 0 < k := by
    by_cases h : k = 0
    · subst k
      simp at hk
      omega
    · omega
  have hk4 : k < 4 := by
    by_cases h : k < 4
    · exact h
    · have h4 : 4 ≤ k := by omega
      have hm := Nat.mul_le_mul_left p h4
      omega
  have hk2 : k = 2 := by
    by_cases h1 : k = 1
    · subst k
      simp at hk
      omega
    by_cases h3 : k = 3
    · subst k
      rw [Nat.mul_comm p 3] at hk
      omega
    omega
  subst k
  rw [Nat.mul_comm p 2] at hk
  omega

/-- Any two eligible early odd owners hit by the same prime are identical. -/
theorem early_owner_unique {q p n a b : Nat}
    (hq : 5 ≤ q) (hp : q ≤ p) (hodd : p % 2 = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (ha2 : a < 2*q) (hb2 : b < 2*q)
    (han : a < n) (hbn : b < n)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have hs := Nat.dvd_sub hpa hpb
    have he : n-a-(n-b) = b-a := by omega
    rw [he] at hs
    have hh := twice_gap hp hq hodd ha hb h (by omega) hs
    omega
  · exact h
  · have hs := Nat.dvd_sub hpb hpa
    have he : n-b-(n-a) = a-b := by omega
    rw [he] at hs
    have hh := twice_gap hp hq hodd hb ha h (by omega) hs
    omega

/-- A rejection edge has a concrete earlier mark and a concrete divisor. -/
structure Edge (q n d p : Nat) where
  a : Nat
  hp : q ≤ p
  podd : p % 2 = 1
  aodd : a % 2 = 1
  dodd : d % 2 = 1
  before : a < d
  bound : d ≤ 4*q
  strict : d < n
  ownerDvd : p ∣ n-a
  gapDvd : p ∣ d-a

theorem edge_shape {q n d p : Nat} (hq : 5 ≤ q) (e : Edge q n d p) :
    d = e.a + 2*p ∧ e.a < 2*q :=
  twice_gap e.hp hq e.podd e.aodd e.dodd e.before e.bound e.gapDvd

/-- A single witness prime cannot pay for two distinct rejections through 4q. -/
theorem one_rejection_per_prime {q n d f p : Nat}
    (hq : 5 ≤ q) (e : Edge q n d p) (g : Edge q n f p) : d = f := by
  obtain ⟨he,ha⟩ := edge_shape hq e
  obtain ⟨hg,hb⟩ := edge_shape hq g
  have han : e.a < n := Nat.lt_trans e.before e.strict
  have hbn : g.a < n := Nat.lt_trans g.before g.strict
  have hab := early_owner_unique hq e.hp e.podd e.aodd g.aodd
    ha hb han hbn e.ownerDvd g.ownerDvd
  omega

/-- Hall's necessary injection, for every finite rejected subset and every
assignment of actual witnesses. -/
theorem witness_injective {q n : Nat} (hq : 5 ≤ q) (ds : List Nat)
    (f : Nat → Nat) (h : ∀ d ∈ ds, Edge q n d (f d)) :
    ∀ d ∈ ds, ∀ e ∈ ds, f d = f e → d = e := by
  intro d hd e he hfe
  have x := h d hd
  have y := h e he
  rw [← hfe] at y
  exact one_rejection_per_prime hq x y

theorem witness_nodup {q n : Nat} (hq : 5 ≤ q) (ds : List Nat)
    (f : Nat → Nat) (h : ∀ d ∈ ds, Edge q n d (f d)) (hn : ds.Nodup) :
    (ds.map f).Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons d ds ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun e he => h e (by simp [he])) hn.2⟩
    intro hm
    obtain ⟨e,he,hfe⟩ := List.mem_map.mp hm
    have hh := witness_injective hq (d::ds) f h d (by simp) e (by simp [he]) hfe.symm
    exact hn.1 (hh ▸ he)

/-- Finite Hall bound for any list containing every candidate prime. -/
theorem hall_necessary {q n : Nat} (hq : 5 ≤ q) (ds ps : List Nat)
    (f : Nat → Nat) (h : ∀ d ∈ ds, Edge q n d (f d)) (hn : ds.Nodup)
    (hps : ∀ d ∈ ds, f d ∈ ps) : ds.length ≤ ps.length := by
  have hs : ds.map f ⊆ ps := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    exact hps d hd
  have hh := (witness_nodup hq ds f h hn).length_le_of_subset hs
  rwa [List.length_map] at hh

/-- At q=5, with earlier eligible marks exactly 1,5,7, the only
possible odd prime for offset 11 or 17 is 5. The extra condition
excludes 9, which is composite. -/
theorem q5_witness_11 {n p : Nat} (e : Edge 5 n 11 p)
    (_ha : e.a = 1 ∨ e.a = 5 ∨ e.a = 7) : p = 5 := by
  have hh := edge_shape (by decide : 5 ≤ 5) e
  have hp := e.hp
  omega

theorem q5_witness_17 {n p : Nat} (e : Edge 5 n 17 p)
    (ha : e.a = 1 ∨ e.a = 5 ∨ e.a = 7) : p = 5 := by
  have hh := edge_shape (by decide : 5 ≤ 5) e
  have hp := e.hp
  have ho := e.podd
  omega

theorem q5_incompatible {n p r : Nat} (e : Edge 5 n 11 p)
    (g : Edge 5 n 17 r) (ha : e.a = 1 ∨ e.a = 5 ∨ e.a = 7)
    (hb : g.a = 1 ∨ g.a = 5 ∨ g.a = 7) : False := by
  have hp := q5_witness_11 e ha
  have hr := q5_witness_17 g hb
  subst p
  subst r
  have hh := one_rejection_per_prime (by decide : 5 ≤ 5) e g
  omega

#print axioms twice_gap
#print axioms one_rejection_per_prime
#print axioms witness_injective
#print axioms hall_necessary
#print axioms q5_incompatible

/-- Offset-coordinate form of the actual greedy rule, for the strict sum.
The selected marks are eligible, and an eligible offset is selected iff
all earlier selected marks are coprime to its translate. -/
structure Scan (n : Nat) (B : Nat → Prop) : Prop where
  eligible : ∀ a, B a → 0 < a ∧ a < n ∧ Nat.Coprime (n-a) n
  rule : ∀ d, 0 < d → d < n → Nat.Coprime (n-d) n →
    (B d ↔ ∀ a, B a → a < d → Nat.Coprime (n-d) (n-a))

theorem odd_offset {n a : Nat} (hn : n % 2 = 0) (ha : a < n)
    (hc : Nat.Coprime (n-a) n) : a % 2 = 1 := by
  by_cases h : a % 2 = 0
  · have hd : 2 ∣ n-a := Nat.dvd_of_mod_eq_zero (by omega)
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide) hd
      (Nat.dvd_of_mod_eq_zero hn) hc)
  · omega

theorem divisor_coprime {n m p : Nat} (hc : Nat.Coprime m n)
    (hd : p ∣ m) : Nat.Coprime p n := by
  unfold Nat.Coprime
  have hg := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left p n) hd)
    (Nat.gcd_dvd_right p n)
  change Nat.gcd m n = 1 at hc
  rw [hc] at hg
  exact Nat.dvd_one.mp hg

/-- A rejected eligible offset yields a concrete arithmetic edge using
the gcd itself; no prime-choice or uniqueness assumption is needed. -/
theorem reject_edge {n q d : Nat} {B : Nat → Prop} (S : Scan n B)
    (_hq : 5 ≤ q) (hn : n % 2 = 0)
    (small : ∀ g, 1 < g → g < q → ¬ Nat.Coprime g n)
    (hd : 0 < d) (hdn : d < n) (h4 : d ≤ 4*q)
    (hel : Nat.Coprime (n-d) n) (hrej : ¬ B d) :
    ∃ p, ∃ e : Edge q n d p, B e.a ∧ Nat.Coprime p n := by
  classical
  have hbad : ¬ ∀ a, B a → a < d → Nat.Coprime (n-d) (n-a) :=
    fun h => hrej ((S.rule d hd hdn hel).mpr h)
  by_cases hex : ∃ a, B a ∧ a < d ∧ ¬ Nat.Coprime (n-d) (n-a)
  · obtain ⟨a,ha,had,hnc⟩ := hex
    obtain ⟨ha0,han,hac⟩ := S.eligible a ha
    let p := Nat.gcd (n-d) (n-a)
    have hp0 : 0 < p := Nat.gcd_pos_of_pos_left _ (by omega)
    have hp1 : 1 < p := by
      change p ≠ 1 at hnc
      omega
    have hpd : p ∣ n-d := Nat.gcd_dvd_left _ _
    have hpa : p ∣ n-a := Nat.gcd_dvd_right _ _
    have hpc := divisor_coprime hac hpa
    have hpq : q ≤ p := by
      by_cases h : p < q
      · exact False.elim (small p hp1 h hpc)
      · omega
    have hpo : p % 2 = 1 := by
      by_cases h : p % 2 = 0
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide)
          (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero hn) hpc)
      · omega
    have hgap := Nat.dvd_sub hpa hpd
    rw [show n-a-(n-d) = d-a by omega] at hgap
    exact ⟨p, ⟨a,hpq,hpo,odd_offset hn han hac,odd_offset hn hdn hel,
      had,h4,hdn,hpa,hgap⟩,ha,hpc⟩
  · exact False.elim (hbad (by
      intro a ha had
      by_cases hc : Nat.Coprime (n-d) (n-a)
      · exact hc
      · exact False.elim (hex ⟨a,ha,had,hc⟩)))

/-- A genuine anchored greedy scan with n divisible by 6 and both offsets
anchor-eligible cannot reject both 11 and 17. This is independent of CRT
construction and of any earlier-window classification theorem. -/
theorem q5_actual_scan {n : Nat} {B : Nat → Prop} (S : Scan n B)
    (hn : 20 < n) (h2 : 2 ∣ n) (h3 : 3 ∣ n)
    (h11 : Nat.Coprime (n-11) n) (h17 : Nat.Coprime (n-17) n) :
    B 11 ∨ B 17 := by
  classical
  have hn2 := Nat.mod_eq_zero_of_dvd h2
  have hn3 := Nat.mod_eq_zero_of_dvd h3
  have small : ∀ g, 1 < g → g < 5 → ¬ Nat.Coprime g n := by
    intro g hg1 hg5
    have hg : g = 2 ∨ g = 3 ∨ g = 4 := by omega
    rcases hg with rfl | rfl | rfl
    · exact Nat.not_coprime_of_dvd_of_dvd (by decide) (by decide : 2 ∣ 2) h2
    · exact Nat.not_coprime_of_dvd_of_dvd (by decide) (by decide : 3 ∣ 3) h3
    · exact Nat.not_coprime_of_dvd_of_dvd (by decide) (by decide : 2 ∣ 4) h2
  have early : ∀ a, B a → a < 10 → a = 1 ∨ a = 5 ∨ a = 7 := by
    intro a ha ha10
    obtain ⟨ha0,han,hac⟩ := S.eligible a ha
    have ho := odd_offset hn2 han hac
    have hno3 : ¬ a % 3 = 0 := by
      intro h
      exact Nat.not_coprime_of_dvd_of_dvd (by decide)
        (Nat.dvd_of_mod_eq_zero (by omega : (n-a)%3=0)) h3 hac
    omega
  by_cases h : B 11
  · exact Or.inl h
  · apply Or.inr
    by_cases g : B 17
    · exact g
    · obtain ⟨p,e,he,_⟩ := reject_edge S (by decide : 5≤5) hn2 small
        (by decide : 0<11) (by omega) (by decide : 11≤4*5) h11 h
      obtain ⟨r,f,hf,_⟩ := reject_edge S (by decide : 5≤5) hn2 small
        (by decide : 0<17) (by omega) (by decide : 17≤4*5) h17 g
      exact False.elim (q5_incompatible e f
        (early e.a he (edge_shape (by decide) e).2)
        (early f.a hf (edge_shape (by decide) f).2))

#print axioms reject_edge
#print axioms q5_actual_scan

end Erdos460.FourQ
