import Init
import Lean.Elab.Tactic.Omega

namespace Erdos460.DelayOwnership

def PrimeLike (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_factor_exists (m : Nat) (hm : 1 < m) :
    ∃ p, PrimeLike p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∀ d, d ∣ m → d = 1 ∨ d = m
    · exact ⟨m, ⟨hm,h⟩, Nat.dvd_refl _⟩
    · classical
      obtain ⟨d, hd, h1, hn⟩ : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hnone
        apply h
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases he : d = m
          · exact Or.inr he
          · exact (hnone ⟨d,hd,h1,he⟩).elim
      have hd0 : d ≠ 0 := by
        intro e
        subst d
        have h0 := Nat.zero_dvd.mp hd
        omega
      have hlt := Nat.le_of_dvd (by omega : 0 < m) hd
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

def Saturated (n : Nat) (B : Nat → Prop) : Prop :=
  ∀ d, 0 < d → d < n →
    (B d ↔ ∀ b, b < d → (b = 0 ∨ B b) → Nat.Coprime (n-d) (n-b))

def Hits (n a s j : Nat) : Nat := n - a + s*j

/-- An earlier hit of an acquired divisor is either anchor-ineligible,
or has a positive earlier blocker with a prime factor coprime to the
acquired prime. Every prime through y is assumed to divide the anchor. -/
theorem earlier_hit_blocker {n a p y j : Nat} {B : Nat → Prop}
    (hB : Saturated n B) (ha : B a) (han : a < n) (hp : PrimeLike p)
    (hpa : p ∣ n-a) (hj : 0 < j) (hja : (2*p)*j < a)
    (hy : 2 ≤ y) (hanchor : ∀ q, q ≤ y → PrimeLike q → q ∣ n)
    (helig : Nat.Coprime (Hits n a (2*p) j) n) :
    ∃ b q, b < a-(2*p)*j ∧ B b ∧ y < q ∧ PrimeLike q ∧
      Nat.Coprime q (2*p) ∧ q ∣ Hits n a (2*p) j ∧ q ∣ n-b := by
  let d := a-(2*p)*j
  have hstep : 0 < (2*p)*j := Nat.mul_pos (Nat.mul_pos (by decide) (by have := hp.1; omega)) hj
  have hd0 : 0 < d := by dsimp [d]; omega
  have hda : d < a := by dsimp [d]; omega
  have hnd : n-d = Hits n a (2*p) j := by simp only [d,Hits]; omega
  have hpd : p ∣ n-d := by
    rw [hnd, Hits, Nat.mul_assoc]
    exact Nat.dvd_add hpa (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
  have hnot : ¬ B d := by
    intro had
    have hc := ((hB a (by omega) han).mp ha) d hda (Or.inr had)
    have h1 : p ∣ 1 := by
      have h := Nat.dvd_gcd hpa hpd
      change Nat.gcd (n-a) (n-d) = 1 at hc
      simpa only [hc] using h
    have := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h1
    have := hp.1
    omega
  have hex : ∃ b, b < d ∧ (b = 0 ∨ B b) ∧ ¬ Nat.Coprime (n-d) (n-b) := by
    classical
    exact Classical.byContradiction fun hn =>
      hnot ((hB d hd0 (by omega)).mpr fun b hb hbs =>
        Classical.byContradiction fun hnc => hn ⟨b,hb,hbs,hnc⟩)
  obtain ⟨b,hbd,hb,hbc⟩ := hex
  have hb0 : b ≠ 0 := by
    intro e
    subst b
    exact hbc (by simpa only [Nat.sub_zero,hnd] using helig)
  have hbB := hb.resolve_left hb0
  have hg0 : 0 < Nat.gcd (n-d) (n-b) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg : 1 < Nat.gcd (n-d) (n-b) := by
    change Nat.gcd (n-d) (n-b) ≠ 1 at hbc
    omega
  obtain ⟨q,hq,hqg⟩ := prime_factor_exists _ hg
  have hqd := Nat.dvd_trans hqg (Nat.gcd_dvd_left (n-d) (n-b))
  have hqb := Nat.dvd_trans hqg (Nat.gcd_dvd_right (n-d) (n-b))
  have hcontra (hqn : q ∣ n) : False := by
    have h := Nat.dvd_gcd hqd hqn
    rw [hnd] at h
    change Nat.gcd (Hits n a (2*p) j) n = 1 at helig
    rw [helig] at h
    have := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h
    have := hq.1
    omega
  have hqy : y < q := by
    by_cases hqle : q ≤ y
    · exact (hcontra (hanchor q hqle hq)).elim
    · omega
  have hcop (k : Nat) (hh : ¬ q ∣ k) : Nat.Coprime q k := by
    change Nat.gcd q k = 1
    exact ((hq.2 _ (Nat.gcd_dvd_left _ _)).resolve_right fun he =>
      hh (he ▸ Nat.gcd_dvd_right q k))
  have hqp : ¬ q ∣ p := by
    intro hdiv
    have he := (hp.2 q hdiv).resolve_left (by have := hq.1; omega)
    have hc := (hB a (by omega) han).mp ha b (by omega) (Or.inr hbB)
    change Nat.gcd (n-a) (n-b) = 1 at hc
    have h1 := Nat.dvd_gcd hpa (show p ∣ n-b by rw [← he]; exact hqb)
    rw [hc] at h1
    have := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h1
    have := hp.1
    omega
  have hq2 : ¬ q ∣ 2 := fun hh =>
    hcontra (Nat.dvd_trans hh (hanchor 2 (by omega) ⟨by decide, by
      intro d hd
      have h0 : d ≠ 0 := by intro h; subst d; simp at hd
      have h2 := Nat.le_of_dvd (by decide : 0 < (2:Nat)) hd
      omega⟩))
  exact ⟨b,q,hbd,hbB,hqy,hq,(hcop 2 hq2).mul_right (hcop p hqp),hnd ▸ hqd,hqb⟩

/-- A blocker can recur only within one residue class of backward indices. -/
theorem repeat_dvd_index_gap {x s q j k : Nat} (hc : Nat.Coprime q s)
    (hj : q ∣ x+s*j) (hk : q ∣ x+s*k) : q ∣ k-j := by
  have h := Nat.dvd_sub hk hj
  rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at h
  exact hc.dvd_of_dvd_mul_left h

theorem no_blocker_reuse_nearby {x s q j k y : Nat} (hc : Nat.Coprime q s)
    (hq : y < q) (hj : q ∣ x+s*j) (hk : q ∣ x+s*k) (hjk : j < k)
    (hclose : k-j ≤ y) : False := by
  have h := Nat.le_of_dvd (by omega : 0 < k-j) (repeat_dvd_index_gap hc hj hk)
  omega

/-- All anchor-eligible earlier hits in any window of y index steps
demand at least as many distinct primes already owned before a.
An owner can support several of these primes, so this is not an
injection into owners or an asymptotic charging result. -/
theorem chronological_window_injection {n a p y : Nat} {B : Nat → Prop}
    (hB : Saturated n B) (ha : B a) (han : a < n) (hp : PrimeLike p)
    (hpa : p ∣ n-a) (hy : 2 ≤ y)
    (hanchor : ∀ q, q ≤ y → PrimeLike q → q ∣ n)
    (js : List Nat) (hspread : js.Pairwise (fun j k => j < k ∧ k-j ≤ y))
    (hhits : ∀ j ∈ js, 0 < j ∧ (2*p)*j < a ∧ Nat.Coprime (Hits n a (2*p) j) n) :
    ∃ qs : List Nat, qs.Nodup ∧ qs.length = js.length ∧
      (∀ q ∈ qs, y < q ∧ PrimeLike q ∧ ∃ b, b < a ∧ B b ∧ q ∣ n-b) := by
  classical
  let R := fun j q => y < q ∧ PrimeLike q ∧ Nat.Coprime q (2*p) ∧
    (q ∣ Hits n a (2*p) j) ∧ ∃ b, b < a ∧ B b ∧ q ∣ n-b
  have hex (j : Nat) (hj : j ∈ js) : ∃ q, R j q := by
    obtain ⟨hj0,hja,hc⟩ := hhits j hj
    obtain ⟨b,q,hbd,hb,hqy,hq,hcq,hdiv,hqb⟩ :=
      earlier_hit_blocker hB ha han hp hpa hj0 hja hy hanchor hc
    exact ⟨q,hqy,hq,hcq,hdiv,b,by omega,hb,hqb⟩
  let f := fun j => if hj : j ∈ js then Classical.choose (hex j hj) else 0
  have hf (j : Nat) (hj : j ∈ js) : R j (f j) := by
    simpa [f,hj] using Classical.choose_spec (hex j hj)
  refine ⟨js.map f, ?_, List.length_map f, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hspread
    intro j k hj hk horder he
    obtain ⟨hqy,_,hc,hd,_⟩ := hf j hj
    have hd' := (hf k hk).2.2.2.1
    rw [← he] at hd'
    exact no_blocker_reuse_nearby hc hqy hd hd' horder.1 horder.2
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hqy,hq,_,_,hw⟩ := hf j hj
    exact ⟨hqy,hq,hw⟩

end Erdos460.DelayOwnership

#print axioms Erdos460.DelayOwnership.prime_factor_exists
#print axioms Erdos460.DelayOwnership.earlier_hit_blocker
#print axioms Erdos460.DelayOwnership.repeat_dvd_index_gap
#print axioms Erdos460.DelayOwnership.no_blocker_reuse_nearby

#print axioms Erdos460.DelayOwnership.chronological_window_injection
