import research.PrimePressure

namespace Erdos460.Packed
open Erdos460.Acquisition

theorem two_prices {n b p q : Nat} (hp : Active n b p) (hq : Active n b q)
    (hp' : p < n) (hq' : q < n) (hne : p ≠ q) :
    w (b+p) + w (b+q) ≤ pressure n b := by
  let f := fun i : Nat => if i = p then w (b+p) else 0
  let g := fun i : Nat => if i = q then w (b+q) else 0
  have hf : total n f = w (b+p) := by
    rw [single hp' (fun i _ hi => ite_eq_right hi)]
    simp
  have hg : total n g = w (b+q) := by
    rw [single hq' (fun i _ hi => ite_eq_right hi)]
    simp
  rw [← hf, ← hg, ← add]
  apply mono
  intro i _
  by_cases hip : i = p
  · subst i
    simp only [f,g,price,hp,ite_true,hne,ite_false,Rat.add_zero]
    exact Rat.le_refl
  by_cases hiq : i = q
  · subst i
    simp only [f,g,price,hq,ite_true,hip,ite_false,Rat.zero_add]
    exact Rat.le_refl
  simp only [f,g,hip,hiq,ite_false,Rat.zero_add]
  exact price_nn n b i

theorem block_active {n b p r k : Nat} (hk : 3 ≤ k) (hp : Prime p)
    (lo : 2^k ≤ p) (pr : p < r) (hi : r < 2^(k+1)) (hb : b ≤ 4*r)
    (hd : p ∣ n-b) : Active n b p := by
  have h := hp.1
  have he := (Nat.log2_eq_iff (show p ≠ 0 by omega)).mpr
    (show 2^k ≤ p ∧ p < 2^(k+1) by omega)
  refine ⟨hp,hd,?_⟩
  rw [he, scale, Nat.mul_assoc]
  have hm := Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul hk (show 4 ≤ k+1 by omega))
  rw [Nat.pow_succ] at hi
  omega

private theorem reciprocal_gap {r b : Nat} (hr : 0 < r) (hb : b = 2*r ∨ b = 4*r) :
    w (7*r) + w b ≤ w (b+r) + w (b+r) := by
  have aux (j : Nat) (h : 0 < j) : w (j*r) * (r : Rat) = w j := by
    have hj : (j : Rat) ≠ 0 := (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr h)).2.symm
    have hh := Rat.div_mul_cancel (a := 1)
      (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr (Nat.mul_pos h hr))).2.symm
    have hi := Rat.div_mul_cancel (a := 1) hj
    rw [Rat.natCast_mul] at hh
    unfold w
    grind
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hr)
  rw [Rat.add_mul, Rat.add_mul, aux 7 (by decide)]
  rcases hb with h | h
  · rw [h, show 2*r+r = 3*r by omega, aux 2 (by decide), aux 3 (by decide)]
    decide +kernel
  · rw [h, show 4*r+r = 5*r by omega, aux 4 (by decide), aux 5 (by decide)]
    decide +kernel

/-- One CRT triple. Even parity-compatible, anchor-eligible centers can
generate a large overcount if compatibility and causal exclusions are dropped. -/
theorem triple {n b p q r k : Nat} (hk : 3 ≤ k)
    (hp : Prime p) (hq : Prime q) (lo : 2^k ≤ p) (pq : p < q) (qr : q < r)
    (hi : r < 2^(k+1)) (hb : b = 2*r ∨ b = 4*r) (hbn : b < n)
    (dp : p ∣ n-b) (dq : q ∣ n-b) :
    w (7*r) ≤ loss n b := by
  have ap := block_active hk hp lo (Nat.lt_trans pq qr) hi (by omega) dp
  have aq := block_active hk hq (by omega) qr hi (by omega) dq
  have ht := two_prices ap aq (by omega) (by omega) (by omega)
  have hl := wmono (show 0 < b+p by omega) (show b+p ≤ b+r by omega)
  have hm := wmono (show 0 < b+q by omega) (show b+q ≤ b+r by omega)
  have hg := reciprocal_gap (by omega : 0 < r) hb
  rw [loss,Rat.max_def]
  split <;> grind

theorem rejected_by_one {n b : Nat} {S : Nat → Prop}
    (hs : Greedy n S) (hlt : 1 < b) (hb : b < n)
    (h₁ : 3 ∣ n-1) (h₂ : 3 ∣ n-b) : ¬ S b := by
  have hone : S 1 := by
    refine (hs 1).mpr ⟨by omega, ?_⟩
    intro a ha _
    have e : a = 0 := by omega
    rw [e,Nat.sub_zero]
    change Nat.gcd (n-1) n = 1
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right (n-1) n) (Nat.gcd_dvd_left (n-1) n)
    rw [show n-(n-1) = 1 by omega] at hd
    exact Nat.eq_one_of_dvd_one hd
  exact fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h₁ h₂
    (greedy_pairwise hs hone h (Nat.ne_of_lt hlt))

#print axioms triple
#print axioms rejected_by_one

private theorem check_prime {p : Nat} (h : 1 < p)
    (hc : ∀ d : Fin (p+1), d.val ∣ p → d.val = 1 ∨ d.val = p) : Prime p := by
  refine ⟨h,?_⟩
  intro d hd
  have := Nat.le_of_dvd (by omega : 0 < p) hd
  exact hc ⟨d,by omega⟩ hd

theorem concrete :
    Eligible 30085 46 ∧ w 161 ≤ loss 30085 46 ∧
    ∀ S, Greedy 30085 S → ¬ S 46 := by
  refine ⟨?_,?_,?_⟩
  · unfold Eligible; decide +kernel
  · exact triple (k := 4) (p := 17) (q := 19) (r := 23) (by decide)
      (check_prime (by decide) (by decide +kernel))
      (check_prime (by decide) (by decide +kernel)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro S hs
    exact rejected_by_one hs (by decide) (by decide) (by decide) (by decide)

#print axioms concrete
end Erdos460.Packed
