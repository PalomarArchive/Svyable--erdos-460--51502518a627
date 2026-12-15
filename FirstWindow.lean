import Finite

/-! Exact first escape window, including the strict cutoff. No asymptotic claim.
The proof works directly with the repository's finite translated Greedy predicate. -/

namespace Erdos460.FirstWindow

/-- With all primes below q reserved by the anchor, every anchor-compatible
offset through 2q survives: a positive even collision gap would be at least 2q. -/
theorem mem_iff_anchor {n q d : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hq : 3 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (hd : 0 < d) (hdn : d < n) (hdq : d ≤ 2*q) :
    n-d ∈ A ↔ Nat.Coprime (n-d) n := by
  constructor
  · intro h
    exact hG.2.1 (n-d) h rfl
  · intro hc
    have h2n := hsmall 2 Nat.prime_two (by omega)
    have hm2 : ¬ 2 ∣ n-d := by
      intro hm
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, hm, h2n⟩) hc
    apply hG.2.2 (n-d) (Finset.mem_Ico.mpr (by omega)) (fun _ => hc)
    intro b hb hmb
    by_contra hbad
    obtain ⟨p,hp,hpm,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hpn : ¬ p ∣ n := by
      intro h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,h⟩) hc
    have hpq : q ≤ p := by
      by_contra h
      exact hpn (hsmall p hp (by omega))
    have hb2 : ¬ 2 ∣ b := selected_avoids_prime_of_dvd_n hG hb Nat.prime_two h2n
    have hbm : b % 2 ≠ 0 := fun h => hb2 (Nat.dvd_of_mod_eq_zero h)
    have hmm : (n-d) % 2 ≠ 0 := fun h => hm2 (Nat.dvd_of_mod_eq_zero h)
    have hbn := (Finset.mem_Ico.mp (hG.1.1 hb)).2
    let t := b-(n-d)
    have ht : 0 < t := by dsimp [t]; omega
    have htq : t < 2*q := by dsimp [t]; omega
    have hte : t = 2*(t/2) := by dsimp [t]; omega
    have hpt : p ∣ t := Nat.dvd_sub hpb hpm
    rw [hte] at hpt
    have hnp2 : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hph : p ∣ t/2 := (hp.dvd_mul.mp hpt).resolve_left hnp2
    have hle := Nat.le_of_dvd (by omega : 0 < t/2) hph
    omega

/-- The exact surviving offsets are 1 and the primes at least q not
dividing the anchor. q need not be assumed prime: the hypotheses are
the small-prime reservation condition and q >= 3. -/
theorem exact_window {n q d : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hq : 3 ≤ q)
    (hsmall : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (hd : 0 < d) (hdn : d < n) (hdq : d ≤ 2*q) :
    n-d ∈ A ↔ d = 1 ∨ (d.Prime ∧ q ≤ d ∧ ¬ d ∣ n) := by
  rw [mem_iff_anchor hG hq hsmall hd hdn hdq]
  constructor
  · intro hc
    have avoid : ∀ p : ℕ, p.Prime → p ∣ d → ¬ p ∣ n := by
      intro p hp hpd hpn
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp,Nat.dvd_sub hpn hpd,hpn⟩) hc
    by_cases h1 : d = 1
    · exact Or.inl h1
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    have hpq : q ≤ p := by
      by_contra h
      exact avoid p hp hpd (hsmall p hp (by omega))
    obtain ⟨k,hk⟩ := hpd
    have hk0 : 0 < k := by
      by_contra h
      have he : k = 0 := by omega
      simp [he] at hk
      omega
    have hk2 : k ≤ 2 := by
      by_contra h
      have hmul := Nat.mul_le_mul_left p (show 3 ≤ k by omega)
      omega
    have hk1 : k = 1 := by
      by_contra h
      have he : k = 2 := by omega
      have h2d : 2 ∣ d := ⟨p, by simpa only [he, Nat.mul_comm] using hk⟩
      exact avoid 2 Nat.prime_two h2d (hsmall 2 Nat.prime_two (by omega))
    have hdp : d = p := by simpa [hk1] using hk
    refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [hdp]
      exact hp
    · omega
    · rw [hdp]
      exact avoid p hp (by simpa only [hdp] using (dvd_rfl : p ∣ p))
  · rintro (rfl | ⟨hp,_,hn⟩)
    · by_contra hc
      obtain ⟨p,hp,hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpd := Nat.dvd_sub hpn hpm
      have he : n-(n-1) = 1 := by omega
      rw [he] at hpd
      exact hp.not_dvd_one hpd
    · by_contra hc
      obtain ⟨p,hp',hpm,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpd := Nat.dvd_sub hpn hpm
      have he : n-(n-d) = d := by omega
      rw [he] at hpd
      have hep := (hp.dvd_iff_eq hp'.ne_one).mp hpd
      exact hn (by simpa [hep] using hpn)

end Erdos460.FirstWindow

#print axioms Erdos460.FirstWindow.mem_iff_anchor
#print axioms Erdos460.FirstWindow.exact_window
