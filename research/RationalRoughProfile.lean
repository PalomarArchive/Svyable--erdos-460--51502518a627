import Finite

/-! Pointwise Erdős #460 subfamily: divergence on every fixed negative
prime-residue phase. The general L1 statement is not asserted. -/

namespace Erdos460RationalProfile

/-- A prime witness on a rational residue profile forces one exact rough offset.
The exceptional primes are checked separately; all other residues match the profile. -/
theorem rough_of_linear_prime {n d t q : ℕ} {a b : ℤ} {E : Finset ℕ}
    (hmatch : ∀ p : ℕ, p.Prime → p ≤ d → p ∉ E → (p : ℤ) ∣ b * n - a)
    (havoid : ∀ p : ℕ, p.Prime → p ≤ d → p ∈ E → ¬ (p : ℤ) ∣ (n : ℤ) - d)
    (ht : ∀ p : ℕ, p.Prime → p ∣ t → p ∈ E)
    (hlin : b * d - a = (t : ℤ) * q)
    (hq : q.Prime) (hdq : d < q) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (n : ℤ) - d → d < p := by
  intro p hp hdiv
  by_contra! hpd
  by_cases hE : p ∈ E
  · exact havoid p hp hpd hE hdiv
  have hz : (p : ℤ) ∣ b * (n : ℤ) - a - b * ((n : ℤ) - d) :=
    dvd_sub (hmatch p hp hpd hE) (dvd_mul_of_dvd_right hdiv _)
  rw [show b * (n : ℤ) - a - b * ((n : ℤ) - d) = b * d - a by ring, hlin] at hz
  have hn : p ∣ t * q := by exact_mod_cast hz
  rcases hp.dvd_mul.mp hn with ht' | hq'
  · exact hE (ht p hp ht')
  · have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
    omega

/-- A covering interval for small primes reflects to a zero self-rough shell on
one endpoint. The two hypotheses keep the cover and the endpoint fixed. -/
theorem not_rough_of_reflected_cover {n m z K : ℕ} (hn : K < n)
    (hcover : ∀ d, z ≤ d → d ≤ K → ∃ p, p.Prime ∧ p ≤ z ∧ p ∣ m + d)
    (hphase : ∀ p, p.Prime → p ≤ z → p ∣ n + m)
    {d : ℕ} (hdz : z ≤ d) (hdK : d ≤ K) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n - d → d < p) := by
  intro hrough
  obtain ⟨p, hp, hpz, hpd⟩ := hcover d hdz hdK
  have hsub : p ∣ n + m - (m + d) := Nat.dvd_sub (hphase p hp hpz) hpd
  rw [show n + m - (m + d) = n - d by omega] at hsub
  exact (Nat.not_lt_of_ge (hpz.trans hdz)) (hrough p hp hsub)

end Erdos460RationalProfile

#print axioms Erdos460RationalProfile.rough_of_linear_prime

#print axioms Erdos460RationalProfile.not_rough_of_reflected_cover

namespace Erdos460RationalProfile

open Filter

def SelfRough (n d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n - d → d < p

noncomputable def roughWeight (n : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.Ico 1 n).filter (SelfRough n), (1 : ℝ) / d

/-- Any sequence approaching a fixed negative integer modulo each prime has
pointwise divergent self-rough sum. It need not converge modulo prime powers. -/
theorem tendsto_roughWeight_of_negative {u : ℕ → ℕ} {h : ℕ}
    (hh : 0 < h) (hu : Tendsto u atTop atTop)
    (hp : ∀ p : ℕ, p.Prime → ∀ᶠ j in atTop, p ∣ u j + h) :
    Tendsto (fun j => roughWeight (u j)) atTop atTop := by
  classical
  let f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun p : ℕ => (1 : ℝ) / p)
  have hf (q : ℕ) : 0 ≤ f q := Set.indicator_nonneg (fun _ _ => by positivity) _
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp not_summable_one_div_on_primes
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv
    (C + ∑ p ∈ Finset.range (h+1), f p))
  let B := max B₀ (h+1)
  have hB := hB₀ B (le_max_left ..)
  let T := Finset.range B \ Finset.range (h+1)
  let S := T.filter Nat.Prime
  have hsum : C ≤ ∑ p ∈ S, (1 : ℝ) / p := by
    rw [Finset.sum_filter]
    have hs : Finset.range (h+1) ⊆ Finset.range B :=
      Finset.range_mono (le_max_right ..)
    have he := Finset.sum_sdiff (f := f) hs
    change (∑ p ∈ T, f p) + (∑ p ∈ Finset.range (h+1), f p) = _ at he
    rw [← he] at hB
    have hbound : C ≤ ∑ p ∈ T, f p := le_of_add_le_add_right hB
    apply hbound.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp' : p.Prime <;> simp [f, hp']
  have hlocal : ∀ᶠ j in atTop, ∀ p ∈ (Finset.range B).filter Nat.Prime, p ∣ u j + h := by
    rw [Filter.eventually_all_finset]
    intro p hp'
    exact hp p (Finset.mem_filter.mp hp').2
  filter_upwards [hlocal, tendsto_atTop.mp hu B] with j hj hjn
  let V := S.image (fun p => p - h)
  have hinj : Set.InjOn (fun (p : ℕ) => p - h) (↑S : Set ℕ) := by
    intro p hp' q hq' e
    have hpS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp').1).2
    have hqS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq').1).2
    simp only [Finset.mem_range, not_lt] at hpS hqS
    dsimp only at e
    omega
  have hsub : V ⊆ (Finset.Ico 1 (u j)).filter (SelfRough (u j)) := by
    intro d hd
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hq, hprime⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hpr, hpn⟩ := Finset.mem_sdiff.mp hq
    simp only [Finset.mem_range, not_lt] at hpr hpn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro q hq' hqd
    by_contra! hle
    have hqj : q ∣ u j + h := hj q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq'⟩)
    have hdif := Nat.dvd_sub hqj hqd
    rw [show u j + h - (u j - (p - h)) = p by omega] at hdif
    exact (not_lt_of_ge hle) (by have := (Nat.prime_dvd_prime_iff_eq hq' hprime).mp hdif; omega)
  calc
    C ≤ ∑ p ∈ S, (1 : ℝ) / p := hsum
    _ ≤ ∑ p ∈ S, (1 : ℝ) / (p - h : ℕ) := by
      apply Finset.sum_le_sum
      intro p hp'
      have hpn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp').1).2
      simp only [Finset.mem_range, not_lt] at hpn
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < p-h by omega)
      · exact_mod_cast Nat.sub_le p h
    _ = ∑ d ∈ V, (1 : ℝ) / d := (Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / d) hinj).symm
    _ ≤ roughWeight (u j) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end Erdos460RationalProfile

#print axioms Erdos460RationalProfile.tendsto_roughWeight_of_negative

namespace Erdos460RationalProfile

open Filter

/-- Identify the positive-offset sum with the repository's translated sum. -/
theorem roughWeight_eq_weight (n : ℕ) :
    roughWeight n = Erdos460.weight n (Erdos460.roughSet n) := by
  classical
  let S := (Finset.Ico 1 n).filter (SelfRough n)
  have hm (d : ℕ) : Erdos460.Rough (n-d) d ↔ SelfRough n d := by
    constructor
    · rintro (h | h)
      · intro p hp hpd
        rw [h] at hpd
        exact ((Nat.not_dvd_of_pos_of_lt (by omega) hp.one_lt) hpd).elim
      · exact h
    · exact Or.inr
  have hmap : S.image (fun d => n-d) = Erdos460.roughSet n := by
    ext m
    simp only [Erdos460.roughSet, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨d, hS, rfl⟩
      obtain ⟨hd, hR⟩ := Finset.mem_filter.mp hS
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hd
      exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by rw [show n-(n-d)=d by omega]; exact (hm d).mpr hR⟩
    · rintro ⟨hmI, hmR⟩
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hmI
      refine ⟨n-m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      apply (hm _).mp
      rw [show n-(n-m)=m by omega]
      exact hmR
  have hinj : Set.InjOn (fun (d : ℕ) => n-d) (↑S : Set ℕ) := by
    intro x hx y hy hxy
    have hₓ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
    have hᵧ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).2
    dsimp only at hxy
    omega
  unfold roughWeight Erdos460.weight
  rw [← hmap, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro d hd
  have hdi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2
  rw [show n-(n-d)=d by omega]

/-- Exact restricted variant of L1 on the repository's own sum. -/
theorem tendsto_translated_roughWeight_of_negative {u : ℕ → ℕ} {h : ℕ}
    (hh : 0 < h) (hu : Tendsto u atTop atTop)
    (hp : ∀ p : ℕ, p.Prime → ∀ᶠ j in atTop, p ∣ u j + h) :
    Tendsto (fun j => Erdos460.weight (u j) (Erdos460.roughSet (u j))) atTop atTop := by
  simpa only [roughWeight_eq_weight] using tendsto_roughWeight_of_negative hh hu hp

end Erdos460RationalProfile

#print axioms Erdos460RationalProfile.roughWeight_eq_weight
#print axioms Erdos460RationalProfile.tendsto_translated_roughWeight_of_negative
