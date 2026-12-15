import research.UnboundedRejectedLoss
import Mathlib.NumberTheory.Primorial

/-!
# An unbounded additive gap at the very same endpoint

For any prescribed positive b, plant a block of primes in n-b. The earlier
offsets cannot touch b. Each of the offsets d = b + b! p can only be
blocked by b. They are mutually compatible. After inserting all of them,
every displaced greedy translate except n-b must spend a different prime
larger than the block cutoff. A product bound pays for the entire tail.
-/
namespace Erdos460.Packed.Exchange
open Erdos460.Acquisition

def target (b p : ℕ) : ℕ := b + b.factorial * p

/-- Bounds on the endpoint and its small divisors. -/
structure Window (n b D : ℕ) : Prop where
  pos : 0 < b
  inside : b < D
  large : D < n
  height : n - b ≤ 8 ^ D
  factors : ∀ q, Nat.Prime q → q ≤ D → (q ∣ n-b ↔ b < q)

/-- Explicit witness. The multiplier D+1 raises the endpoint without
introducing any small divisor. -/
theorem window_exists {b D : ℕ} (hb : 0 < b) (hD : b < D) (hd : b.factorial ∣ D) :
    ∃ n, Window n b D := by
  let s := D.primesLE.filter fun q => b < q
  let P := ∏ q ∈ s, q
  have hs : ∀ q ∈ s, Nat.Prime q :=
    fun _ h => (Nat.mem_primesLE.mp (Finset.mem_filter.mp h).1).2
  have hP : 0 < P := Finset.prod_pos fun q h => (hs q h).pos
  have hdiv : P ∣ primorial D := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hle := (Nat.le_of_dvd (primorial_pos D) hdiv).trans (primorial_le_four_pow D)
  refine ⟨b + (D+1)*P, hb,hD,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_right (D+1) hP
    omega
  · rw [Nat.add_sub_cancel_left, show 8 = 2*4 by decide, mul_pow]
    exact Nat.mul_le_mul (show D+1 ≤ 2^D from Nat.lt_two_pow_self) hle
  · intro q hq hqd
    rw [Nat.add_sub_cancel_left,hq.dvd_mul]
    constructor
    · rintro (h | h)
      · by_contra! hle'
        have hqD := dvd_trans (Nat.dvd_factorial hq.pos hle') hd
        exact hq.not_dvd_one ((Nat.dvd_add_right hqD).mp h)
      · have hm := Nat.mem_primeFactors.mpr ⟨hq,h,hP.ne'⟩
        change q ∈ (∏ i ∈ s, i).primeFactors at hm
        rw [Nat.primeFactors_prod hs] at hm
        exact (Finset.mem_filter.mp hm).2
    · intro h
      exact Or.inr (Finset.dvd_prod_of_mem id
        (show q ∈ s from Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqd,hq⟩,h⟩))

variable {n b D p : ℕ}

theorem Window.selected (H : Window n b D) {S : ℕ → Prop} (hs : Greedy n S) : S b := by
  have hbn := H.inside.trans H.large
  refine (hs b).mpr ⟨hbn,?_⟩
  intro a hab _
  by_contra hx
  obtain ⟨q,hq,hqb,hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
  have hg := Nat.dvd_sub hqa hqb
  rw [show n-a-(n-b) = b-a by omega] at hg
  have hl := Nat.le_of_dvd (by omega : 0 < b-a) hg
  have := H.inside
  have := (H.factors q hq (by omega)).mp hqb
  omega

theorem target_gt (b : ℕ) {p : ℕ} (hp : Nat.Prime p) : b < target b p :=
  Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.factorial_pos b) hp.pos)

/-- Each target has exactly one prime divisor through D. -/
theorem Window.sole (H : Window n b D) (hp : Nat.Prime p) (hbp : b < p)
    (hd : target b p ≤ D) {q : ℕ} (hq : Nat.Prime q) (hqd : q ≤ D) :
    q ∣ n - target b p ↔ q = p := by
  have hn := H.large
  have ht : n - target b p = n-b-b.factorial*p := by rw [target,Nat.sub_sub]
  have hg : b.factorial*p ≤ n-b := by unfold target at hd; omega
  rw [ht]
  by_cases h : q ≤ b
  · have hv := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos h) p
    rw [Nat.dvd_sub_iff_left hg hv, H.factors q hq hqd]
    omega
  · rw [Nat.dvd_sub_iff_right hg ((H.factors q hq hqd).mpr (by omega)),
        hq.dvd_mul, hq.dvd_factorial, Nat.prime_dvd_prime_iff_eq hq hp]
    omega

theorem Window.hits (H : Window n b D) (hp : Nat.Prime p) (hbp : b < p)
    (hd : target b p ≤ D) : Hits n b (target b p) := by
  have hle : p ≤ D := by
    have := Nat.le_mul_of_pos_left p (Nat.factorial_pos b)
    unfold target at hd
    omega
  exact ⟨target_gt b hp, Nat.not_coprime_of_dvd_of_dvd hp.one_lt
    ((H.sole hp hbp hd hp hle).mpr rfl) ((H.factors p hp hle).mpr hbp)⟩

theorem Window.eligible (H : Window n b D) (hp : Nat.Prime p) (hbp : b < p)
    (hd : target b p ≤ D) : Eligible n (target b p) := by
  have hb := target_gt b hp
  have hn := H.large
  refine ⟨by omega, by omega, ?_⟩
  by_contra hx
  obtain ⟨q,hq,hqd,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
  have ht := (Nat.dvd_sub_iff_right (show target b p ≤ n by omega) hqn).mp hqd
  have hqD := (Nat.le_of_dvd (by omega : 0 < target b p) ht).trans hd
  have he := (H.sole hp hbp hd hq hqD).mp hqd
  have hqb := (H.factors q hq hqD).mpr (by omega)
  have hbd := (Nat.dvd_sub_iff_right (by omega : b ≤ n) hqn).mp hqb
  have := Nat.le_of_dvd H.pos hbd
  omega

theorem Window.apart (H : Window n b D) {r : ℕ} (hp : Nat.Prime p) (hbp : b < p)
    (hd : target b p ≤ D) (hr : Nat.Prime r) (hbr : b < r)
    (he : target b r ≤ D) (hne : target b p ≠ target b r) :
    Nat.Coprime (n-target b p) (n-target b r) := by
  by_contra hx
  obtain ⟨q,hq,hp',hr'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx
  have hn := H.large
  have hqD : q ≤ D := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := Nat.dvd_sub hp' hr'
      rw [show n-target b p-(n-target b r) = target b r-target b p by omega] at hh
      have := Nat.le_of_dvd (by omega : 0 < target b r-target b p) hh
      omega
    · have hh := Nat.dvd_sub hr' hp'
      rw [show n-target b r-(n-target b p) = target b p-target b r by omega] at hh
      have := Nat.le_of_dvd (by omega : 0 < target b p-target b r) hh
      omega
  exact hne (congrArg (target b)
    (((H.sole hp hbp hd hq hqD).mp hp').symm.trans ((H.sole hr hbr he hq hqD).mp hr')))


/-- All small factors of any target already belong to b. -/
structure Batch (n b D : ℕ) (F : Finset ℕ) : Prop where
  pack : Packing n (fun d => d ∈ F)
  hits : ∀ d ∈ F, Hits n b d
  inside : ∀ d ∈ F, d ≤ D
  common : ∀ d ∈ F, ∀ q, Nat.Prime q → q ≤ D → q ∣ n-d → q ∣ n-b

theorem Window.batch (H : Window n b D) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ b < p ∧ target b p ≤ D) :
    Batch n b D (s.image (target b)) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h1,h2,h3⟩ := hs p hp
    exact H.eligible h1 h2 h3
  · intro d e hd he hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1,h2,h3⟩ := hs p hp
    obtain ⟨h4,h5,h6⟩ := hs q hq
    exact H.apart h1 h2 h3 h4 h5 h6 hne
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h1,h2,h3⟩ := hs p hp
    exact H.hits h1 h2 h3
  · intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    exact (hs p hp).2.2
  · intro d hd q hq hqD hqd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h1,h2,h3⟩ := hs p hp
    have he := (H.sole h1 h2 h3 hq hqD).mp hqd
    exact (H.factors q hq hqD).mpr (by omega)

variable {F : Finset ℕ} {S : ℕ → Prop}

/-- Every supposed earlier selected blocker of d is b itself. -/
theorem Batch.unique (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    {d a : ℕ} (hd : d ∈ F) (ha : S a) (hit : Hits n a d) : a = b := by
  obtain ⟨had,hc⟩ := hit
  obtain ⟨q,hq,hqd,hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hdn := (B.pack.valid d hd).2.1
  have hg := Nat.dvd_sub hqa hqd
  rw [show n-a-(n-d) = d-a by omega] at hg
  have hl := Nat.le_of_dvd (by omega : 0 < d-a) hg
  have := B.inside d hd
  exact unique_owner hs (Nat.prime_def.mp hq) ha (H.selected hs) hqa
    (B.common d hd q hq (by omega) hqd)

theorem Batch.rejected (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    {d : ℕ} (hd : d ∈ F) : ¬ S d :=
  fun h => (B.hits d hd).2 (greedy_pairwise hs h (H.selected hs) (B.hits d hd).1.ne')

/-- A displaced greedy translate other than n-b costs a fresh prime above D. -/
theorem Batch.far (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    {a : ℕ} (ha : S a) (hne : a ≠ b)
    (hc : ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a)) :
    D < a ∧ ∃ q, Nat.Prime q ∧ D < q ∧ q ∣ n-a ∧ q ∣ ∏ d ∈ F, (n-d) := by
  obtain ⟨d,hd,hda⟩ := hc
  obtain ⟨q,hq,hqd,hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hda
  have hqD : D < q := by
    by_contra! hl
    exact hne (unique_owner hs (Nat.prime_def.mp hq) ha (H.selected hs) hqa
      (B.common d hd q hq hl hqd))
  refine ⟨?_,q,hq,hqD,hqa,dvd_trans hqd (Finset.dvd_prod_of_mem (fun d => n-d) hd)⟩
  have hne' : a ≠ d := fun h => B.rejected H hs hd (h ▸ ha)
  have hl : d < a := lt_of_le_of_ne (le_of_not_gt fun he =>
    hne (B.unique H hs hd ha ⟨he,hda⟩)) hne'.symm
  have han := ((hs a).mp ha).1
  have hg := Nat.dvd_sub hqd hqa
  rw [show n-d-(n-a) = a-d by omega] at hg
  have := Nat.le_of_dvd (by omega : 0 < a-d) hg
  omega

/-- Height bound for arbitrarily many simultaneous target insertions. -/
theorem tail_card (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    {R : Finset ℕ} (hr : ∀ a ∈ R, S a ∧ a ≠ b ∧ ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a))
    {L : ℕ} (hd : 8 ^ (F.card * L) ≤ D) (hf : 0 < F.card) :
    R.card * L ≤ D := by
  classical
  let P := ∏ d ∈ F, (n-d)
  let Q := P.primeFactors.filter fun q => D < q
  have hP : 0 < P := Finset.prod_pos fun d h => Nat.sub_pos_of_lt (B.pack.valid d h).2.1
  have hp : ∀ a ∈ R, ∃ q ∈ Q, q ∣ n-a := by
    intro a h
    obtain ⟨ha,hne,hc⟩ := hr a h
    obtain ⟨_,q,hq,hl,hqa,hqP⟩ := B.far H hs ha hne hc
    exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hqP,hP.ne'⟩,hl⟩,hqa⟩
  have hcard : R.card ≤ Q.card := by
    choose! f hm hv using hp
    refine Finset.card_le_card_of_injOn f (fun a ha => hm a ha) ?_
    intro a ha c hc he
    have hq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hm a ha)).1
    exact unique_owner hs (Nat.prime_def.mp hq) (hr a ha).1 (hr c hc).1 (hv a ha)
      (by rw [he]; exact hv c hc)
  have bound : (8 ^ (F.card * L)) ^ Q.card ≤ (8 ^ D) ^ F.card := by
    calc
      _ = ∏ _q ∈ Q, 8 ^ (F.card * L) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod fun q h =>
        hd.trans (Finset.mem_filter.mp h).2.le
      _ ≤ P := Nat.le_of_dvd hP (dvd_trans
        (Finset.prod_dvd_prod_of_subset Q P.primeFactors id (Finset.filter_subset _ _))
        P.prod_primeFactors_dvd)
      _ ≤ ∏ _d ∈ F, 8 ^ D := Finset.prod_le_prod fun d h =>
        (Nat.sub_le_sub_left (B.hits d h).1.le n).trans H.height
      _ = _ := Finset.prod_const _
  rw [← pow_mul, ← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 8)] at bound
  rw [Nat.mul_assoc, Nat.mul_comm L, Nat.mul_comm D] at bound
  exact (Nat.mul_le_mul_right L hcard).trans (Nat.le_of_mul_le_mul_left bound hf)

end Erdos460.Packed.Exchange
