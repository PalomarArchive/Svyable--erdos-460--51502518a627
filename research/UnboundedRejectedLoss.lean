import research.PressureWitness
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The unrestricted loss sum in the anchored packing comparison is unbounded

Choose disjoint triples of primes. A large gap is paid for by a telescoping
difference. For each surviving triple p < q < r, put two prime factors
in one translate with offset 2r or 4r. A single earlier offset rejects all
these translates. The examples persist on a whole arithmetic progression.
-/
namespace Erdos460.Packed.Rejected
open Erdos460.Acquisition

/-- Always even, and congruent to one modulo three for primes above three. -/
def center (r : ℕ) := if r % 3 = 1 then 4*r else 2*r

theorem center_cases (r : ℕ) : center r = 2*r ∨ center r = 4*r := by
  unfold center
  split <;> simp

/-- A simultaneous residue assignment on s. Each retained r has two smaller
primes in s that pay for the same center. -/
def Assigned (s R : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  R ⊆ s ∧ ∀ r ∈ R, f r = 1 ∧ ∃ p ∈ s, ∃ q ∈ s,
    p < q ∧ q < r ∧ r ≤ 2*p ∧ f p = center r ∧ f q = center r

private theorem peel (s : Finset ℕ) : s = ∅ ∨
    ∃ p t, s = insert p t ∧ ∀ x ∈ t, p < x := by
  by_cases h : s.Nonempty
  · let p := s.min' h
    refine Or.inr ⟨p, s.erase p, (Finset.insert_erase (s.min'_mem h)).symm, ?_⟩
    intro x hx
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hx
    exact lt_of_le_of_ne (s.min'_le x hm) (Ne.symm hne)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)

private theorem away {p : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, p < x) : p ∉ s :=
  fun hp => lt_irrefl p (h p hp)

private theorem select (s : Finset ℕ) (a : ℕ) (ha : 0 < a)
    (hs : ∀ x ∈ s, a ≤ x) :
    ∃ (R : Finset ℕ) (f : ℕ → ℕ), Assigned s R f ∧
      (∑ p ∈ s, (1:ℝ) / p) ≤ 6 * (1 / (a:ℝ)) + 6 * ∑ r ∈ R, (1:ℝ) / r := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases peel s with rfl | ⟨p,t,rfl,hp⟩
    · exact ⟨∅, fun _ => 1, by simp [Assigned], by simp⟩
    have hap := hs p (by simp)
    have pa : (1:ℝ) / p ≤ 1 / a :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hap)
    have aa : (0:ℝ) ≤ 1 / a := by positivity
    rcases peel t with rfl | ⟨q,u,rfl,hq⟩
    · exact ⟨∅, fun _ => 1, by simp [Assigned], by simp only [Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty]; linarith⟩
    have pq := hp q (by simp)
    have qp : (1:ℝ) / q ≤ 1 / p :=
      one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast pq.le)
    rcases peel u with rfl | ⟨r,v,rfl,hr⟩
    · refine ⟨∅, fun _ => 1, by simp [Assigned], ?_⟩
      rw [Finset.sum_insert (away hp)]
      simp only [Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty]
      linarith
    have qr := hq r (by simp)
    have rp : (1:ℝ) / r ≤ 1 / p :=
      one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast (show p ≤ r by omega))
    have sub : v ⊆ insert p (insert q (insert r v)) :=
      fun i hi => by simp [hi]
    have ss : v ⊂ insert p (insert q (insert r v)) :=
      (Finset.ssubset_iff_of_subset sub).mpr ⟨r, by simp, away hr⟩
    obtain ⟨R,f,⟨hR,hf⟩,hb⟩ := ih v ss r (by omega) (fun i hi => (hr i hi).le)
    rw [Finset.sum_insert (away hp), Finset.sum_insert (away hq), Finset.sum_insert (away hr)]
    by_cases good : r ≤ 2*p
    · let g := fun i => if i = p ∨ i = q then center r else if i = r then 1 else f i
      have same : ∀ x ∈ v, g x = f x := by
        intro x hx
        have := hr x hx
        simp [g, show x ≠ p by omega, show x ≠ q by omega, show x ≠ r by omega]
      refine ⟨insert r R,g,⟨?_,?_⟩,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | h
        · simp
        · exact sub (hR h)
      · intro i hi
        rcases Finset.mem_insert.mp hi with h | h
        · subst i
          refine ⟨?_,p,by simp,q,by simp,pq,qr,good,by simp [g],by simp [g]⟩
          simp [g, show r ≠ p by omega, show r ≠ q by omega]
        · obtain ⟨h1,j,hj,k,hk,hjk,hki,h2,h3,h4⟩ := hf i h
          exact ⟨(same i (hR h)).trans h1, j,sub hj,k,sub hk,hjk,hki,h2,
            (same j hj).trans h3,(same k hk).trans h4⟩
      · rw [Finset.sum_insert (show r ∉ R from fun h => away hr (hR h))]
        linarith
    · refine ⟨R,f,⟨fun _ h => sub (hR h),?_⟩,?_⟩
      · intro i hi
        obtain ⟨h1,j,hj,k,hk,hh⟩ := hf i hi
        exact ⟨h1,j,sub hj,k,sub hk,hh⟩
      · have hp0 : 0 < p := by omega
        have hg : (1:ℝ) / r ≤ 1 / (2 * (p:ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2*p ≤ r by omega))
        have he : (1:ℝ) / (2 * (p:ℝ)) = (1 / p) / 2 := by ring
        linarith

private theorem supply (a : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ i ∈ s, Nat.Prime i ∧ a ≤ i) ∧ C < ∑ i ∈ s, (1:ℝ)/i := by
  classical
  by_contra hn
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := C + ∑ i ∈ Finset.range a, (1:ℝ)/i)
  · intro n
    simp only [Set.indicator_apply]
    split <;> positivity
  intro n
  let s := (Finset.range n).filter Nat.Prime
  let t := s \ Finset.range a
  have ht : ∀ i ∈ t, Nat.Prime i ∧ a ≤ i := by
    intro i hi
    simp only [t,s,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,not_lt] at hi
    exact ⟨hi.1.2,hi.2⟩
  have hb : (∑ i ∈ t, (1:ℝ)/i) ≤ C := le_of_not_gt fun h => hn ⟨t,ht,h⟩
  calc
    _ = ∑ i ∈ s, (1:ℝ)/i := by simp [s, Set.indicator_apply, Finset.sum_filter]
    _ ≤ ∑ i ∈ t ∪ Finset.range a, (1:ℝ)/i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        by_cases he : i ∈ Finset.range a <;> simp [t, hi, he]
      · intros; positivity
    _ ≤ _ := by
      rw [Finset.sum_union (by exact Finset.sdiff_disjoint)]
      exact add_le_add_left hb _

private theorem progression (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (f : ℕ → ℕ) (K : ℕ) :
    ∃ A M : ℕ, K < A ∧ 0 < M ∧ ∀ j : ℕ, ∀ p ∈ s, A + M*j ≡ f p [MOD p] := by
  have hpos : ∀ p ∈ s, 0 < p := fun p hp => (hs p hp).pos
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset f id s
    (fun i hi => (hpos i hi).ne') (fun {p} hp {q} hq hne =>
      (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)
  let M := ∏ p ∈ s, p
  have hM : 0 < M := Finset.prod_pos hpos
  refine ⟨m + (K+1)*M, M, ?_, hM, ?_⟩
  · have := Nat.le_mul_of_pos_right (K+1) hM
    omega
  intro j p hp
  have dp : p ∣ M := Finset.dvd_prod_of_mem id hp
  have h1 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dp (K+1))
  have h2 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dp j)
  simpa using ((hm p hp).add h1).add h2

private theorem close_active {n b p : ℕ} (hp : Nat.Prime p) (h : 32 ≤ p)
    (hb : b ≤ 8*p) (hd : p ∣ n-b) : Active n b p := by
  refine ⟨Nat.prime_def.mp hp,hd,?_⟩
  have hk : 5 ≤ p.log2 := by
    by_contra! hx
    have he := (Nat.log2_lt hp.ne_zero (k := 5)).mp hx
    omega
  have lt := (Nat.log2_lt hp.ne_zero (k := p.log2 + 1)).mp (by omega)
  rw [Nat.pow_succ] at lt
  have hm := Nat.mul_le_mul_left (2^p.log2) (Nat.mul_le_mul hk (show 6 ≤ p.log2+1 by omega))
  unfold scale
  rw [Nat.mul_assoc]
  omega

private theorem center_gap {n p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (lo : 32 ≤ p) (pq : p < q) (qr : q < r) (rp : r ≤ 2*p)
    (hn : center r < n) (dp : p ∣ n-center r) (dq : q ∣ n-center r) :
    w (center r) ≤ 3 * loss n (center r) := by
  have hb := center_cases r
  have ap := close_active hp lo (by omega) dp
  have aq := close_active hq (by omega) (by omega) dq
  have h := two_prices ap aq (by omega) (by omega) pq.ne
  have h1 := wmono (show 0 < center r + p by omega) (show center r+p ≤ center r+r by omega)
  have h2 := wmono (show 0 < center r + q by omega) (show center r+q ≤ center r+r by omega)
  have h3 : 2 * w (center r) ≤ 3 * w (center r + r) := by
    have hpos : 0 < center r := by omega
    simp only [w,Nat.cast_add]
    field_simp
    exact_mod_cast (show 2 * (center r + r) ≤ center r * 3 by omega)
  have h4 : pressure n (center r) - w (center r) ≤ loss n (center r) := le_max_right _ _
  linarith

private theorem center_inj {r t : ℕ} (hr : Nat.Prime r) (ht : Nat.Prime t)
    (r2 : 2 < r) (t2 : 2 < t) (he : center r = center t) : r = t := by
  have orr := hr.mod_two_eq_one_iff_ne_two.mpr r2.ne'
  have ott := ht.mod_two_eq_one_iff_ne_two.mpr t2.ne'
  have := center_cases r
  have := center_cases t
  omega

private theorem details {n r : ℕ} (hr : Nat.Prime r) (hr32 : 32 ≤ r)
    (hu : center r < n) (he : n ≡ 1 [MOD 2]) (ht : n ≡ 1 [MOD 3])
    (hnr : n ≡ 1 [MOD r]) :
    Eligible n (center r) ∧ (n-center r)%2 = 1 ∧
      3 ∣ n-1 ∧ 3 ∣ n-center r := by
  have hb := center_cases r
  have h2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr
    fun hd => Nat.prime_two.not_dvd_one ((he.dvd_iff (dvd_refl 2)).mp hd)
  have hc : Nat.Coprime r n := hr.coprime_iff_not_dvd.mpr
    fun hd => hr.not_dvd_one ((hnr.dvd_iff (dvd_refl r)).mp hd)
  have h3 : ¬ 3 ∣ r := (Nat.coprime_primes Nat.prime_three hr).mpr
    (by omega) |> Nat.prime_three.coprime_iff_not_dvd.mp
  have ho : center r % 3 = 1 := by
    have hne : r % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    unfold center
    split <;> omega
  change n % 3 = 1 at ht
  change n % 2 = 1 at he
  refine ⟨⟨by omega, hu, (Nat.coprime_self_sub_left hu.le).mpr ?_⟩,
    by omega, by omega, by omega⟩
  rcases hb with h | h
  · rw [h]; exact Nat.coprime_mul_iff_left.mpr ⟨h2,hc⟩
  · rw [h]; exact Nat.coprime_mul_iff_left.mpr ⟨h2.pow_left 2,hc⟩

/-- Each offset passes the anchor and the parity test. All share one
nontrivial divisor with the translate at offset 1. -/
def FalseCandidate (n b : ℕ) : Prop :=
  1 < b ∧ Eligible n b ∧ (n-b)%2 = 1 ∧ 3 ∣ n-1 ∧ 3 ∣ n-b

theorem excluded {n b : ℕ} {S : ℕ → Prop}
    (h : FalseCandidate n b) (hs : Greedy n S) : ¬ S b :=
  rejected_by_one hs h.1 h.2.1.2.1 h.2.2.2.1 h.2.2.2.2

theorem exclusive {n b c : ℕ} {T : ℕ → Prop}
    (ht : Packing n T) (hb : T b) (hc : T c)
    (h : FalseCandidate n b) (g : FalseCandidate n c) : b = c := by
  by_contra hne
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) h.2.2.2.2 g.2.2.2.2
    (ht.apart b c hb hc hne)

/-- The same fixed finite set works on the entire progression, arbitrarily
far from the beginning of the scan. -/
theorem persistent (C : ℝ) (K : ℕ) :
    ∃ (B : Finset ℕ) (A M : ℕ), K < A ∧ 0 < M ∧
      C < ∑ b ∈ B, (1:ℝ)/b ∧
      ∀ j : ℕ, ∀ b ∈ B, K < b ∧ FalseCandidate (A + M*j) b ∧
        w b ≤ 3 * loss (A + M*j) b := by
  let a := K + 32
  obtain ⟨s,hs,hbig⟩ := supply a (6 * (1/(a:ℝ)) + 24*C)
  obtain ⟨R,f,⟨hR,hf⟩,hsum⟩ :=
    select s a (by unfold a; omega) (fun _ hp => (hs _ hp).2)
  have low : ∀ p ∈ s, 32 ≤ p := by
    intro p hp
    have := (hs p hp).2
    unfold a at this
    omega
  let g := fun p => if p < 32 then 1 else f p
  have hg : ∀ p ∈ s, g p = f p := fun p hp => ite_eq_right (not_lt.mpr (low p hp))
  have hpall : ∀ p ∈ insert 2 (insert 3 s), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | h
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact (hs p h).1
  obtain ⟨A,M,ha,hm,haM⟩ :=
    progression _ hpall g (K + R.sup center)
  have inj : Set.InjOn center ↑R := by
    intro r hr t ht
    exact center_inj (hs r (hR hr)).1 (hs t (hR ht)).1
      (lt_of_lt_of_le (by decide : 2 < 32) (low r (hR hr)))
      (lt_of_lt_of_le (by decide : 2 < 32) (low t (hR ht)))
  refine ⟨R.image center,A,M,by omega,hm,?_,?_⟩
  · rw [Finset.sum_image inj]
    have hh : (∑ r ∈ R, (1:ℝ)/r) ≤ 4 * ∑ r ∈ R, (1:ℝ)/(center r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hl := low r (hR hr)
      have hb := center_cases r
      have hr0 : 0 < r := by omega
      have hc0 : 0 < center r := by omega
      field_simp
      exact_mod_cast (show center r ≤ r * 4 by omega)
    linarith
  · intro j b hb
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hb
    have hr' := hR hr
    have hl := (hs r hr').2
    unfold a at hl
    have hb := center_cases r
    have hu : center r < A + M*j := by
      have := Finset.le_sup (f := center) hr
      omega
    obtain ⟨hfr,p,hp,q,hq,pq,qr,rp,hfp,hfq⟩ := hf r hr
    have eqn : ∀ i ∈ s, A + M*j ≡ f i [MOD i] := by
      intro i hi
      rw [← hg i hi]
      exact haM j i (by simp [hi])
    have dp := eqn p hp
    have dq := eqn q hq
    have dr := eqn r hr'
    rw [hfp] at dp
    rw [hfq] at dq
    rw [hfr] at dr
    have de : A + M*j ≡ 1 [MOD 2] := haM j 2 (by simp)
    have dt : A + M*j ≡ 1 [MOD 3] := haM j 3 (by simp)
    exact ⟨by omega, ⟨by omega, details (hs r hr').1 (low _ hr') hu de dt dr⟩,
      center_gap (hs p hp).1 (hs q hq).1 (low p hp) pq qr rp hu
        ((Nat.modEq_iff_dvd' hu.le).mp dp.symm) ((Nat.modEq_iff_dvd' hu.le).mp dq.symm)⟩

/-- Sum only the spurious offsets after a requested cutoff. Cap the loss
at the individual offset's entire reciprocal weight. -/
noncomputable def overcount (n K : ℕ) : ℝ := by
  classical
  exact ∑ b ∈ (Finset.range n).filter (fun b => K < b ∧ FalseCandidate n b),
    min (1 / (b:ℝ)) (loss n b : ℝ)

/-- No uniform bound survives even capping and removing every fixed prefix. -/
theorem unbounded_rejected_loss (C : ℝ) (K : ℕ) :
    ∃ A M : ℕ, K < A ∧ 0 < M ∧ ∀ j : ℕ, C < overcount (A + M*j) K := by
  classical
  obtain ⟨B,A,M,hA,hM,hB,h⟩ := persistent (3*C) K
  refine ⟨A,M,hA,hM,fun j => ?_⟩
  let n := A + M*j
  let v := fun b : ℕ => min (1 / (b:ℝ)) (loss n b : ℝ)
  have small : ∀ b ∈ B, 1 / (b:ℝ) ≤ 3 * v b := by
    intro b hb
    have hl : (w b : ℝ) ≤ ((3 * loss n b : ℚ) : ℝ) :=
      Rat.cast_le.mpr (h j b hb).2.2
    simp only [w, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_ofNat] at hl
    have h0 : (0:ℝ) ≤ 1 / b := by positivity
    unfold v
    rcases le_total (1 / (b:ℝ)) (loss n b : ℝ) with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; exact hl
  have sub : (∑ b ∈ B, v b) ≤ overcount n K := by
    unfold overcount
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      have hh := h j b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh.2.1.2.1.2.1,hh.1,hh.2.1⟩
    · intro b _ _
      exact le_min (by positivity) (by exact_mod_cast loss_nn n b)
  have hi := Finset.sum_le_sum small
  rw [← Finset.mul_sum] at hi
  change C < overcount n K
  linarith

#print axioms excluded
#print axioms exclusive
#print axioms persistent
#print axioms unbounded_rejected_loss
end Erdos460.Packed.Rejected
