import research.UnboundedCompatibleLoss

/-! Greedy cost through every fixed power of the logarithm. -/
namespace Erdos460.Packed.Exchange
open Erdos460.Acquisition
open Classical

def harm (m : ℕ) : ℚ := ∑ i ∈ Finset.range m, w (i+1)

lemma harm_pos {m : ℕ} (hm : 0 < m) : 0 < harm m :=
  Finset.sum_pos (fun _ _ => wpos (by omega)) ⟨0,Finset.mem_range.mpr hm⟩

lemma harm_mul (m r : ℕ) (hm : 0 < m) :
    harm (m*(r+1)) ≤ harm m + harm r := by
  induction r with
  | zero => simp [harm]
  | succ r ih =>
      unfold harm at *
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ _ r, ← add_assoc]
      apply add_le_add ih
      calc
        _ ≤ ∑ _i ∈ Finset.range m, w (m*(r+1)) := by
          apply Finset.sum_le_sum
          intro i _
          unfold w
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show m*(r+1) ≤ m*(r+1)+i+1 by omega)
        _ = w (r+1) := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,w,Nat.cast_mul]
          field_simp

variable {n D : ℕ} {S : ℕ → Prop}

lemma Window.rough (H : Window n 1 D) (hs : Greedy n S)
    {d k : ℕ} (hd : S d) (hd1 : 1 < d) (hk : 0 < k) (hkD : k ≤ D) :
    Nat.Coprime k (d-1) := by
  by_contra h
  obtain ⟨q,hq,hkq,hdq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hqD := (Nat.le_of_dvd hk hkq).trans hkD
  have hqn := (H.factors q hq hqD).mpr hq.one_lt
  have hdn := ((hs d).mp hd).1
  have hh := Nat.dvd_sub hqn hdq
  rw [show n-1-(d-1) = n-d by omega] at hh
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hh,hqn⟩)
    (((hs d).mp hd).2 1 hd1 (H.selected hs))

lemma harm_pow (D A : ℕ) (hD : 0 < D) :
    harm (D^(A+1)) ≤ (A+1 : ℚ) * harm D := by
  induction A with
  | zero => simp
  | succ a ih =>
    have ht := harm_mul D (D^(a+1)-1) hD
    rw [Nat.sub_add_cancel (show 1 ≤ D^(a+1) from Nat.pow_pos hD), ← pow_succ'] at ht
    have le : harm (D^(a+1)-1) ≤ harm (D^(a+1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        (fun _ _ _ => (wpos (by omega)).le)
    push_cast
    linarith

def indexPair (z : ℕ × ℕ) := (z.1-1)*(z.2+1)-1

lemma Window.product_bound (H : Window n 1 D) (hs : Greedy n S)
    (A : ℕ) (E : Finset ℕ) (he : ∀ d ∈ E, S d ∧ 1 < d ∧ d-1 ≤ D^A) :
    (∑ d ∈ E, w (d-1)) * harm D ≤ harm (D^(A+1)) := by
  let P := E ×ˢ Finset.range D
  have spec : ∀ z ∈ P, 0 < z.1-1 ∧ z.2+1 ≤ D ∧
      indexPair z + 1 = (z.1-1)*(z.2+1) := by
    rintro ⟨d,i⟩ hz
    obtain ⟨hd,hi⟩ := Finset.mem_product.mp hz
    have ht := (he d hd).2.1
    have hpos : 0 < d-1 := by omega
    exact ⟨hpos,Finset.mem_range.mp hi,Nat.sub_add_cancel (Nat.mul_pos hpos (Nat.succ_pos i))⟩
  have divides : ∀ x ∈ P, ∀ y ∈ P, indexPair x = indexPair y → x.2+1 ∣ y.2+1 := by
    intro x hx y hy eq
    obtain ⟨hd,ht,_⟩ := he _ (Finset.mem_product.mp hy).1
    apply (H.rough hs hd ht (Nat.succ_pos x.2) (spec x hx).2.1).dvd_of_dvd_mul_left
    rw [← (spec y hy).2.2, ← eq, (spec x hx).2.2]
    exact dvd_mul_left _ _
  have inj : Set.InjOn indexPair P := by
    intro x hx y hy eq
    have hi := Nat.dvd_antisymm (divides x hx y hy eq) (divides y hy x hx eq.symm)
    have hh := (spec x hx).2.2
    rw [eq,(spec y hy).2.2,hi] at hh
    have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos y.2) hh
    have := (spec x hx).1
    have := (spec y hy).1
    exact Prod.ext (by omega) (by omega)
  have sub : P.image indexPair ⊆ Finset.range (D^(A+1)) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    rw [pow_succ]
    exact Nat.lt_of_succ_le ((spec x hx).2.2.le.trans
      (Nat.mul_le_mul (he _ (Finset.mem_product.mp hx).1).2.2 (spec x hx).2.1))
  calc
    _ = ∑ i ∈ P.image indexPair, w (i+1) := by
      rw [Finset.sum_image inj]
      unfold harm P
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(spec (d,i) (Finset.mem_product.mpr ⟨hd,hi⟩)).2.2]
      simp [w, mul_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (wpos (by omega)).le)

/-- Uniform in the exponent, with no n-dependent error. -/
theorem Window.prefix_bound (H : Window n 1 D) (hs : Greedy n S)
    (A X : ℕ) (hx : X ≤ D^A + 1) :
    greedyCost X S ≤ (A:ℚ) + 2 := by
  let E := (Finset.range X).filter (fun d => 1 < d ∧ S d)
  have he : ∀ d ∈ E, S d ∧ 1 < d ∧ d-1 ≤ D^A := by
    intro d hd
    obtain ⟨h,ht,hS⟩ := Finset.mem_filter.mp hd
    have := Finset.mem_range.mp h
    exact ⟨hS,ht,by omega⟩
  have hp := H.inside
  have hb := (H.product_bound hs A E he).trans (harm_pow D A (by omega))
  have ht := (mul_le_mul_iff_left₀ (harm_pos (show 0 < D by omega))).mp hb
  rw [← actual_cost, total_eq]
  calc
    _ ≤ ∑ d ∈ Finset.range X, ((if d = 1 then (1:ℚ) else 0) +
        (if 1 < d ∧ S d then w (d-1) else 0)) := by
      apply Finset.sum_le_sum
      intro d _
      by_cases hd : d = 1
      · subst d
        simp [bill,positive,H.selected hs,w]
      by_cases h : 1 < d ∧ S d
      · have := h.1
        simp only [bill,ite_eq_left (show positive S d from ⟨by omega,h.2⟩),
          ite_eq_right hd,ite_eq_left h,zero_add]
        unfold w
        apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < d-1 by omega)
        · exact_mod_cast Nat.sub_le d 1
      · have hn : ¬positive S d := fun hh => h ⟨by have := hh.1; omega,hh.2⟩
        simp [bill,hn,h,hd]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_filter]
      unfold E at ht
      split <;> linarith

lemma Window.polylog (H : Window n 1 D) (hs : Greedy n S) (a : ℕ) :
    greedyCost ((Nat.log 8 n)^a + 1) S ≤ (a:ℚ) + 2 := by
  have hn := H.large
  have h := H.height
  have hp : 0 < 8^D := by positivity
  have he : n < 8^(D+1) := by rw [pow_succ]; omega
  have hl : Nat.log 8 n ≤ D := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) he)
  exact H.prefix_bound hs a _ (Nat.add_le_add_right (Nat.pow_le_pow_left hl a) 1)

/-- Even arbitrarily slow divergent windows contain the whole profitable
batch. The prefix bound holds simultaneously at every exponent. -/
theorem slow_exchange (f : ℕ → ℕ) (hf : ∀ M, ∃ k, ∀ t > k, M ≤ f t)
    (K L : ℕ) (hl : 0 < L) (C : ℚ) :
    ∃ n > K, ∀ S, Greedy n S →
      (∀ a : ℕ, greedyCost ((Nat.log 8 n)^a + 1) S ≤ (a:ℚ) + 2) ∧
      ∃ T F R, Swap n 1 K L S T F R ∧ (∀ d ∈ F, d ≤ f n) ∧
        C < mass F ∧ greedyCost n S + C < total n (bill T) := by
  let Y := max C 0 + w 1 + w L
  obtain ⟨s,hs,hm⟩ := targets_heavy 1 Y
  let F := s.image (target 1)
  obtain ⟨k,hk⟩ := hf (F.sup id)
  have hpow := Nat.zero_le (8^(F.card * L))
  let D := K + k + 2 + F.sup id + 8^(F.card * L)
  obtain ⟨n,H⟩ := window_exists (b := 1) (D := D) (by decide)
    (by unfold D; omega) (by simp)
  have hn := H.large
  have hd : 8^(F.card * L) ≤ D := by unfold D; omega
  have hmax : F.sup id ≤ D := by unfold D; omega
  have hkD : K ≤ D := by unfold D; omega
  have hsmall := hk n (by unfold D at hn; omega)
  have B : Batch n 1 D F := by
    apply H.batch s
    intro p hp
    have h : target 1 p ≤ F.sup id :=
      Finset.le_sup (f := id) (show target 1 p ∈ F from Finset.mem_image_of_mem _ hp)
    exact ⟨(hs p hp).1,(hs p hp).2,h.trans hmax⟩
  have hmass : Y < mass F := hm
  have h1 := wpos (show 0 < 1 by decide)
  have hL := wpos hl
  have hC : C ≤ max C 0 := le_max_left _ _
  have h0 : 0 ≤ max C 0 := le_max_right _ _
  unfold Y at hmass
  have hpos : 0 < F.card := by
    by_contra! h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h),mass,Finset.sum_empty] at hmass
    linarith
  refine ⟨n,hkD.trans_lt hn,?_⟩
  intro S hg
  obtain ⟨T,R,X⟩ := exchange H B hg hkD hd hpos hl
  exact ⟨H.polylog hg,T,F,R,X,fun d hd' => (Finset.le_sup (f := id) hd').trans hsmall,
    by linarith,by linarith [X.accounting,X.tail]⟩

/-- A compatible batch inside any divergent cutoff beats the greedy
prefix by any requested factor, while its exchange improves the full sum. -/
theorem prefix_separation (f : ℕ → ℕ) (hf : ∀ M, ∃ k, ∀ t > k, M ≤ f t)
    (K A M : ℕ) :
    ∃ n > K, ∀ S, Greedy n S →
      ∃ T F R, Swap n 1 K 1 S T F R ∧ (∀ d ∈ F, d ≤ f n) ∧
        (M:ℚ) * greedyCost ((Nat.log 8 n)^A + 1) S < mass F ∧
        greedyCost n S + M < total n (bill T) := by
  obtain ⟨n,hn,h⟩ := slow_exchange f hf K 1 (by decide) ((M:ℚ)*(A+2))
  refine ⟨n,hn,?_⟩
  intro S hs
  obtain ⟨hp,T,F,R,X,ht,hm,hg⟩ := h S hs
  have hM : (0:ℚ) ≤ M := by positivity
  have ha : (1:ℚ) ≤ A + 2 := by
    have : (0:ℚ) ≤ A := by positivity
    linarith
  have hc := mul_le_mul_of_nonneg_left ha hM
  exact ⟨T,F,R,X,ht,(mul_le_mul_of_nonneg_left (hp A) hM).trans_lt hm,by linarith⟩

#print axioms prefix_separation
#print axioms Window.product_bound
#print axioms Window.prefix_bound
#print axioms Window.polylog
#print axioms slow_exchange

end Erdos460.Packed.Exchange
