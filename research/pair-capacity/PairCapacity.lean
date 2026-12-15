import DelayOwnership

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.PairCapacity
open Erdos460.DelayOwnership

/-- One eligible rejected mark incident to both a past and a future factor. -/
def Hit (n a t q p d : Nat) : Prop :=
  a < d ∧ d < t ∧ Nat.Coprime (n-d) n ∧ q ∣ n-d ∧ p ∣ n-d

private theorem eligible_odd {n d : Nat} (he : 2 ∣ n)
    (hc : Nat.Coprime (n-d) n) : d % 2 = 1 := by
  by_cases hd : d % 2 = 1
  · exact hd
  have hdiv : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  have hh := Nat.dvd_gcd (Nat.dvd_sub he hdiv) he
  rw [hc] at hh
  have := Nat.le_of_dvd (by decide : 0 < 1) hh
  omega

private theorem factor_odd {n x q : Nat} (he : 2 ∣ n)
    (hc : Nat.Coprime (n-x) n) (hq : q ∣ n-x) : Nat.Coprime 2 q :=
  (Nat.Coprime.coprime_dvd_right he (Nat.Coprime.coprime_dvd_left hq hc)).symm

private theorem stride_dvd {n x y q : Nat} (hxy : x ≤ y) (hyn : y ≤ n)
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hq2 : Nat.Coprime 2 q)
    (hqx : q ∣ n-x) (hqy : q ∣ n-y) : 2*q ∣ y-x := by
  have hq : q ∣ y-x := by
    have hh := Nat.dvd_sub hqx hqy
    rwa [show (n-x)-(n-y)=y-x by omega] at hh
  exact hq2.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega)) hq

/-- Both causal directions consume distance; eligibility alone is not enough. -/
theorem hit_window {n a t q p d : Nat} {B : Nat → Prop}
    (h : Saturated n B) (he : 2 ∣ n) (ha0 : 0 < a) (htn : t < n)
    (ha : B a) (ht : B t) (_hq : 1 < q) (_hp : 1 < p)
    (hqa : q ∣ n-a) (hpt : p ∣ n-t) (hd : Hit n a t q p d) :
    a+2*q ≤ d ∧ d+2*p ≤ t := by
  obtain ⟨had,hdt,hdc,hqd,hpd⟩ := hd
  have hac := (h a ha0 (by omega)).mp ha 0 ha0 (Or.inl rfl)
  have htc := (h t (by omega) htn).mp ht 0 (by omega) (Or.inl rfl)
  rw [Nat.sub_zero] at hac htc
  have h1 := stride_dvd (by omega : a ≤ d) (by omega : d ≤ n)
    (eligible_odd he hac) (eligible_odd he hdc) (factor_odd he hac hqa) hqa hqd
  have h2 := stride_dvd (by omega : d ≤ t) (by omega : t ≤ n)
    (eligible_odd he hdc) (eligible_odd he htc) (factor_odd he htc hpt) hpd hpt
  have h1' := Nat.le_of_dvd (by omega : 0 < d-a) h1
  have h2' := Nat.le_of_dvd (by omega : 0 < t-d) h2
  omega

/-- Actual owners are disjoint, so the entire pair has stride 2pq, not
just the maximum of its two single-column strides. -/
theorem hit_pair_stride {n a t q p d e : Nat} {B : Nat → Prop}
    (h : Saturated n B) (he : 2 ∣ n) (_ha0 : 0 < a) (htn : t < n)
    (ha : B a) (ht : B t) (hqa : q ∣ n-a) (hpt : p ∣ n-t)
    (hd : Hit n a t q p d) (he' : Hit n a t q p e) (hde : d ≤ e) :
    2*(q*p) ∣ e-d := by
  obtain ⟨had,hdt,hdc,hqd,hpd⟩ := hd
  obtain ⟨_,het,hec,hqe,hpe⟩ := he'
  have hca := (h t (by omega) htn).mp ht a (by omega) (Or.inr ha)
  have hpq : Nat.Coprime q p :=
    (Nat.Coprime.coprime_dvd_right hqa (Nat.Coprime.coprime_dvd_left hpt hca)).symm
  have h2qp := (factor_odd he hdc hqd).mul_right (factor_odd he hdc hpd)
  exact stride_dvd hde (by omega) (eligible_odd he hdc) (eligible_odd he hec) h2qp
    (hpq.mul_dvd_of_dvd_of_dvd hqd hpd) (hpq.mul_dvd_of_dvd_of_dvd hqe hpe)

/-- If a causal pair occurs at all, its owner separation must pay both strides. -/
theorem owner_gap {n a t q p d : Nat} {B : Nat → Prop}
    (h : Saturated n B) (he : 2 ∣ n) (ha0 : 0 < a) (htn : t < n)
    (ha : B a) (ht : B t) (hq : 1 < q) (hp : 1 < p)
    (hqa : q ∣ n-a) (hpt : p ∣ n-t) (hd : Hit n a t q p d) :
    2*(q+p) ≤ t-a := by
  have hw := hit_window h he ha0 htn ha ht hq hp hqa hpt hd
  omega

/-- Finite packing lemma: a strictly spaced list fits in its interval. -/
private theorem spaced_list {xs : List Nat} {lo hi s : Nat}
    (hlo : lo ≤ hi) (hb : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (hs : xs.Pairwise (fun x y => x+s ≤ y)) :
    (xs.length-1)*s ≤ hi-lo := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hx := hb x (by simp)
      have hy := hb y (by simp)
      have hp := List.pairwise_cons.mp hs
      have hxy := hp.1 y (by simp)
      have htail : ∀ z ∈ y::ys, y ≤ z ∧ z ≤ hi := by
        intro z hz
        have hzhi := (hb z (List.mem_cons_of_mem x hz)).2
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨Nat.le_refl _, hzhi⟩
        · exact ⟨Nat.le_trans (Nat.le_add_right _ _) ((List.pairwise_cons.mp hp.2).1 z hz'),hzhi⟩
      have hh := ih hy.2 htail hp.2
      simp only [List.length_cons, Nat.add_sub_cancel] at hh ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Pair-multiplicity budget over arbitrary chosen eligible hits. This is a
pointwise arithmetic bound, not an asymptotic mass estimate. -/
theorem pair_capacity {n a t q p : Nat} {B : Nat → Prop} {xs : List Nat}
    (h : Saturated n B) (he : 2 ∣ n) (ha0 : 0 < a) (htn : t < n)
    (ha : B a) (ht : B t) (hq : 1 < q) (hp : 1 < p)
    (hqa : q ∣ n-a) (hpt : p ∣ n-t)
    (hh : ∀ d ∈ xs, Hit n a t q p d) (hs : xs.Pairwise (· < ·))
    (hne : xs ≠ []) :
    2*(q+p) + (xs.length-1)*(2*(q*p)) ≤ t-a := by
  have hex : ∃ d, d ∈ xs := by
    cases xs with
    | nil => contradiction
    | cons x ys => exact ⟨x,by simp⟩
  obtain ⟨d,hd⟩ := hex
  have hw := hit_window h he ha0 htn ha ht hq hp hqa hpt (hh d hd)
  have hb : ∀ x ∈ xs, a+2*q ≤ x ∧ x ≤ t-2*p := by
    intro x hx
    have hwin := hit_window h he ha0 htn ha ht hq hp hqa hpt (hh x hx)
    omega
  have hspace : xs.Pairwise (fun x y => x+2*(q*p) ≤ y) := by
    apply List.Pairwise.imp_of_mem _ hs
    intro x y hx hy hxy
    have hdiv := hit_pair_stride h he ha0 htn ha ht hqa hpt (hh x hx) (hh y hy) (by omega)
    have hl := Nat.le_of_dvd (by omega : 0 < y-x) hdiv
    omega
  have hc := spaced_list (by omega : a+2*q ≤ t-2*p) hb hspace
  omega

/-- A repeated owner pair is possible; the stride 66 is attained. -/
theorem arithmetic_reuse_control :
    Hit 106 1 95 3 11 7 ∧ Hit 106 1 95 3 11 73 ∧
    ¬ Hit 106 1 95 3 11 71 ∧
    2*(3+11) + (2-1)*(2*(3*11)) = 95-1 := by
  unfold Hit
  decide

end Erdos460.PairCapacity
#print axioms Erdos460.PairCapacity.hit_window
#print axioms Erdos460.PairCapacity.hit_pair_stride
#print axioms Erdos460.PairCapacity.owner_gap
#print axioms Erdos460.PairCapacity.pair_capacity
#print axioms Erdos460.PairCapacity.arithmetic_reuse_control
