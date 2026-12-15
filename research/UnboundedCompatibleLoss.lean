import research.GreedyExchange

/-! Genuine greedy loss and full compatible exchange at the same n. -/
namespace Erdos460.Packed.Exchange
open Erdos460.Acquisition
open Classical

variable {n b D K L : ℕ} {S T : ℕ → Prop} {F R : Finset ℕ}

theorem targets_heavy (b : ℕ) (Y : ℚ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ b < p) ∧
      Y < mass (s.image (target b)) := by
  let m := b + b.factorial
  have hfac := Nat.factorial_pos b
  have hm : 0 < m := by unfold m; omega
  obtain ⟨s,hs,h⟩ := Rejected.supply (b+1) ((m:ℝ)*(Y:ℝ))
  have inj : Function.Injective (target b) := by
    intro p q he
    exact Nat.eq_of_mul_eq_mul_left hfac (Nat.add_left_cancel he)
  refine ⟨s,fun p hp => ⟨(hs p hp).1,(hs p hp).2⟩,?_⟩
  unfold mass
  rw [Finset.sum_image inj.injOn]
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [Rat.cast_sum, ← mul_lt_mul_iff_right₀ (show (0:ℝ) < m by positivity),Finset.mul_sum]
  refine lt_of_lt_of_le h (Finset.sum_le_sum fun p hp => ?_)
  have hp0 := (hs p hp).1.pos
  have ht : 0 < target b p := Nat.zero_lt_of_lt (target_gt b (hs p hp).1)
  have hle : target b p ≤ m*p := by
    unfold target m
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right b hp0) _
  simp only [w,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hle

/-- The chosen batch can be held fixed while the cutoff D is increased. -/
theorem heavy_window (hb : 0 < b) (K L : ℕ) (Y : ℚ) :
    ∃ n D F, Window n b D ∧ K ≤ D ∧ 8 ^ (F.card * L) ≤ D ∧
      Batch n b D F ∧ Y < mass F := by
  obtain ⟨s,hs,hm⟩ := targets_heavy b Y
  let F := s.image (target b)
  let Z := K + b + 1 + F.sup id + 8 ^ (F.card * L)
  let D := Z * b.factorial
  have hZ : Z ≤ D := Nat.le_mul_of_pos_right Z (Nat.factorial_pos b)
  unfold Z at hZ
  have hpow := Nat.zero_le (8 ^ (F.card * L))
  obtain ⟨n,H⟩ := window_exists hb (show b < D by omega) (dvd_mul_left b.factorial Z)
  refine ⟨n,D,F,H,by omega,by omega,H.batch s ?_,hm⟩
  intro p hp
  have h : target b p ≤ F.sup id :=
    Finset.le_sup (f := id) (show target b p ∈ F from Finset.mem_image_of_mem _ hp)
  exact ⟨(hs p hp).1,(hs p hp).2,by omega⟩

/-- A single selected missing owner forces the actual Cap to pay its loss.
The same singleton works for every closed choice of possible replacements. -/
theorem loss_le_cap {U : ℕ → Prop} {E : ℚ}
    (hs : Greedy n S) (ht : Packing n T) (hb : positive S b) (hnt : ¬T b)
    (hu : Closed n T U) (hc : Cap n T U E) : loss n b ≤ E := by
  have hbn := ((hs b).mp hb.2).1
  let B := fun a => a = b
  have bp : Packing n B := by
    constructor
    · intro a ha
      rw [show a = b from ha]
      exact (packed hs).valid b hb
    · intro a d ha hd hne
      exact (hne (Eq.trans ha (Eq.symm hd))).elim
  have he := hc B bp (by
    intro a ha
    rw [show a = b from ha]
    exact ⟨hnt,forced_open hs ht hu b hb hnt⟩)
  rw [single hbn] at he
  · simpa only [show B b from rfl,ite_true] using he
  · intro a _ hne
    exact ite_eq_right hne

/-- For ANY specified positive b, even after any prescribed cutoff K for the
endpoint, the true greedy set has an arbitrarily profitable replacement.
All displaced offsets except b lie above K and cost at most 1/L together.
The column load itself, the arithmetic loss and every compatible budget
are large on this very endpoint. -/
theorem genuine_exchange (hb : 0 < b) (K : ℕ) (hl : 0 < L) (C : ℚ) :
    ∃ n > K, ∀ S, Greedy n S →
      ∃ T F R, Swap n b K L S T F R ∧
        greedyCost n S + C < total n (bill T) ∧
        w b + C < load n T b ∧ C < loss n b ∧
        ∀ U E, Closed n T U → Cap n T U E → C < E := by
  let Y := max C 0 + w b + w L + 1
  have hp := wpos hb
  have hL := wpos hl
  have hC : C ≤ max C 0 := le_max_left _ _
  have hy : 0 ≤ Y := by
    have : (0:ℚ) ≤ max C 0 := le_max_right _ _
    unfold Y
    linarith
  obtain ⟨n,D,F,H,hK,hd,B,hF⟩ := heavy_window hb K L Y
  refine ⟨n,lt_of_le_of_lt hK H.large,?_⟩
  intro S hs
  have hf : 0 < F.card := by
    by_contra! he
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    rw [h0, mass, Finset.sum_empty] at hF
    exact (not_lt.mpr hy) hF
  obtain ⟨T,R,X⟩ := exchange H B hs hK hd hf hl
  have ht := batch_load B X.packing (fun d hd' => (X.added d hd').1)
  unfold Y at hF
  have hload : w b + C < load n T b := by linarith
  have hLoss : C < loss n b := by
    have h := load_le_pressure X.packing X.missing
    exact lt_of_lt_of_le (by linarith : C < pressure n b - w b) (le_max_right _ _)
  exact ⟨T,F,R,X,by linarith [X.accounting, X.tail],hload,hLoss,
    fun _ _ hu hc => hLoss.trans_le
      (loss_le_cap hs X.packing ⟨hb,X.selected⟩ X.missing hu hc)⟩

/-- Failure of a uniform additive approximation, stated without loss or cap. -/
theorem unbounded_greedy_gap (C : ℚ) (K : ℕ) :
    ∃ n > K, ∀ S, Greedy n S → ∃ T, Packing n T ∧
      greedyCost n S + C < total n (bill T) := by
  obtain ⟨n,hn,h⟩ := genuine_exchange (b := K+1) (by omega) K (L := 1) (by decide) C
  refine ⟨n,hn,?_⟩
  intro S hs
  obtain ⟨T,_,_,X,he,_⟩ := h S hs
  exact ⟨T,X.packing,he⟩

/-- Explicit negation of the uniform compatible loss bound, even allowing
the closed set to be chosen after seeing the competitor. -/
theorem no_uniform_cap :
    ¬ ∃ C : ℚ, ∀ n ≥ 2, ∀ T, Packing n T → ∃ U, Closed n T U ∧ Cap n T U C := by
  rintro ⟨C,h⟩
  obtain ⟨n,hn,hg⟩ := genuine_exchange (b := 1) (by decide) 2 (L := 1) (by decide) C
  obtain ⟨T,_,_,X,_,_,_,hc⟩ := hg _ (selected_greedy n)
  obtain ⟨U,hu,he⟩ := h n hn.le T X.packing
  exact (lt_irrefl C) (hc U C hu he)

/-- Changing to a near-optimal packing cannot restore a uniform cap. At the
same n *every* packing within A of the supremum forces E above C. -/
theorem near_optimal_obstruction (C A : ℚ) (K : ℕ) :
    ∃ n > K, ∀ T, Packing n T →
      (∀ V, Packing n V → total n (bill V) ≤ total n (bill T) + A) →
      ∀ U E, Closed n T U → Cap n T U E → C < E := by
  obtain ⟨n,hn,h⟩ := unbounded_greedy_gap (C + A + 1) K
  have hs := selected_greedy n
  obtain ⟨V,hv,hgap⟩ := h _ hs
  refine ⟨n,hn,?_⟩
  intro T ht hmax U E hu hc
  have bound := comparison hs ht hu hc
  linarith [hmax V hv]

#print axioms Window.selected
#print axioms Batch.unique
#print axioms tail_card
#print axioms exchange
#print axioms genuine_exchange
#print axioms unbounded_greedy_gap
#print axioms no_uniform_cap
#print axioms near_optimal_obstruction
end Erdos460.Packed.Exchange
