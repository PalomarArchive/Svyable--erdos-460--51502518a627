import research.GenuineGap

/-! Convert a simultaneous exchange into a gap between full reciprocal sums. -/
namespace Erdos460.Packed.Exchange
open Erdos460.Acquisition
open Classical

def mass (F : Finset ℕ) : ℚ := ∑ d ∈ F, w d

theorem total_eq (n : ℕ) (f : ℕ → ℚ) : total n f = ∑ d ∈ Finset.range n, f d := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

variable {n b D K L : ℕ} {F : Finset ℕ} {S : ℕ → Prop}

theorem bill_eq (h : ∀ d ∈ F, d < n) :
    total n (bill (fun d => d ∈ F)) = mass F := by
  rw [total_eq]
  unfold mass bill
  have he : (Finset.range n).filter (fun d => d ∈ F) = F := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun hh => hh.2, fun hd => ⟨h d hd,hd⟩⟩
  refine Finset.sum_congr (s₁ := Finset.range n) rfl (g := fun d => if d ∈ F then w d else 0)
    (fun d _ => ?_) |>.trans ?_
  · by_cases hd : d ∈ F <;> simp [hd]
  · rw [← Finset.sum_filter,he]

/-- The actual column load includes all the short targets even if T also
keeps many other greedy offsets. The dyadic theorem loses at most one. -/
theorem batch_load (B : Batch n b D F) {T : ℕ → Prop} (ht : Packing n T)
    (hi : ∀ d ∈ F, T d) : mass F ≤ load n T b + 1 := by
  have hh := truncate B.pack
  rw [bill_eq (fun d hd => (B.pack.valid d hd).2.1)] at hh
  apply hh.trans
  apply add_le_add_left
  apply mono
  intro d _
  by_cases hd : d ∈ F
  · simp [points,claim,hd,hi d hd,B.hits d hd]
  · simpa only [points,hd,false_and,ite_false] using claim_nn ht b d

theorem removal_cost (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    {R : Finset ℕ} (hr : ∀ a ∈ R, S a ∧ a ≠ b ∧ ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a))
    (hd : 8 ^ (F.card * L) ≤ D) (hf : 0 < F.card) (hl : 0 < L) :
    mass R ≤ w L := by
  have hD := H.pos.trans H.inside
  have hc := tail_card H B hs hr hd hf
  calc
    _ ≤ ∑ _a ∈ R, w D := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha',hne,hc'⟩ := hr a ha
      exact wmono hD (B.far H hs ha' hne hc').1.le
    _ = (R.card : ℚ) / D := by rw [Finset.sum_const,nsmul_eq_mul,w,mul_one_div]
    _ ≤ _ := by
      unfold w
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast hc

/-- A witness records the actual accepted set, a compatible replacement T,
the added targets F and the removed tail R. The exception b is paid once. -/
structure Swap (n b K L : ℕ) (S : ℕ → Prop) (T : ℕ → Prop) (F R : Finset ℕ) : Prop where
  selected : S b
  missing : ¬T b
  packing : Packing n T
  added : ∀ d ∈ F, T d ∧ ¬S d ∧ Hits n b d ∧
    ∀ a, S a → Hits n a d → a = b
  removed : ∀ a ∈ R, K < a ∧ S a ∧ a ≠ b
  exactSet : ∀ a, T a ↔ a ∈ F ∨ (positive S a ∧ a ≠ b ∧ a ∉ R)
  tail : mass R ≤ w L
  accounting : total n (bill T) + w b + mass R = greedyCost n S + mass F

theorem exchange (H : Window n b D) (B : Batch n b D F) (hs : Greedy n S)
    (hk : K ≤ D) (hd : 8 ^ (F.card * L) ≤ D) (hf : 0 < F.card) (hl : 0 < L) :
    ∃ T R, Swap n b K L S T F R := by
  classical
  let G := (Finset.range n).filter (positive S)
  have hg : ∀ a, a ∈ G ↔ positive S a := by
    intro a
    simp only [G,Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => h.2,fun h => ⟨((hs a).mp h.2).1,h⟩⟩
  have hbg := (hg b).mpr ⟨H.pos,H.selected hs⟩
  let R := (G.erase b).filter (fun a => ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a))
  let A := G.erase b \ R
  let T := fun a => a ∈ F ∪ A
  have hr : ∀ a ∈ R, S a ∧ a ≠ b ∧ ∃ d ∈ F, ¬ Nat.Coprime (n-d) (n-a) := by
    intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h1
    exact ⟨((hg a).mp hm).2,hne,h2⟩
  have hA : ∀ a, a ∈ A ↔ positive S a ∧ a ≠ b ∧ a ∉ R := by
    intro a
    simp only [A,Finset.mem_sdiff,Finset.mem_erase,hg]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
  have cross : ∀ d ∈ F, ∀ a ∈ A, Nat.Coprime (n-d) (n-a) := by
    intro d hdf a ha
    by_contra hh
    exact (Finset.mem_sdiff.mp ha).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,d,hdf,hh⟩)
  have ht : Packing n T := by
    constructor
    · intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · exact B.pack.valid a h
      · exact (packed hs).valid a ((hA a).mp h).1
    · intro a d ha hdt hne
      rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp hdt with g | g
      · exact B.pack.apart a d h g hne
      · exact cross a h d g
      · exact (cross d g a h).symm
      · exact (packed hs).apart a d ((hA a).mp h).1 ((hA d).mp g).1 hne
  refine ⟨T,R,H.selected hs,?_,ht,?_,?_,?_,removal_cost H B hs hr hd hf hl,?_⟩
  · intro hb
    rcases Finset.mem_union.mp hb with h | h
    · exact (B.hits b h).1.false
    · exact ((hA b).mp h).2.1 rfl
  · intro d hdf
    exact ⟨Finset.mem_union_left _ hdf, B.rejected H hs hdf, B.hits d hdf,
      fun _ ha hh => B.unique H hs hdf ha hh⟩
  · intro a ha
    obtain ⟨h1,h2,h3⟩ := hr a ha
    exact ⟨lt_of_le_of_lt hk (B.far H hs h1 h2 h3).1,h1,h2⟩
  · intro a
    simp only [T,Finset.mem_union,hA]
  · have dis : Disjoint F A := Finset.disjoint_left.mpr fun a ha ha' =>
      B.rejected H hs ha ((hA a).mp ha').1.2
    have gmass : mass G = greedyCost n S := by
      rw [← actual_cost, ← bill_eq (n := n) (fun d h => ((hs d).mp ((hg d).mp h).2).1)]
      rw [show (fun a => a ∈ G) = positive S from funext fun a => propext (hg a)]
    have eq := Finset.sum_sdiff (f := w)
      (show R ⊆ G.erase b from Finset.filter_subset _ _)
    have er := Finset.sum_erase_add G w hbg
    change total n (bill (fun a => a ∈ F ∪ A)) + _ + _ = _
    rw [bill_eq (fun d h => (ht.valid d h).2.1), ← gmass]
    unfold mass
    rw [Finset.sum_union dis]
    dsimp only [A]
    linarith

end Erdos460.Packed.Exchange
