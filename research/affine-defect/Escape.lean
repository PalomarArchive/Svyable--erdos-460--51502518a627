import Bill

namespace Erdos460.Acquisition.Affine
open Classical

noncomputable def defect (K : Nat) (L : Line) (n D : Nat) :=
  total (List.range' 1 D) (fun q => if Miss L n q then K/q else 0)

theorem total_grows (f : Nat → Nat) {a b : Nat} (hab : a≤b) :
    total (List.range' 1 a) f ≤ total (List.range' 1 b) f := by
  have he := List.range'_append (s:=1) (step:=1) (m:=a) (n:=b-a)
  rw [Nat.add_sub_of_le hab] at he
  unfold total
  rw [← he, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- Arithmetic input only. There is no selected set in this statement.
Each interval may choose a fresh inventory. The same R must work for
every starting point Z. K can always be taken arbitrarily large. -/
def Supply (L : Line) (B C R : Nat) : Prop :=
  ∀ Z : Nat, ∃ D K₀ : Nat, Z<D ∧ ∀ n K : Nat, D<n → K₀≤K →
    defect K L n D ≤ B*K → R*(defect K L n D - defect K L n Z) ≤ K →
    ∃ (d : Nat → Nat) (ps qs : List Nat), ps.Nodup ∧
      (∀ p ∈ ps, Row L n D p (d p)) ∧
      (∀ p ∈ ps, ∀ q, Hit L n (d p) q → q ∈ qs) ∧
      C*K + losses K L n d ps qs < total ps (price K)

/-- Cheap actual prefixes force fresh reciprocal exceptional mass
repeatedly. Both bounds are always tested at the same n and K. -/
theorem iterate_defect {L : Line} {B C R : Nat} (supply : Supply L B C R)
    (j : Nat) : ∃ D K₀ : Nat, ∀ n K : Nat, D<n → K₀≤K →
    ∀ S, Greedy n S → RootFree L S → defect K L n D ≤ B*K →
    prefixCost K D S ≤ C*K → j*K ≤ R*defect K L n D := by
  induction j with
  | zero =>
    refine ⟨0,0,?_⟩
    intros
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨Z,K₁,prev⟩ := ih
    obtain ⟨D,K₂,hZD,next⟩ := supply Z
    refine ⟨D,max K₁ K₂,?_⟩
    intro n K hn hk S g hf hB hC
    have hd : defect K L n Z ≤ defect K L n D := total_grows _ (by omega)
    have hp : prefixCost K Z S ≤ prefixCost K D S := total_grows _ (by omega)
    have old := prev n K (by omega) (by omega) S g hf (by omega) (by omega)
    by_cases hsmall : R*(defect K L n D - defect K L n Z) ≤ K
    · obtain ⟨d,ps,qs,hnd,hr,hq,hbig⟩ := next n K hn (by omega) hB hsmall
      have := affine_bill g hf hn K d ps qs hnd hr hq
      omega
    · have hmul := Nat.mul_le_mul_left R hd
      rw [Nat.mul_sub] at hsmall
      rw [Nat.succ_mul]
      omega

/-- Conditional uniform exclusion for *all* moving sets of defects.
Only the prime inventory estimate Supply remains an input. -/
theorem uniform_escape {L : Line} {B C R : Nat} (supply : Supply L B C R) :
    ∃ D K₀ : Nat, ∀ n K : Nat, D<n → K₀≤K → ∀ S, Greedy n S →
      defect K L n D ≤ B*K → prefixCost K D S ≤ C*K →
      ∃ e, S e ∧ val L e = L.v := by
  obtain ⟨D,K₀,h⟩ := iterate_defect supply (R*B+1)
  refine ⟨D,K₀+1,?_⟩
  intro n K hn hk S g hB hC
  by_cases he : ∃ e, S e ∧ val L e = L.v
  · exact he
  · have hf : RootFree L S := fun e hs hv => he ⟨e,hs,hv⟩
    have hi := h n K hn (by omega) S g hf hB hC
    rw [Nat.succ_mul, Nat.mul_assoc] at hi
    have := Nat.mul_le_mul_left R hB
    omega

/-- The same finite cutoff controls every longer prefix at the same
endpoint. The last offset n-1 is allowed. -/
theorem moving_cutoff {L : Line} {B C R : Nat} (supply : Supply L B C R) :
    ∃ D K₀ : Nat, ∀ n H K : Nat, D≤H → H<n → K₀≤K → ∀ S,
      Greedy n S → RootFree L S → defect K L n H ≤ B*K →
      C*K < prefixCost K H S := by
  obtain ⟨D,K₀,h⟩ := uniform_escape supply
  refine ⟨D,K₀,?_⟩
  intro n H K hDH hn hk S g hf hB
  apply Nat.lt_of_not_ge
  intro hC
  have hd : defect K L n D ≤ defect K L n H := total_grows _ hDH
  have hp : prefixCost K D S ≤ prefixCost K H S := total_grows _ hDH
  obtain ⟨e,hs,he⟩ := h n K (by omega) hk S g (by omega) (by omega)
  exact hf e hs he

#print axioms total_grows
#print axioms iterate_defect
#print axioms uniform_escape
#print axioms moving_cutoff
end Erdos460.Acquisition.Affine
