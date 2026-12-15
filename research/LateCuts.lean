import research.ScaleReuse

/-! Joint tests for all groups of late owners in one anchored history. -/
namespace Erdos460.Packed.Reuse.Cut
open Erdos460.Acquisition
open Classical

abbrev SetN := Nat → Prop
abbrev Weight := Nat → Rat

def sub (U T : SetN) := ∀ d, U d → T d
def minus (T U : SetN) : SetN := fun d => T d ∧ ¬ U d
def join (U V : SetN) : SetN := fun d => U d ∨ V d

noncomputable def pay (n : Nat) (c : Weight) (U : SetN) :=
  total n (fun a => if U a then c a else 0)

noncomputable def mass (n : Nat) (T : SetN) := total n (bill T)

variable {n : Nat} {U V T S : SetN} {c : Weight}

theorem pay_mono (hc : ∀ a, 0 ≤ c a) (h : sub U V) : pay n c U ≤ pay n c V := by
  apply mono
  intro a _
  by_cases hu : U a
  · simp [hu,h a hu]
  · simp only [hu,ite_false]
    split
    · exact hc a
    · exact Rat.le_refl

theorem pay_split (h : sub U V) :
    pay n c V = pay n c U + pay n c (minus V U) := by
  unfold pay
  rw [← add]
  apply eqsum
  intro a _
  by_cases hu : U a
  · simp [minus,hu,h a hu,Rat.add_zero]
  · simp [minus,hu,Rat.zero_add]

theorem mass_split (h : sub U V) :
    mass n V = mass n U + mass n (minus V U) := pay_split (c := w) h

theorem mass_mono (h : sub U V) : mass n U ≤ mass n V :=
  mono fun d _ => bill_sub (h d)

theorem mass_nn (n : Nat) (T : SetN) : 0 ≤ mass n T :=
  nonneg fun _ _ => bill_nn _ _

/-- Maximize any rational objective over the subsets of a bounded set. -/
theorem finite_max (n : Nat) (T : SetN) (ht : ∀ d, T d → d < n)
    (f : SetN → Rat) : ∃ U, sub U T ∧ ∀ V, sub V T → f V ≤ f U := by
  induction n generalizing T f with
  | zero =>
    refine ⟨T,fun _ h => h,?_⟩
    intro V hv
    have e : V = T := funext fun d => propext ⟨hv d,fun h => by have := ht d h; omega⟩
    rw [e]
    exact Rat.le_refl
  | succ n ih =>
    let D : SetN := fun d => T d ∧ d < n
    have hd : ∀ d, D d → d < n := fun _ h => h.2
    obtain ⟨A,ha,ma⟩ := ih D hd f
    have hat : sub A T := fun d h => (ha d h).1
    have no : ∀ V, sub V T → ¬ V n → f V ≤ f A := by
      intro V hv hn
      apply ma V
      intro d h
      have := ht d (hv d h)
      have he : d ≠ n := fun e => hn (e ▸ h)
      exact ⟨hv d h,by omega⟩
    by_cases hn : T n
    · let ins := fun (V : SetN) (d : Nat) => V d ∨ d = n
      obtain ⟨B,hb,mb⟩ := ih D hd (fun V => f (ins V))
      have hbt : sub (ins B) T := by
        intro d h
        rcases h with h|rfl
        · exact (hb d h).1
        · exact hn
      have yes : ∀ V, sub V T → V n → f V ≤ f (ins B) := by
        intro V hv h
        let W : SetN := fun d => V d ∧ d < n
        have e : ins W = V := by
          funext d
          apply propext
          constructor
          · rintro (hd'|rfl)
            · exact hd'.1
            · exact h
          · intro hd'
            have := ht d (hv d hd')
            by_cases he : d = n
            · exact Or.inr he
            · exact Or.inl ⟨hd',by omega⟩
        rw [← e]
        exact mb W (fun d hh => ⟨hv d hh.1,hh.2⟩)
      rcases (@Rat.le_total (f A) (f (ins B))) with h|h
      · exact ⟨ins B,hbt,fun V hv => if h' : V n then yes V hv h'
          else Rat.le_trans (no V hv h') h⟩
      · exact ⟨A,hat,fun V hv => if h' : V n then Rat.le_trans (yes V hv h') h
          else no V hv h'⟩
    · exact ⟨A,hat,fun V hv => no V hv (fun h => hn (hv n h))⟩

/-- All actual positive witnesses, without choosing a preferred blocker. -/
def edge (n : Nat) (S : SetN) (a d : Nat) := positive S a ∧ Hits n a d
def owners (n : Nat) (S T : SetN) : SetN := fun a => ∃ d, T d ∧ edge n S a d
def touched (n : Nat) (S T A : SetN) : SetN :=
  fun d => T d ∧ ∃ a, A a ∧ edge n S a d

noncomputable def surplus (n : Nat) (S : SetN) (c : Weight) (U : SetN) :=
  mass n U - pay n c (owners n S U)

def Optimal (n : Nat) (S T : SetN) (c : Weight) (U : SetN) :=
  sub U T ∧ ∀ V, sub V T → surplus n S c V ≤ surplus n S c U

/-- Every group of active owners must earn its combined price on the
union of its remaining targets. Overlap contributes only once. -/
theorem inside (h : Optimal n S T c U) (hc : ∀ a, 0 ≤ c a)
    (A : SetN) (ha : sub A (owners n S U)) :
    pay n c A ≤ mass n (touched n S U A) := by
  let D := touched n S U A
  let R := minus U D
  have hr : sub R T := fun d hd => h.1 d hd.1
  have hsub : sub (owners n S R) (minus (owners n S U) A) := by
    rintro a ⟨d,hd,he⟩
    exact ⟨⟨d,hd.1,he⟩,fun haa => hd.2 ⟨hd.1,a,haa,he⟩⟩
  have hb := pay_mono (n := n) hc hsub
  have hu := pay_split (n := n) (c := c) ha
  have hm : mass n U = mass n D + mass n R :=
    mass_split (U := D) (fun _ hd => hd.1)
  have hv := h.2 R hr
  unfold surplus at hv
  change pay n c A ≤ mass n D
  grind

/-- Every group of omitted targets must bring enough *new* owners. -/
theorem outside (h : Optimal n S T c U) (hc : ∀ a, 0 ≤ c a)
    (V : SetN) (hv : sub V (minus T U)) :
    mass n V ≤ pay n c (minus (owners n S V) (owners n S U)) := by
  have hj : sub (join U V) T := fun d hd => hd.elim (h.1 d) (fun hh => (hv d hh).1)
  have he := h.2 _ hj
  unfold surplus at he
  have hm := mass_split (n := n) (U := U) (V := join U V) (fun _ hd => Or.inl hd)
  have hm' := mass_mono (n := n) (U := V) (V := minus (join U V) U)
    (fun d hd => ⟨Or.inr hd,(hv d hd).2⟩)
  have hp := pay_split (n := n) (c := c) (U := owners n S U) (V := owners n S (join U V))
    (by rintro a ⟨d,hd,he'⟩; exact ⟨d,Or.inl hd,he'⟩)
  have hp' := pay_mono (n := n) hc (U := minus (owners n S (join U V)) (owners n S U))
    (V := minus (owners n S V) (owners n S U)) (by
      rintro a ⟨⟨d,hd,ha⟩,hn⟩
      exact ⟨⟨d,hd.resolve_left (fun h' => hn ⟨d,h',ha⟩),ha⟩,hn⟩)
  grind

/-- An owner pays for its offset and for all its distinct prime labels. -/
noncomputable def price (n B : Nat) (S : SetN) (a : Nat) : Rat :=
  (B:Rat)*(bill (positive S) a + total n (tax n (positive S) a))

theorem price_nn (n B : Nat) (S : SetN) (a : Nat) : 0 ≤ price n B S a :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg (bill_nn _ _)
    (nonneg fun _ _ => tax_nn _ _ _ _))

theorem price_cap (hs : Greedy n S) (B : Nat) (A : SetN) :
    pay n (price n B S) A ≤ (B:Rat)*(greedyCost n S + 1) := by
  have ht := mono (n := n) (fun p _ => unique_tax (packed hs) p)
  have hb := Rat.le_trans ht (toll_bound n)
  have h : pay n (price n B S) A ≤ total n (price n B S) := by
    apply mono
    intro a _
    split
    · exact Rat.le_refl
    · exact price_nn _ _ _ _
  apply Rat.le_trans h
  unfold price
  rw [scale_sum,add,actual_cost,swap]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.mpr hb) Rat.natCast_nonneg

def rough (n d : Nat) := Eligible n d ∧ ∀ p, Prime p → p ∣ n-d → d ≤ p^3
def late (n : Nat) (S : SetN) : SetN := fun d => rough n d ∧ LateOnly n 1 2 S d

theorem short_rough {d : Nat} (hd : Eligible n d) (hs : Short n d) : rough n d := by
  refine ⟨hd,?_⟩
  intro p hp hpd
  have ht := hp.1
  have hl := ((Nat.log2_eq_iff (show p ≠ 0 by omega)).mp rfl).1
  have hk := Nat.lt_two_pow_self (n := p.log2)
  apply Nat.le_trans (Nat.le_of_lt (hs p hp hpd))
  rw [scale,show p^3 = p*p*p by rw [Nat.pow_succ,Nat.pow_two]]
  exact Nat.mul_le_mul (Nat.mul_le_mul hl (by omega)) (by omega)

theorem outside_late (hs : Greedy n S) (hn : 2 ≤ n) :
    mass n (minus (rough n) (late n S)) ≤ greedyCost n S + greedyCost n S := by
  have h := middle_split (T := rough n) (k := 2) hs hn (show 0 < 1 by decide)
    (fun _ hd => hd)
  rw [show ((1:Nat):Rat) = 1 by rfl,Rat.one_mul,Rat.one_mul] at h
  exact Rat.le_trans (mass_mono (fun d hd => ⟨hd.1,fun he => hd.2 ⟨hd.1,he⟩⟩)) h

theorem kept_selected (hs : Greedy n S) (h : sub U (late n S)) :
    greedyCost n S ≤ mass n (minus (rough n) U) + 1 := by
  have ht := truncate (packed hs)
  rw [actual_cost] at ht
  apply Rat.le_trans ht
  apply Rat.add_le_add_right.mpr
  apply mono
  intro d _
  unfold points
  split
  · next he =>
    have hm : minus (rough n) U d :=
      ⟨short_rough ((packed hs).valid d he.1) he.2,fun hu => (h d hu).2.1 he.1.2⟩
    rw [bill,ite_eq_left hm]
    exact Rat.le_refl
  · exact bill_nn _ _

/-- Inside and outside use the same targets and the same price. -/
structure Joint (n B : Nat) (S T U : SetN) : Prop where
  subset : sub U T
  groups : ∀ A, sub A (owners n S U) →
    pay n (price n B S) A ≤ mass n (touched n S U A)
  omitted : ∀ V, sub V (minus T U) →
    mass n V ≤ pay n (price n B S) (minus (owners n S V) (owners n S U))

theorem joint_exists (B : Nat) (ht : ∀ d, T d → d < n) (S : SetN) :
    ∃ U, Joint n B S T U := by
  obtain ⟨U,hu,hm⟩ := finite_max n T ht (surplus n S (price n B S))
  have h : Optimal n S T (price n B S) U := ⟨hu,hm⟩
  exact ⟨U,hu,inside h (price_nn _ _ _),outside h (price_nn _ _ _)⟩

/-- In particular this applies to a middle band selected after the scan. -/
theorem joint_band (hs : Greedy n S) (hn : 2 ≤ n) (B : Nat) (E : SetN) :
    ∃ U, Joint n B S (fun d => E d ∧ late n S d) U ∧
      mass n (minus (fun d => E d ∧ rough n d) U) ≤
        greedyCost n S + greedyCost n S + (B:Rat)*(greedyCost n S + 1) := by
  let T : SetN := fun d => E d ∧ late n S d
  obtain ⟨U,h⟩ := joint_exists B (T := T) (n := n) (fun _ hd => hd.2.1.1.2.1) S
  refine ⟨U,h,?_⟩
  have hc := Rat.le_trans (h.omitted (minus T U) (fun _ hv => hv)) (price_cap hs B _)
  have hx := outside_late hs hn
  have hsub : sub (minus T U) (minus (fun d => E d ∧ rough n d) U) :=
    fun _ hd => ⟨⟨hd.1.1,hd.1.2.1⟩,hd.2⟩
  rw [mass_split hsub]
  have hr : sub (minus (minus (fun d => E d ∧ rough n d) U) (minus T U))
      (minus (rough n) (late n S)) := by
    intro d hd
    exact ⟨hd.1.1.2,fun hl => hd.2 ⟨⟨hd.1.1.1,hl⟩,hd.1.2⟩⟩
  have hy := Rat.le_trans (mass_mono hr) hx
  grind

theorem all_bounds (hs : Greedy n S) (hn : 2 ≤ n) {B : Nat}
    (h : Joint n B S (late n S) U) :
    greedyCost n S ≤ mass n (minus (rough n) U) + 1 ∧
    mass n (minus (rough n) U) ≤
      greedyCost n S + greedyCost n S + (B:Rat)*(greedyCost n S + 1) := by
  refine ⟨kept_selected hs h.subset,?_⟩
  have hc := Rat.le_trans (h.omitted _ (fun _ hv => hv)) (price_cap hs B _)
  have hx := outside_late hs hn
  have h1 := mass_split (n := n) (U := late n S) (V := rough n) (fun _ hd => hd.1)
  have h2 := mass_split (n := n) h.subset
  have h3 := mass_split (n := n) (U := U) (V := rough n) (fun d hd => (h.subset d hd).1)
  grind

/-- All endpoint quantifiers, with one common price multiplier. -/
def Escape (B : Nat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ S, Greedy n S →
    ∃ U, Joint n B S (late n S) U ∧ (C:Rat) ≤ mass n (minus (rough n) U)

theorem divergence_iff_escape (B : Nat) : GreedyDivergence ↔ Escape B := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (C+1)
    refine ⟨N,?_⟩
    intro n hn S hs
    obtain ⟨U,hU⟩ := joint_exists B (n := n) (T := late n S) (fun _ hd => hd.1.1.2.1) S
    have hh : ((C+1 : Nat):Rat) ≤ greedyCost n S := hN n hn S hs
    rw [Rat.natCast_add] at hh
    exact ⟨U,hU,Rat.add_le_add_right.mp (Rat.le_trans hh (kept_selected hs hU.subset))⟩
  · intro h C
    obtain ⟨N,hN⟩ := h (C+C+B*(C+1))
    refine ⟨N+2,?_⟩
    intro n hn S hs
    obtain ⟨U,hU,hm⟩ := hN n (by omega) S hs
    have hi := Rat.le_trans hm (all_bounds hs (by omega) hU).2
    change (C:Rat) ≤ greedyCost n S
    rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_add] at hi
    rcases @Rat.le_total (C:Rat) (greedyCost n S) with he|he
    · exact he
    · have hadd : greedyCost n S + 1 ≤ (C:Rat) + 1 := Rat.add_le_add_right.mpr he
      have hb := Rat.mul_le_mul_of_nonneg_left hadd (Rat.natCast_nonneg (a := B))
      grind

/-- If every member of a group is at most b, its touched weight must
be at least B/b per member. This bound counts each touched row just once. -/
noncomputable def count (n : Nat) (A : SetN) := pay n (fun _ => 1) A

theorem many_neighbors {B b D : Nat} (h : Joint n B S T U)
    (A : SetN) (ha : sub A (owners n S U)) (hb : ∀ a, A a → a ≤ b)
    (hd : ∀ d, touched n S U A d → D ≤ d) (hD : 0 < D) :
    (B:Rat)*w b * count n A ≤ w D * count n (touched n S U A) := by
  apply Rat.le_trans _ (Rat.le_trans (h.groups A ha) _)
  · unfold count pay
    rw [← scale_sum]
    apply mono
    intro a _
    by_cases haa : A a
    · obtain ⟨d,_,hg,_⟩ := ha a haa
      rw [ite_eq_left haa,ite_eq_left haa,Rat.mul_one,price,bill,ite_eq_left hg]
      apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
      have hw := wmono hg.1 (hb a haa)
      have ht := nonneg (n := n) (fun p _ => tax_nn n (positive S) a p)
      grind
    · simp [haa]
  · unfold count pay
    rw [← scale_sum]
    apply mono
    intro d _
    by_cases ht : touched n S U A d
    · rw [bill,ite_eq_left ht,ite_eq_left ht,Rat.mul_one]
      exact wmono hD (hd d ht)
    · simp [bill,ht]

#print axioms finite_max
#print axioms inside
#print axioms outside
#print axioms price_cap
#print axioms short_rough
#print axioms joint_exists
#print axioms joint_band
#print axioms all_bounds
#print axioms divergence_iff_escape
#print axioms many_neighbors

end Erdos460.Packed.Reuse.Cut
