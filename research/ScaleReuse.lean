import research.PackedChallenge

/-! Charge the full progression of a blocking prime to the bit length
of its owner's mark. No packing assumption on the targets. -/
namespace Erdos460.Packed.Reuse
open Erdos460.Acquisition
open Classical

theorem scale_sum (m : Nat) (c : Rat) (f : Nat → Rat) :
    total m (fun d => c * f d) = c * total m f := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total,total,ih,Rat.mul_add]

theorem cancel {p : Nat} (hp : 0 < p) : (p : Rat)*w p = 1 := by
  rw [Rat.mul_comm,w,Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp
    (Rat.natCast_pos.mpr hp)).2.symm]

theorem harmonic_block (u j : Nat) (hu : 0 < u) :
    total (u+j) w ≤ total u w + (j:Rat)*w u := by
  induction j with
  | zero => simp [Rat.add_zero]
  | succ j ih =>
    rw [← Nat.add_assoc,total,Rat.natCast_add]
    have h := wmono hu (Nat.le_add_right u j)
    grind

theorem harmonic_cap (m : Nat) : total (2^m) w ≤ (m:Rat) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have h := harmonic_block (2^m) (2^m) (Nat.pow_pos (by decide))
    rw [cancel (Nat.pow_pos (by decide))] at h
    rw [Nat.pow_succ,Nat.mul_two,Rat.natCast_add]
    grind

noncomputable def bits (M p : Nat) : Nat := if Prime p ∧ p ∣ M then p.log2 else 0

noncomputable def bitSum (M : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => bitSum M k + bits M k

noncomputable def radical (M : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => radical M k * (if Prime k ∧ k ∣ M then k else 1)

theorem distinct (M p t : Nat) (hp : Prime p) (ht : t ≤ p) :
    Nat.Coprime (radical M t) p := by
  induction t with
  | zero => simp [radical]
  | succ t ih =>
    rw [radical]
    apply Nat.Coprime.mul_left (ih (by omega))
    split
    · next h =>
      apply (coprime_iff_no_common_prime (show 0 < t from Nat.lt_trans (by decide) h.1.1)).mpr
      intro q hq hqt hqp
      have h1 := hp.2 _ hqp
      have h2 := h.1.2 _ hqt
      have := hq.1
      omega
    · exact Nat.coprime_one_left _

theorem height (M t : Nat) : radical M t ∣ M ∧ 2^(bitSum M t) ≤ radical M t := by
  induction t with
  | zero => simp [radical,bitSum]
  | succ t ih =>
    rw [radical,bitSum,Nat.pow_add]
    unfold bits
    split
    · next h =>
      have ht := h.1.1
      exact ⟨(distinct M t t h.1 (Nat.le_refl _)).mul_dvd_of_dvd_of_dvd ih.1 h.2,
        Nat.mul_le_mul ih.2 ((Nat.log2_eq_iff (show t ≠ 0 by omega)).mp rfl).1⟩
    · simpa using ih

theorem log_budget {M : Nat} (hm : 0 < M) (t : Nat) :
    total t (fun p => (bits M p : Rat)) ≤ (M.log2 : Rat) := by
  have h : total t (fun p => (bits M p : Rat)) = (bitSum M t : Rat) := by
    induction t with
    | zero => simp [total,bitSum]
    | succ t ih => rw [total,bitSum,ih,Rat.natCast_add]
  rw [h,Rat.natCast_le_natCast]
  have hv := height M t
  have le := Nat.le_trans hv.2 (Nat.le_of_dvd hm hv.1)
  exact Nat.le_of_not_gt (fun hh =>
    Nat.not_lt_of_ge le ((Nat.log2_lt (show M ≠ 0 by omega)).mp hh))

theorem wn (d : Nat) : 0 ≤ w d := by
  cases d with
  | zero => decide +kernel
  | succ j => exact Rat.le_of_lt (wpos (by omega))

def slot (a p j d : Nat) : Rat :=
  if 0 < j ∧ d = a + p*j then w d else 0

theorem slot_nn (a p j d : Nat) : 0 ≤ slot a p j d := by
  unfold slot w
  split
  · exact wn _
  · exact Rat.le_refl

theorem slot_bound (a n j : Nat) {p : Nat} (hp : 0 < p) :
    (p:Rat) * total n (slot a p j) ≤ w j := by
  by_cases h : 0 < j ∧ a + p*j < n
  · rw [single h.2 (by intro i _ hi; simp [slot,hi])]
    simp only [slot,h.1,and_self,ite_true]
    have hh := Rat.mul_le_mul_of_nonneg_left
      (wmono (Nat.mul_pos hp h.1) (Nat.le_add_left (p*j) a))
      (Rat.natCast_nonneg (a := p))
    have he : (p:Rat)*w (p*j) = w j := by
      have hx := cancel (Nat.mul_pos hp h.1)
      rw [Rat.natCast_mul] at hx
      have hy := cancel h.1
      apply Rat.le_antisymm
      · apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr h.1)
        grind
      · apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr h.1)
        grind
    rwa [he] at hh
  · have hz : total n (slot a p j) = 0 := by
      rw [eqsum (g := fun _ => 0) (by
        intro i hi
        unfold slot
        split
        · next he => omega
        · rfl),zeros]
    rw [hz,Rat.mul_zero]
    exact wn _

def stream (n a p m : Nat) : Rat :=
  total (2^m) (fun j => total n (slot a p j))

theorem stream_bound (n a m : Nat) {p : Nat} (hp : 0 < p) :
    (p:Rat)*stream n a p m ≤ (m:Rat) := by
  unfold stream
  rw [← scale_sum]
  exact Rat.le_trans (mono (fun j _ => slot_bound a n j hp)) (harmonic_cap m)

/-- Number of binary slot scales that this prime can pay for. -/
def width (n L a p : Nat) := (p*p.log2)/(L*a*n.log2)

def Active (n a p : Nat) := Prime p ∧ p ∣ n-a

noncomputable def expense (n L a p : Nat) : Rat :=
  if Active n a p then stream n a p (width n L a p) else 0

theorem expense_bound (n L a p : Nat) :
    ((L*a*n.log2 : Nat) : Rat) * expense n L a p ≤ (bits (n-a) p : Rat) := by
  unfold expense Active bits
  split
  · next h =>
    have hp : 0 < p := Nat.lt_trans (by decide) h.1.1
    have hs := stream_bound n a (width n L a p) hp
    have hw : ((width n L a p : Nat):Rat) * ((L*a*n.log2:Nat):Rat) ≤ (p:Rat)*(p.log2:Rat) := by
      rw [← Rat.natCast_mul,← Rat.natCast_mul,Rat.natCast_le_natCast]
      exact Nat.div_mul_le_self _ _
    have hm := Rat.mul_le_mul_of_nonneg_right hs
      (Rat.natCast_nonneg (a := L*a*n.log2))
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
    rw [Rat.mul_comm _ (stream _ _ _ _), ← Rat.mul_assoc]
    exact Rat.le_trans hm hw
  · simp

theorem owner_bound {n a : Nat} (hn : 2 ≤ n) (ha : 0 < a) (han : a < n) (L : Nat) :
    (L:Rat)* total n (expense n L a) ≤ w a := by
  have hb := mono (n := n) (fun p _ => expense_bound n L a p)
  rw [scale_sum] at hb
  have hm : (n-a).log2 ≤ n.log2 := by
    have hlt := (Nat.log2_lt (show n ≠ 0 by omega) (k := n.log2+1)).mp (by omega)
    exact Nat.le_of_lt_succ ((Nat.log2_lt (show n-a ≠ 0 by omega)).mpr
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt))
  have hc := Rat.le_trans (Rat.le_trans hb (log_budget (by omega) n))
    (Rat.natCast_le_natCast.mpr hm)
  rw [Rat.natCast_mul,Rat.natCast_mul] at hc
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr ha)
  rw [cancel ha]
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (kpos hn))
  rw [Rat.mul_one]
  rw [Rat.mul_comm ((L:Rat)*a),Rat.mul_assoc,Rat.mul_comm (L:Rat) (a:Rat),Rat.mul_assoc] at hc
  exact hc

/-- The same target may be charged more than once. -/
noncomputable def incidence (n L a p d : Nat) : Rat :=
  if Active n a p then total (2^width n L a p) (fun j => slot a p j d) else 0

theorem inc_nn (n L a p d : Nat) : 0 ≤ incidence n L a p d := by
  unfold incidence
  split
  · exact nonneg fun _ _ => slot_nn _ _ _ _
  · exact Rat.le_refl

theorem inc_eq (n L a p : Nat) :
    total n (incidence n L a p) = expense n L a p := by
  unfold incidence expense
  by_cases h : Active n a p
  · simp only [h,ite_true,stream]
    exact swap _ _ _
  · simp [h]

noncomputable def row (n L : Nat) (S : Nat → Prop) (a d : Nat) : Rat :=
  if positive S a then total n (fun p => incidence n L a p d) else 0

theorem row_nn (n L : Nat) (S : Nat → Prop) (a d : Nat) : 0 ≤ row n L S a d := by
  unfold row
  split
  · exact nonneg fun _ _ => inc_nn _ _ _ _ _
  · exact Rat.le_refl

theorem row_bound {n : Nat} (hn : 2 ≤ n) (L : Nat) (S : Nat → Prop) (a : Nat) (ha : a < n) :
    (L:Rat)*total n (row n L S a) ≤ bill (positive S) a := by
  unfold row bill
  by_cases h : positive S a
  · simp only [h,ite_true]
    rw [swap,eqsum (g := expense n L a) (fun p _ => inc_eq n L a p)]
    exact owner_bound hn h.1 ha L
  · simp [h]

def Remote (n L : Nat) (S : Nat → Prop) (d : Nat) :=
  ∃ a p j, positive S a ∧ Active n a p ∧ 0 < j ∧ j < 2^width n L a p ∧ d = a+p*j

theorem remote_cover (n L : Nat) (S : Nat → Prop) (d : Nat) (hd : d < n) :
    bill (Remote n L S) d ≤ total n (fun a => row n L S a d) := by
  unfold bill
  split
  · next h =>
    obtain ⟨a,p,j,ha,hp,hj,hw,he⟩ := h
    have hpa := hp.1.1
    have han : a < n := by omega
    have hpn := Nat.le_of_dvd (show 0 < n-a by omega) hp.2
    apply Rat.le_trans _ (one_le (f := fun a => row n L S a d) han
      (fun _ _ => row_nn _ _ _ _ _))
    rw [row,ite_eq_left ha]
    apply Rat.le_trans _ (one_le (f := fun p => incidence n L a p d) (show p < n by
      have := ha.1; omega) (fun _ _ => inc_nn _ _ _ _ _))
    rw [incidence,ite_eq_left hp]
    have hh := one_le (f := fun j => slot a p j d) hw (fun _ _ => slot_nn _ _ _ _)
    rwa [slot,ite_eq_left (show 0 < j ∧ d = a+p*j from ⟨hj,he⟩)] at hh
  · exact nonneg fun _ _ => row_nn _ _ _ _ _

/-- All scales, all positive selected owners, arbitrary overlap. -/
theorem remote_budget {n : Nat} (hn : 2 ≤ n) (L : Nat) (S : Nat → Prop) :
    (L:Rat)*total n (bill (Remote n L S)) ≤ greedyCost n S := by
  have h := mono (n := n) (fun d hd => remote_cover n L S d hd)
  rw [swap] at h
  have ht := mono (n := n) (fun a ha => row_bound hn L S a ha)
  rw [scale_sum,actual_cost] at ht
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg) ht

/-- Any eligible demand set, with arbitrary overlaps and no independence. -/
def Local (n L : Nat) (S : Nat → Prop) (d : Nat) :=
  Eligible n d ∧ ∀ a p j, positive S a → Active n a p → 0 < j →
    d = a+p*j → j < 2^width n L a p

theorem exposed_or_remote {n L d : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (hd : Local n L S d) : positive S d ∨ Remote n L S d := by
  obtain ⟨⟨hp,hn,h0⟩,hv⟩ := hd
  by_cases h : S d
  · exact Or.inl ⟨hp,h⟩
  right
  apply Classical.byContradiction
  intro hh
  apply h
  refine (hs d).mpr ⟨hn,?_⟩
  intro a ha ha'
  by_cases he : a = 0
  · subst a; exact h0
  apply (coprime_iff_no_common_prime (show 0 < n-d by omega)).mpr
  intro p hpr hpd hpa
  have gap := Nat.dvd_sub hpa hpd
  rw [show n-a-(n-d) = d-a by omega] at gap
  obtain ⟨j,hj⟩ := gap
  have pos : 0 < j := by
    cases j with
    | zero => simp at hj; omega
    | succ j => omega
  have hpos : positive S a := ⟨by omega,ha'⟩
  have hac : Active n a p := ⟨hpr,hpa⟩
  have eq : d = a+p*j := by omega
  exact hh ⟨a,p,j,hpos,hac,pos,hv a p j hpos hac pos eq,eq⟩

theorem selected_local {n d : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (hd : positive S d) (L : Nat) : Local n L S d := by
  refine ⟨(packed hs).valid d hd,?_⟩
  intro a p j ha hp hj he
  have hlt := ((hs d).mp hd.2).1
  have hpp := hp.1.1
  have ht : 0 < p*j := Nat.mul_pos (by omega) hj
  have hpd := Nat.dvd_sub hp.2 (Nat.dvd_mul_right p j)
  rw [show n-a-p*j = n-d by omega] at hpd
  exact False.elim (Nat.not_coprime_of_dvd_of_dvd hpp hpd hp.2
    (greedy_pairwise hs hd.2 ha.2 (by omega)))

theorem bill_nn (T : Nat → Prop) (d : Nat) : 0 ≤ bill T d := by
  unfold bill
  split
  · exact wn _
  · exact Rat.le_refl

theorem bill_sub {T U : Nat → Prop} {d : Nat} (h : T d → U d) :
    bill T d ≤ bill U d := by
  by_cases ht : T d
  · simp [bill,ht,h ht]
  · rw [bill,ite_eq_right ht]
    exact bill_nn _ _

/-- Any subregion, chosen after seeing the scan, with one global error. -/
theorem local_sandwich {n : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (hn : 2 ≤ n) (L : Nat) (E : Nat → Prop) :
    let G := total n (bill (fun d => E d ∧ positive S d))
    let V := total n (bill (fun d => E d ∧ Local n L S d))
    G ≤ V ∧ (L:Rat)*V ≤ (L:Rat)*G + greedyCost n S := by
  constructor
  · exact mono fun _ _ => bill_sub fun h => ⟨h.1,selected_local hs h.2 L⟩
  have h := mono (n := n) (f := bill (fun d => E d ∧ Local n L S d))
      (g := fun d => bill (fun i => E i ∧ positive S i) d + bill (Remote n L S) d) (by
    intro d _
    by_cases hv : E d ∧ Local n L S d
    · rcases exposed_or_remote hs hv.2 with hg|hr
      · have := bill_nn (Remote n L S) d
        have he : E d ∧ positive S d := ⟨hv.1,hg⟩
        rw [bill,ite_eq_left hv,bill,ite_eq_left he]
        grind
      · have := bill_nn (fun i => E i ∧ positive S i) d
        rw [bill,ite_eq_left hv,show bill (Remote n L S) d = w d by simp [bill,hr]]
        grind
    · rw [bill,ite_eq_right hv]
      exact Rat.add_nonneg (bill_nn _ _) (bill_nn _ _))
  rw [add] at h
  have hb := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := L))
  rw [Rat.mul_add] at hb
  exact Rat.le_trans hb (Rat.add_le_add_left.mpr (remote_budget hn L S))

/-- A usable polynomial threshold. All hits through d ≤ p^(k+1)
are paid once p ≥ 2 k L a floor(log₂ n). -/
theorem polynomial_slots {n L a p j k : Nat} (hn : 2 ≤ n) (hl : 0 < L)
    (ha : 0 < a) (hp : Prime p)
    (hbig : 2*k*(L*a*n.log2) ≤ p) (hd : a+p*j ≤ p^(k+1)) :
    j < 2^width n L a p := by
  have hpp := hp.1
  have hh := kpos hpp
  have hlo := (Nat.log2_lt (show p ≠ 0 by omega) (k := p.log2+1)).mp (by omega)
  have hle : p < 2^(2*p.log2) := Nat.lt_of_lt_of_le hlo
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : 2*p.log2*k ≤ width n L a p := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hl ha) (kpos hn))).mpr
    have hmul := Nat.mul_le_mul_right p.log2 hbig
    rw [Nat.mul_right_comm 2 p.log2 k,Nat.mul_right_comm (2*k) p.log2]
    exact hmul
  have hj : j < p^k := by
    rw [Nat.pow_succ,Nat.mul_comm (p^k)] at hd
    exact Nat.lt_of_mul_lt_mul_left (show p*j < p*p^k by omega)
  apply Nat.lt_of_lt_of_le hj
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hle) k)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hw

def Residual (n L k : Nat) (S : Nat → Prop) (d : Nat) :=
  Eligible n d ∧ (∀ p, Prime p → p ∣ n-d → d ≤ p^(k+1)) ∧
  ∀ a p, positive S a → a < d → Active n a p → p ∣ n-d →
    2*k*(L*a*n.log2) ≤ p

/-- The only possible loss on the residual rough targets is globally
summable against the selected budget, including repeated prime hits. -/
theorem rough_leakage {n L : Nat} {S : Nat → Prop} (hs : Greedy n S)
    (hn : 2 ≤ n) (hl : 0 < L) (k : Nat) :
    (L:Rat)*total n (bill (fun d => Residual n L k S d ∧ ¬ S d)) ≤ greedyCost n S := by
  apply Rat.le_trans _ (remote_budget hn L S)
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  apply mono
  intro d hd
  apply bill_sub
  rintro ⟨⟨hel,hrough,hfar⟩,hns⟩
  apply (exposed_or_remote (L := L) hs (d := d) ⟨hel,?_⟩).resolve_left (fun h => hns h.2)
  intro a p j ha hp hj he
  have hpp := hp.1.1
  have hpos := Nat.mul_pos (show 0 < p by omega) hj
  have hpd := Nat.dvd_sub hp.2 (Nat.dvd_mul_right p j)
  rw [show n-a-p*j = n-d by omega] at hpd
  apply polynomial_slots hn hl ha.1 hp.1 (hfar a p ha (by omega) hp hpd)
  rw [← he]
  exact hrough p hp.1 hpd

def LocalDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ S, Greedy n S →
    (C:Rat) ≤ total n (bill (Local n 1 S))

theorem divergence_iff_local : GreedyDivergence ↔ LocalDivergence := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn S hs
    have ht : (C:Rat) ≤ greedyCost n S := hN n hn S hs
    rw [← actual_cost] at ht
    exact Rat.le_trans ht (mono (fun _ _ => bill_sub fun h => selected_local hs h 1))
  · intro h C
    obtain ⟨N,hN⟩ := h (C+C)
    refine ⟨N+2,?_⟩
    intro n hn S hs
    have ht := hN n (by omega) S hs
    have hb := (local_sandwich hs (by omega) 1 (fun _ => True)).2
    simp only [true_and,actual_cost] at hb
    rw [Rat.natCast_add] at ht
    change (C:Rat) ≤ greedyCost n S
    grind

/-- To cover non-negligible mass, *every* witness at the surviving
rejections must miss the early-owner threshold. -/
def LateOnly (n L k : Nat) (S : Nat → Prop) (d : Nat) :=
  ¬ S d ∧ (∃ a p, positive S a ∧ a < d ∧ Active n a p ∧ p ∣ n-d) ∧
  ∀ a p, positive S a → a < d → Active n a p → p ∣ n-d →
    p < 2*k*(L*a*n.log2)

theorem middle_split {n L k : Nat} {S T : Nat → Prop} (hs : Greedy n S)
    (hn : 2 ≤ n) (hl : 0 < L)
    (ht : ∀ d, T d → Eligible n d ∧ ∀ p, Prime p → p ∣ n-d → d ≤ p^(k+1)) :
    (L:Rat)*total n (bill (fun d => T d ∧ ¬ LateOnly n L k S d)) ≤
      (L:Rat)*greedyCost n S + greedyCost n S := by
  have h := mono (n := n) (f := bill (fun d => T d ∧ ¬ LateOnly n L k S d))
      (g := fun d => bill (positive S) d + bill (Remote n L S) d) (by
    intro d hd
    by_cases hv : T d ∧ ¬ LateOnly n L k S d
    · obtain ⟨hel,hrough⟩ := ht d hv.1
      rw [bill,ite_eq_left hv]
      by_cases hsd : S d
      · rw [bill,ite_eq_left (show positive S d from ⟨hel.1,hsd⟩)]
        have := bill_nn (Remote n L S) d
        grind
      have hr : Remote n L S d := by
        apply Classical.byContradiction
        intro hnr
        apply hv.2
        refine ⟨hsd,?_,?_⟩
        · apply Classical.byContradiction
          intro hno
          apply hsd
          apply (hs d).mpr
          refine ⟨hd,?_⟩
          intro a ha ha'
          by_cases h0 : a = 0
          · subst a; exact hel.2.2
          apply (coprime_iff_no_common_prime (show 0 < n-d by omega)).mpr
          intro p hp hpd hpa
          exact hno ⟨a,p,⟨by omega,ha'⟩,ha,⟨hp,hpa⟩,hpd⟩
        · intro a p ha had hp hpd
          apply Nat.lt_of_not_ge
          intro hlarge
          have hg := Nat.dvd_sub hp.2 hpd
          rw [show n-a-(n-d) = d-a by omega] at hg
          obtain ⟨j,hj⟩ := hg
          have eq : d = a+p*j := by omega
          have hjp : 0 < j := by
            cases j with
            | zero => simp at hj; omega
            | succ j => omega
          have hh := hrough p hp.1 hpd
          rw [eq] at hh
          exact hnr ⟨a,p,j,ha,hp,hjp,polynomial_slots hn hl ha.1 hp.1 hlarge hh,eq⟩
      rw [show bill (Remote n L S) d = w d by simp [bill,hr]]
      have := bill_nn (positive S) d
      grind
    · rw [bill,ite_eq_right hv]
      exact Rat.add_nonneg (bill_nn _ _) (bill_nn _ _))
  rw [add,actual_cost] at h
  have hb := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a := L))
  rw [Rat.mul_add] at hb
  exact Rat.le_trans hb (Rat.add_le_add_left.mpr (remote_budget hn L S))

#print axioms middle_split
#print axioms harmonic_cap
#print axioms log_budget
#print axioms stream_bound
#print axioms owner_bound
#print axioms remote_budget
#print axioms local_sandwich
#print axioms polynomial_slots
#print axioms rough_leakage
#print axioms divergence_iff_local
end Erdos460.Packed.Reuse
