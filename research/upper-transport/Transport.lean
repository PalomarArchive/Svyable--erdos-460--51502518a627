import Init

/-! Exact finite translation of upper bands in the strict positive-offset
convention. Deep uses all nontrivial divisors (equivalently least prime
factor), including the unit. Analytic fringe and shell estimates are not
assumed in these declarations. -/
namespace Erdos460UpperTransport

def Deep (m k : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ∣ m → k < d

def Greedy (anchor : Bool) (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ a, S a ↔ 0 < a ∧ a < n ∧
    (anchor = true → Nat.gcd (n-a) n = 1) ∧
    (∀ b, S b → b < a → Nat.gcd (n-a) (n-b) = 1)

def Band (n L D a : Nat) : Prop := 0 < a ∧ a < n ∧ L ≤ a ∧ a ≤ D

theorem deep_mono {m k l : Nat} (h : Deep m k) (hl : l ≤ k) :
    Deep m l := by
  intro d hd hdiv
  have hh := h d hd hdiv
  omega

theorem deep_unit (k : Nat) : Deep 1 k := by
  intro d hd hdiv
  have h := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

theorem deep_coprime_prior {n a b : Nat} (ha : a < n) (hb : b < a)
    (hdeep : Deep (n-a) a) : Nat.gcd (n-a) (n-b) = 1 := by
  let g := Nat.gcd (n-a) (n-b)
  have hd1 : g ∣ n-a := Nat.gcd_dvd_left _ _
  have hd2 : g ∣ n-b := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := by
    by_cases hz : g = 0
    · rw [hz] at hd1
      have hzero := Nat.zero_dvd.mp hd1
      omega
    · omega
  by_cases hg1 : g=1
  · exact hg1
  · have hg2 : 2 ≤ g := by omega
    have hgap := Nat.dvd_sub hd2 hd1
    have he : n-b-(n-a) = a-b := by omega
    rw [he] at hgap
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hb) hgap
    have hgt := hdeep g hg2 hd1
    omega

theorem deep_forced {anchor : Bool} {n a : Nat} {S : Nat → Prop}
    (hG : Greedy anchor n S) (ha : 0 < a) (han : a < n)
    (h : Deep (n-a) a) : S a := by
  apply (hG a).mpr
  refine ⟨ha,han,?_,?_⟩
  · intro _
    have hh := deep_coprime_prior (b := 0) han ha h
    simpa using hh
  · intro b _ hb
    exact deep_coprime_prior han hb h

/-- The same positive mark occurs at a+h. No truncation of subtraction. -/
theorem mark_transport {n a h : Nat} (ha : a < n) :
    n+h-(a+h) = n-a := by omega

theorem aligned_band_iff {n L D a h : Nat} (hL : 0 < L) :
    Band n L D a ↔ Band (n+h) (L+h) (D+h) (a+h) := by
  unfold Band
  constructor <;> intro hh <;> omega

/-- Deep at the earlier endpoint forces selection at the later endpoint
when the shift stays within the offset. The conventions are independent. -/
theorem forward_force {b : Bool} {n a h F : Nat} {S : Nat → Prop}
    (hG : Greedy b (n+h) S) (ha : 0 < a) (han : a < n)
    (hh : h ≤ a) (hF : 2 ≤ F) (hd : Deep (n-a) (F*a)) :
    S (a+h) := by
  apply deep_forced hG (by omega) (by omega)
  rw [mark_transport han]
  apply deep_mono hd
  have hm := Nat.mul_le_mul_right a hF
  omega

/-- Even ordinary roughness at the later endpoint forces selection
at the earlier endpoint, with the same mark. -/
theorem backward_force {b : Bool} {n a h : Nat} {S : Nat → Prop}
    (hG : Greedy b n S) (ha : 0 < a) (han : a < n)
    (hd : Deep (n+h-(a+h)) (a+h)) :
    S a := by
  apply deep_forced hG ha han
  rw [mark_transport han] at hd
  exact deep_mono hd (by omega)

noncomputable def charge (S : Nat → Prop) (w : Nat → Nat) (a : Nat) : Nat :=
  @ite Nat (S a) (Classical.propDecidable _) (w a) 0

noncomputable def bill (S : Nat → Prop) (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::as => charge S w a + bill S w as

def Fringe (n F : Nat) (S : Nat → Prop) (a : Nat) : Prop :=
  S a ∧ ¬ Deep (n-a) (F*a)

/-- Every later-only selected offset in the aligned slice is a fringe
offset at the later endpoint. Every earlier-only one is an earlier fringe. -/
theorem disagreement_fringe {b c : Bool} {n a h F : Nat}
    {S T : Nat → Prop} (gS : Greedy b n S) (gT : Greedy c (n+h) T)
    (ha : 0<a) (han : a<n) (hh : h≤a) (hF : 2≤F) :
    (S a → ¬ T (a+h) → Fringe n F S a) ∧
    (T (a+h) → ¬ S a → Fringe (n+h) F T (a+h)) := by
  constructor
  · intro hs ht
    refine ⟨hs,?_⟩
    intro hd
    exact ht (forward_force gT ha han hh hF hd)
  · intro ht hs
    refine ⟨ht,?_⟩
    intro hd
    apply hs
    apply backward_force gS ha han
    apply deep_mono hd
    have hm := Nat.mul_le_mul_right (a+h) hF
    omega

theorem bill_bound (S T U : Nat → Prop) (w v z : Nat → Nat)
    (xs : List Nat)
    (h : ∀ a ∈ xs, charge S w a ≤ charge T v a + charge U z a) :
    bill S w xs ≤ bill T v xs + bill U z xs := by
  induction xs with
  | nil => simp [bill]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [bill]
    omega

/-- Full finite weighted transfer. Weights at aligned later offsets are
no larger. The reverse inequality charges actual earlier-weight distortion,
not a worst-case count of all marks. A common denominator gives exact
reciprocal weights on any finite slice. -/
theorem aligned_weight_bounds {b c : Bool} {n h F : Nat}
    {S T : Nat → Prop} (gS : Greedy b n S) (gT : Greedy c (n+h) T)
    (xs : List Nat) (w v : Nat → Nat)
    (hxs : ∀ a ∈ xs, 0 < a ∧ a < n ∧ h ≤ a)
    (hF : 2 ≤ F) (hw : ∀ a ∈ xs, v a ≤ w a) :
    bill (fun a => T (a+h)) v xs ≤
      bill S w xs + bill (fun a => Fringe (n+h) F T (a+h)) v xs ∧
    bill S w xs ≤ bill (fun a => T (a+h)) v xs +
      bill (Fringe n F S) w xs + bill S (fun a => w a-v a) xs := by
  constructor
  · apply bill_bound
    intro a ha
    obtain ⟨ha0,han,hh⟩ := hxs a ha
    have hd := (disagreement_fringe gS gT ha0 han hh hF).2
    have hv := hw a ha
    by_cases ht : T (a+h)
    · by_cases hs : S a
      · simp [charge,ht,hs]
        omega
      · have hf := hd ht hs
        simp [charge,ht,hs,hf]
    · simp [charge,ht]
  · induction xs with
    | nil => simp [bill]
    | cons a as ih =>
      have ha : a ∈ a::as := by simp
      obtain ⟨ha0,han,hh⟩ := hxs a ha
      have hd := (disagreement_fringe gS gT ha0 han hh hF).1
      have hv := hw a ha
      have htail := ih (fun d hd => hxs d (by simp [hd]))
        (fun d hd => hw d (by simp [hd]))
      have hlocal : charge S w a ≤ charge (fun a => T (a+h)) v a +
          charge (Fringe n F S) w a + charge S (fun a => w a-v a) a := by
        by_cases hs : S a
        · by_cases ht : T (a+h)
          · simp [charge,hs,ht]
            omega
          · have hf := hd hs ht
            simp [charge,hs,ht,hf]
        · simp [charge,hs]
      simp only [bill]
      omega

/-- A realized lower-band minimum and one approximately constant upper
sample give a two-sided bound on the minimum of the combined cost.
The same candidate list appears in both directions. -/
theorem synchronized_block (I : List Nat) (lower upper : Nat → Nat)
    (k sample err : Nat) (hk : k ∈ I)
    (hmin : ∀ n ∈ I, lower k ≤ lower n)
    (hupper : ∀ n ∈ I, upper n ≤ sample+err ∧ sample ≤ upper n+err) :
    (∀ n ∈ I, lower k+sample ≤ lower n+upper n+err) ∧
    lower k+upper k ≤ lower k+sample+err := by
  constructor
  · intro n hn
    have hl := hmin n hn
    have hu := (hupper n hn).2
    omega
  · have hu := (hupper k hk).1
    omega

/-- Denominator scaling is exact for a common multiple of the two
positive denominators, including the no-shift case. -/
theorem scaled_distortion {K a h : Nat} (ha : 0<a)
    (hd : a ∣ K) (he : a+h ∣ K) :
    (a+h)*(K/a-K/(a+h)) = h*(K/a) := by
  have h1 := Nat.div_mul_cancel hd
  have h2 := Nat.div_mul_cancel he
  have hm : K/(a+h) ≤ K/a := Nat.div_le_div_left (by omega) ha
  rw [Nat.mul_sub, Nat.add_mul, Nat.mul_comm a (K/a),
    Nat.mul_comm (a+h) (K/(a+h)), h1, h2]
  omega

#print axioms synchronized_block
#print axioms scaled_distortion
#print axioms deep_unit
#print axioms deep_forced
#print axioms aligned_band_iff
#print axioms forward_force
#print axioms backward_force
#print axioms disagreement_fringe
#print axioms aligned_weight_bounds
end Erdos460UpperTransport
