import SeedRetirement
import Init.Data.Rat.Lemmas

/-!
Finite shifted-owner retirement for the strict anchored Erdős 460 scan.
Every row and owner refers to the same integer endpoint. Rational row
weights retain all target primes on one offset. No sieve is asserted.
-/
namespace Erdos460.EarlyOwnerRetirement
open Erdos460.Acquisition
open Erdos460.SeedRetirement

/-- A prime owned at b has no artificial row at b. All later hits are
positive multiples of q away from b, giving the exact H-b count. -/
theorem shifted_owner_hit_card {n q H b : Nat} {ds : List Nat}
    (hq : 0 < q) (hqb : q ∣ n-b) (hbn : b < n) (hH : H < n)
    (hn : ds.Nodup)
    (h : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ (H-b)/q := by
  let es := ds.map (fun d => d-b)
  have heN : es.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro d e hd he hne heq
    have hd' := h d hd
    have he' := h e he
    exact hne (by omega)
  have heH : H-b < n-b := by omega
  have he : ∀ d ∈ es, 0 < d ∧ d ≤ H-b ∧ q ∣ (n-b)-d := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have hd' := h d hd
    refine ⟨by omega, by omega, ?_⟩
    simpa only [show (n-b)-(d-b) = n-d by omega] using hd'.2.2
  have hc := seed_hit_card hq hqb heH heN he
  simpa only [es, List.length_map] using hc

/-- Actual ledger-owner specialization; repeated hits remain allowed. -/
theorem ledger_owner_hit_card {n q H : Nat} {tau : Nat → Nat}
    (hL : Ledger n tau) (hq : Prime q) (hqn : tau q < n)
    (hH : H < n) {ds : List Nat} (hn : ds.Nodup)
    (h : ∀ d ∈ ds, tau q < d ∧ d ≤ H ∧ q ∣ n-d) :
    ds.length ≤ (H-tau q)/q :=
  shifted_owner_hit_card (by have := hq.1; omega)
    (hL.incidence q hq hqn) hqn hH hn h

def mass (w : Nat → Rat) : List Nat → Rat
  | [] => 0
  | a::as => w a + mass w as

private theorem rat_add_le_add {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) :
    a+c ≤ b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr h')

theorem mass_mono (v w : Nat → Rat) : ∀ as : List Nat,
    (∀ a ∈ as, v a ≤ w a) → mass v as ≤ mass w as
  | [], _ => Rat.le_refl
  | a::as, h => rat_add_le_add (h a (by simp))
      (mass_mono v w as (fun b hb => h b (by simp [hb])))

theorem mass_nonneg (w : Nat → Rat) : ∀ as : List Nat,
    (∀ a ∈ as, 0 ≤ w a) → 0 ≤ mass w as
  | [], _ => Rat.le_refl
  | a::as, h => Rat.add_nonneg (h a (by simp))
      (mass_nonneg w as (fun b hb => h b (by simp [hb])))

theorem mass_constant (C : Rat) : ∀ as : List Nat,
    mass (fun _ => C) as = (as.length : Rat)*C
  | [] => by simp [mass]
  | a::as => by
      simp only [mass, List.length_cons, mass_constant C as,
        Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul]
      exact Rat.add_comm _ _

theorem mass_mul_left (C : Rat) (w : Nat → Rat) : ∀ as : List Nat,
    mass (fun a => C*w a) as = C*mass w as
  | [] => by simp [mass]
  | a::as => by rw [mass, mass_mul_left C w as, mass, Rat.mul_add]

/-- Rational row mass: its cap pays all incidences on that offset. -/
theorem shifted_owner_mass_cap {n q H b : Nat} {ds : List Nat}
    (w : Nat → Rat) {C : Rat} (hC : 0 ≤ C)
    (hq : 0 < q) (hqb : q ∣ n-b) (hbn : b < n) (hH : H < n)
    (hn : ds.Nodup)
    (h : ∀ d ∈ ds, b < d ∧ d ≤ H ∧ q ∣ n-d)
    (hw : ∀ d ∈ ds, w d ≤ C) :
    mass w ds ≤ (((H-b)/q : Nat) : Rat)*C := by
  have h1 := mass_mono w (fun _ => C) ds hw
  rw [mass_constant] at h1
  have h2 := Rat.natCast_le_natCast.mpr (shifted_owner_hit_card hq hqb hbn hH hn h)
  exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right h2 hC)

/-- Sum every label on one owner. Repeated row appearances are charged
with multiplicity, so this is an upper envelope for any assignment. -/
theorem owner_label_family_cap {n H b : Nat}
    (qs : List Nat) (rows : Nat → List Nat) (w : Nat → Rat) {C : Rat}
    (hC : 0 ≤ C) (hbn : b < n) (hH : H < n)
    (hq : ∀ q ∈ qs, 0 < q ∧ q ∣ n-b)
    (hn : ∀ q ∈ qs, (rows q).Nodup)
    (hh : ∀ q ∈ qs, ∀ d ∈ rows q, b < d ∧ d ≤ H ∧ q ∣ n-d)
    (hw : ∀ q ∈ qs, ∀ d ∈ rows q, w d ≤ C) :
    mass (fun q => mass w (rows q)) qs ≤
      mass (fun q => (((H-b)/q : Nat) : Rat)*C) qs := by
  apply mass_mono
  intro q hq'
  exact shifted_owner_mass_cap w hC (hq q hq').1 (hq q hq').2 hbn hH
    (hn q hq') (hh q hq') (hw q hq')

def reciprocal (b : Nat) : Rat := 1/(b : Rat)

theorem reciprocal_nonneg (b : Nat) : 0 ≤ reciprocal b := by
  by_cases hb : b = 0
  · subst b
    unfold reciprocal
    decide +kernel
  · have hb' : 0 < (b : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hb)
    simpa [reciprocal, Rat.div_def] using Rat.le_of_lt (Rat.inv_pos.mpr hb')

theorem mass_reciprocal_eq (bs : List Nat) : mass reciprocal bs = harmonic bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change reciprocal b+mass reciprocal bs = reciprocal b+harmonic bs
      exact congrArg (fun x => reciprocal b+x) ih

/-- Early-owner cardinality is paid by reciprocal cost at the same endpoint. -/
theorem early_card_le_cost {B : Nat} (bs : List Nat)
    (hbs : ∀ b ∈ bs, 0 < b ∧ b ≤ B) :
    (bs.length : Rat) ≤ (B : Rat)*harmonic bs := by
  have hterm : ∀ b ∈ bs, (1 : Rat) ≤ (B : Rat)*reciprocal b := by
    intro b hb
    have hb' := hbs b hb
    have hpos : 0 < (b : Rat) := Rat.natCast_pos.mpr hb'.1
    have hle := Rat.natCast_le_natCast.mpr hb'.2
    have hh := Rat.mul_le_mul_of_nonneg_right hle
      (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    simpa [reciprocal, Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt hpos)] using hh
  have h := mass_mono (fun _ => 1) (fun b => (B : Rat)*reciprocal b) bs hterm
  simpa [mass_constant, mass_mul_left, mass_reciprocal_eq] using h

theorem mass_filter_le (w : Nat → Rat) (keep : Nat → Bool) : ∀ bs : List Nat,
    (∀ b ∈ bs, 0 ≤ w b) → mass w (bs.filter keep) ≤ mass w bs
  | [], _ => Rat.le_refl
  | b::bs, h => by
      have ih := mass_filter_le w keep bs (fun a ha => h a (by simp [ha]))
      by_cases hb : keep b
      · simpa [List.filter_cons, hb, mass] using
          (Rat.add_le_add_left.mpr ih : w b+mass w (bs.filter keep) ≤ w b+mass w bs)
      · have hn := h b (by simp)
        have hs : mass w bs ≤ w b+mass w bs := by
          simpa only [Rat.zero_add] using
            (Rat.add_le_add_right.mpr hn : 0+mass w bs ≤ w b+mass w bs)
        simpa [List.filter_cons, hb, mass] using Rat.le_trans ih hs

noncomputable def earlySupport (n : Nat) (tau : Nat → Nat) (B : Nat) : List Nat :=
  (costSupport n tau).filter (fun b => b ≤ B)

theorem earlySupport_inside {n B b : Nat} {tau : Nat → Nat}
    (hb : b ∈ earlySupport n tau B) : 0 < b ∧ b ≤ B := by
  classical
  have hf := List.mem_filter.mp hb
  have hs := List.mem_filter.mp hf.1
  have hp := of_decide_eq_true hs.2
  exact ⟨hp.1, of_decide_eq_true hf.2⟩

theorem earlySupport_cost_le (n B : Nat) (tau : Nat → Nat) :
    harmonic (earlySupport n tau B) ≤ ledgerCost n tau := by
  have h := mass_filter_le reciprocal (fun b => b ≤ B) (costSupport n tau)
    (fun b _ => reciprocal_nonneg b)
  simpa [earlySupport, mass_reciprocal_eq, ledgerCost] using h

/-- A per-owner incidence envelope E retires the early-owner family at
cost E*B times the ACTUAL full selected weight at this same endpoint.
The envelope is explicit; this theorem does not assert a sieve. -/
theorem early_owner_mass_le_full_cost {n B : Nat} {tau : Nat → Nat}
    (load : Nat → Rat) {E : Rat} (hE : 0 ≤ E)
    (hload : ∀ b ∈ earlySupport n tau B, load b ≤ E) :
    mass load (earlySupport n tau B) ≤ E*(B : Rat)*ledgerCost n tau := by
  have hc := mass_mono load (fun _ => E) (earlySupport n tau B) hload
  rw [mass_constant] at hc
  have hcard := early_card_le_cost (earlySupport n tau B)
    (fun b hb => earlySupport_inside hb)
  have hcost := Rat.mul_le_mul_of_nonneg_left (earlySupport_cost_le n B tau)
    (Rat.natCast_nonneg (a := B))
  have hall := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hcard hcost) hE
  rw [Rat.mul_comm E ((earlySupport n tau B).length : Rat)] at hall
  rw [← Rat.mul_assoc] at hall
  exact Rat.le_trans hc hall

theorem shifted_control :
    [7, 13, 19].length = (19-1)/6 ∧
    (∀ d ∈ [7, 13, 19], 1 < d ∧ d ≤ 19 ∧ 6 ∣ 31-d) := by decide

theorem chronology_is_required :
    [1, 7, 13, 19].length > (19-1)/6 ∧
    (∀ d ∈ [1, 7, 13, 19], d ≤ 19 ∧ 6 ∣ 31-d) := by decide

theorem rational_row_control :
    mass (fun _ => (1/5 : Rat) + 1/7) [7, 13, 19] = 36/35 := by
  unfold mass
  decide +kernel

#print axioms shifted_owner_hit_card
#print axioms ledger_owner_hit_card
#print axioms shifted_owner_mass_cap
#print axioms owner_label_family_cap
#print axioms early_card_le_cost
#print axioms earlySupport_cost_le
#print axioms early_owner_mass_le_full_cost
#print axioms shifted_control
#print axioms chronology_is_required
#print axioms rational_row_control
end Erdos460.EarlyOwnerRetirement

