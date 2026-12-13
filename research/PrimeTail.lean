import research.PolylogExchange

/-! Pointwise comparison of the anchored scan to prime marks and the unit.
All test sets may depend on the actual scan. -/
namespace Erdos460.Packed.Exchange
open Erdos460.Acquisition
open Classical

variable {n X : ℕ} {S : ℕ → Prop} {E : Finset ℕ}

def SimpleMark (n d : ℕ) : Prop := n-d = 1 ∨ Nat.Prime (n-d)

lemma composite_labels (hs : Greedy n S)
    (he : ∀ a ∈ E, S a ∧ ¬ SimpleMark n a) :
    E.card ≤ (n.sqrt.primesLE).card := by
  let f := fun a => (n-a).minFac
  have h : ∀ a ∈ E, f a ∈ n.sqrt.primesLE := by
    intro a ha
    obtain ⟨hg,hc⟩ := he a ha
    have hp := Nat.sub_pos_of_lt ((hs a).mp hg).1
    have ht := Nat.minFac_sq_le_self hp (fun h => hc (Or.inr h))
    rw [sq] at ht
    exact Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr (ht.trans (Nat.sub_le n a)),
      Nat.minFac_prime (fun h => hc (Or.inl h))⟩
  refine Finset.card_le_card_of_injOn f (fun a ha => h a ha) ?_
  intro a ha b hb eq
  exact unique_owner hs (Nat.prime_def.mp (Nat.prime_of_mem_primesLE (h a ha)))
    (he a ha).1 (he b hb).1 (Nat.minFac_dvd _) (by rw [eq]; exact Nat.minFac_dvd _)

/-- The owner may be the anchor. The missing prime must be at most n/2. -/
lemma missing_owner (hs : Greedy n S) {d : ℕ} (hd : d < n)
    (hp : SimpleMark n d) (hm : ¬ S d) :
    Nat.Prime (n-d) ∧ n ≤ 2*d ∧
    ∃ a, S a ∧ ¬ SimpleMark n a ∧ n-d ∣ n-a := by
  have ex : ∃ a, a < d ∧ S a ∧ ¬ Nat.Coprime (n-d) (n-a) := by
    by_contra! hh
    exact hm ((hs d).mpr ⟨hd,hh⟩)
  obtain ⟨a,ha,hg,hc⟩ := ex
  have h : Nat.Prime (n-d) := hp.resolve_left (by
    intro h1
    rw [h1] at hc
    exact hc (Nat.coprime_one_left _))
  have hv := (not_not.mp (mt h.coprime_iff_not_dvd.mpr hc))
  have hl := Nat.le_of_dvd (show 0 < n-a-(n-d) by omega) (Nat.dvd_sub hv (dvd_refl _))
  have ht := h.one_lt
  refine ⟨h,by omega,a,hg,?_,hv⟩
  rintro (hu|hq)
  · omega
  · rcases (Nat.dvd_prime hq).mp hv with h1|h1 <;> omega

lemma missing_count (hs : Greedy n S)
    (he : ∀ d ∈ E, d < n ∧ SimpleMark n d ∧ ¬ S d) :
    E.card ≤ 2 * n.sqrt.primesLE.card := by
  have h := fun d hd => missing_owner hs (he d hd).1 (he d hd).2.1 (he d hd).2.2
  let B := E.filter (fun d => n-d ≤ n.sqrt)
  let C := (Finset.range n).filter (fun a => S a ∧ ¬ SimpleMark n a)
  have hb : B.card ≤ n.sqrt.primesLE.card := by
    refine Finset.card_le_card_of_injOn (fun d => n-d) ?_ ?_
    · intro d hd
      obtain ⟨hd',hl⟩ := Finset.mem_filter.mp hd
      exact Nat.mem_primesLE.mpr ⟨hl,(h d hd').1⟩
    · intro d hd e he' eq
      have := (he d (Finset.mem_filter.mp hd).1).1
      have := (he e (Finset.mem_filter.mp he').1).1
      dsimp at eq
      omega
  have hc : C.card ≤ n.sqrt.primesLE.card :=
    composite_labels hs (fun _ ha => (Finset.mem_filter.mp ha).2)
  have ex : ∀ d ∈ E, ∃ a ∈ C, n-d ∣ n-a := by
    intro d hd
    obtain ⟨a,ha,hn,hv⟩ := (h d hd).2.2
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hs a).mp ha).1,ha,hn⟩,hv⟩
  choose! f hf hv using ex
  have hl : (E \ B).card ≤ C.card := by
    refine Finset.card_le_card_of_injOn f (fun d hd => hf d (Finset.mem_sdiff.mp hd).1) ?_
    intro d hd e he' eq
    obtain ⟨hd',hbd⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨he'',hbe⟩ := Finset.mem_sdiff.mp he'
    have ld : n.sqrt < n-d := lt_of_not_ge fun l => hbd (Finset.mem_filter.mpr ⟨hd',l⟩)
    have le : n.sqrt < n-e := lt_of_not_ge fun l => hbe (Finset.mem_filter.mpr ⟨he'',l⟩)
    have pd := (h d hd').1
    have pe := (h e he'').1
    by_contra ne
    have cp : Nat.Coprime (n-d) (n-e) := by
      rw [pd.coprime_iff_not_dvd,Nat.dvd_prime pe]
      have := pd.one_lt
      omega
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (hf e he'')).1
    have hprod := cp.mul_dvd_of_dvd_of_dvd (show n-d ∣ n-f e by rw [← eq]; exact hv d hd') (hv e he'')
    have top := (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hprod).trans (Nat.sub_le _ _)
    have bot := Nat.sqrt_lt.mp (Nat.lt_succ_self n.sqrt)
    exact (not_lt_of_ge top) (bot.trans_le (Nat.mul_le_mul ld le))
  have := Finset.card_sdiff_add_card_eq_card (show B ⊆ E from Finset.filter_subset _ _)
  omega

noncomputable def scanMass (S : ℕ → Prop) (E : Finset ℕ) : ℚ :=
  mass (E.filter S)

lemma weighted_exception {A B : ℕ → Prop} {c : ℚ} {m : ℕ}
    (hc : 0 ≤ c) (hsize : (E.filter (fun d => A d ∧ ¬ B d)).card ≤ m)
    (hcost : ∀ d ∈ E, A d → ¬ B d → w d ≤ c) :
    scanMass A E ≤ scanMass B E + m*c := by
  let T := E.filter (fun d => A d ∧ ¬ B d)
  have ht : mass T ≤ m*c := by
    calc
      _ ≤ ∑ _d ∈ T, c := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd',ha,hb⟩ := Finset.mem_filter.mp hd
        exact hcost d hd' ha hb
      _ = (T.card:ℚ)*c := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hc
  have hsub : T ⊆ E.filter A := by
    intro d hd
    obtain ⟨hd',ha,_⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hd',ha⟩
  have hs : E.filter A \ T ⊆ E.filter B := by
    intro d hd
    obtain ⟨ha,ht'⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hd',ha'⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hd',by
      by_contra hn
      exact ht' (Finset.mem_filter.mpr ⟨hd',ha',hn⟩)⟩
  unfold scanMass mass
  rw [← Finset.sum_sdiff hsub]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by unfold w; positivity)) ht

/-- Uniform over arbitrary test sets of positive offsets in [X,n). -/
theorem prime_sandwich (hs : Greedy n S) (hn : 0 < n) (hx : 0 < X)
    (he : ∀ d ∈ E, X ≤ d ∧ d < n) :
    scanMass (SimpleMark n) E ≤ scanMass S E + 4 * (n.sqrt.primesLE.card : ℚ) / n ∧
    scanMass S E ≤ scanMass (SimpleMark n) E + (n.sqrt.primesLE.card : ℚ) / X := by
  constructor
  · have hb := weighted_exception (E := E) (A := SimpleMark n) (B := S)
      (c := 2/(n:ℚ)) (by positivity)
      (missing_count hs (fun d hd => by
        obtain ⟨hd',hp,hm⟩ := Finset.mem_filter.mp hd
        exact ⟨(he d hd').2,hp,hm⟩)) (by
          intro d hd hp hm
          have ht := (missing_owner hs (he d hd).2 hp hm).2.1
          have hd0 := hx.trans_le (he d hd).1
          unfold w
          rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
          exact_mod_cast ht)
    push_cast at hb
    convert hb using 1
    ring
  · rw [div_eq_mul_one_div]
    exact weighted_exception (E := E) (A := S) (B := SimpleMark n) (by positivity)
      (composite_labels hs (fun _ hd => (Finset.mem_filter.mp hd).2))
      (fun d hd _ _ => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (he d hd).1))

/-- Elementary logarithmic saving from the primorial bound. -/
lemma small_prime_count {k r : ℕ} (hk : k * 2^k ≤ r) :
    k * r.primesLE.card ≤ 3*r := by
  let P := r.primesLE.filter (fun p => 2^k ≤ p)
  have ht : (2^k)^P.card ≤ 4^r := by
    calc
      _ = ∏ _p ∈ P, 2^k := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun _ hp => (Finset.mem_filter.mp hp).2
      _ ≤ primorial r := by
        apply Nat.le_of_dvd (primorial_pos _)
        rw [primorial_eq_prod_primesLE]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      _ ≤ _ := primorial_le_four_pow _
  rw [← pow_mul, show 4 = (2:ℕ)^2 by decide, ← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ht
  have hb : r.primesLE \ P ⊆ Finset.range (2^k) := by
    intro p hp
    obtain ⟨hh,hp'⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_range.mpr (lt_of_not_ge fun h => hp' (Finset.mem_filter.mpr ⟨hh,h⟩))
  have hc := Finset.card_le_card hb
  rw [Finset.card_range] at hc
  have hh := (Nat.mul_le_mul_left k hc).trans hk
  rw [← Finset.card_sdiff_add_card_eq_card (show P ⊆ r.primesLE from Finset.filter_subset _ _),
    Nat.mul_add]
  omega

/-- At X ≥ sqrt(n)/L, the signed discrepancy is at most 3/L
in either direction once L² 2^(L²) ≤ sqrt(n) and 4X ≤ n. -/
theorem subroot_transfer (hs : Greedy n S) {L : ℕ} (hl : 0 < L)
    (hk : L^2 * 2^(L^2) ≤ n.sqrt) (hx : 0 < X) (hlo : n.sqrt ≤ L*X)
    (hhi : 4*X ≤ n) (he : ∀ d ∈ E, X ≤ d ∧ d < n) :
    |scanMass S E - scanMass (SimpleMark n) E| ≤ 3/(L:ℚ) := by
  have hn : 0 < n := by omega
  obtain ⟨h1,h2⟩ := prime_sandwich hs hn hx he
  have hcount : n.sqrt.primesLE.card * L ≤ 3*X := by
    apply Nat.le_of_mul_le_mul_left _ hl
    calc
      _ = L^2 * n.sqrt.primesLE.card := by ring
      _ ≤ 3*n.sqrt := small_prime_count hk
      _ ≤ 3*(L*X) := Nat.mul_le_mul_left 3 hlo
      _ = _ := by ring
  have hsmall : (n.sqrt.primesLE.card:ℚ) / X ≤ 3/(L:ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hcount
  have hcomp : 4 * (n.sqrt.primesLE.card:ℚ) / n ≤ (n.sqrt.primesLE.card:ℚ) / X := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm 4,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) (by positivity)
  rw [abs_le]
  constructor <;> linarith

lemma scan_eq (S : ℕ → Prop) (m : ℕ) :
    greedyCost m S = ∑ d ∈ Finset.range m, if S d then w d else 0 := by
  rw [← actual_cost,total_eq]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : 0 < d
  · simp [bill,positive,hd]
  · have h : d = 0 := by omega
    simp [h,bill,positive,w]

/-- Replace the full tail by an explicit sum independent of the scan. -/
theorem truncate_at_subroot (hs : Greedy n S) {L : ℕ} (hl : 0 < L)
    (hk : L^2 * 2^(L^2) ≤ n.sqrt) (hx : 0 < X) (hlo : n.sqrt ≤ L*X)
    (hhi : 4*X ≤ n) :
    |greedyCost n S - (greedyCost X S + scanMass (SimpleMark n) (Finset.Ico X n))|
      ≤ 3/(L:ℚ) := by
  have hh : greedyCost n S = greedyCost X S + scanMass S (Finset.Ico X n) := by
    rw [scan_eq,scan_eq,scanMass,mass,Finset.sum_filter]
    exact (Finset.sum_range_add_sum_Ico _ (show X ≤ n by omega)).symm
  rw [hh,add_sub_add_left_eq_sub]
  exact subroot_transfer hs hl hk hx hlo hhi (fun _ h => Finset.mem_Ico.mp h)

/-- Both estimates hold on the very same large-gain endpoints.
X is chosen once for all greedy scans. -/
theorem two_sided_exchange (f : ℕ → ℕ) (hf : ∀ M, ∃ k, ∀ t > k, M ≤ f t)
    (K L : ℕ) (hl : 0 < L) (C : ℚ) :
    ∃ n > K, ∃ X, X = n.sqrt / L + 1 ∧ 4*X ≤ n ∧
      ∀ S, Greedy n S →
        (∀ a : ℕ, greedyCost ((Nat.log 8 n)^a + 1) S ≤ (a:ℚ) + 2) ∧
        |greedyCost n S - (greedyCost X S + scanMass (SimpleMark n) (Finset.Ico X n))|
          ≤ 3/(L:ℚ) ∧
        ∃ T F R, Swap n 1 K L S T F R ∧ (∀ d ∈ F, d ≤ f n) ∧
          C < mass F ∧ greedyCost n S + C < total n (bill T) := by
  let B := L^2 * 2^(L^2)
  let J := K + (B+8)*(B+8)
  obtain ⟨n,hn,h⟩ := slow_exchange f hf J L hl C
  have hK : K ≤ J := Nat.le_add_right _ _
  have hr : B+8 ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.le_add_left _ K).trans hn.le)
  let X := n.sqrt / L + 1
  have hd : X ≤ n.sqrt + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hi : 4*X ≤ n := by
    have h8 := (Nat.mul_le_mul_right n.sqrt (show 8 ≤ n.sqrt by omega)).trans (Nat.sqrt_le n)
    omega
  have lo : n.sqrt ≤ L*X := by
    have hm := Nat.mod_lt n.sqrt hl
    have ht := Nat.mod_add_div n.sqrt L
    unfold X
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨n,hK.trans_lt hn,X,rfl,hi,?_⟩
  intro S hs
  obtain ⟨hp,T,F,R,Y,ht,hm,hg⟩ := h S hs
  have hs' : Swap n 1 K L S T F R :=
    { Y with removed := fun a ha =>
        ⟨hK.trans_lt (Y.removed a ha).1,(Y.removed a ha).2⟩ }
  exact ⟨hp,truncate_at_subroot hs hl (show B ≤ n.sqrt by omega)
    (show 0 < X from Nat.succ_pos _) lo hi,T,F,R,hs',ht,hm,hg⟩

#print axioms composite_labels
#print axioms missing_owner
#print axioms missing_count
#print axioms prime_sandwich
#print axioms small_prime_count
#print axioms subroot_transfer
#print axioms truncate_at_subroot
#print axioms two_sided_exchange

end Erdos460.Packed.Exchange
