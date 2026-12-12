import AcquisitionFixedPoint

/-!
A dyadic prime budget for parallel reconstruction of the anchored scan.
The input E records selected late rows only. It is checked at every late
row, including omitted ones. No assumed bound on the omissions is used.
-/
namespace Erdos460.Acquisition.Clock

def rate (R j : Nat) : Nat := R * ((j+1)*(j+2))
def price (R j : Nat) : Nat := 2^j * rate R j
def Late (n R d : Nat) : Prop :=
  ∃ p, Prime p ∧ p ∣ n-d ∧ price R p.log2 ≤ d

def Gate (n : Nat) (V : Nat → Prop) (d : Nat) : Prop :=
  ∀ b, b < d → V b → Nat.Coprime (n-d) (n-b)

def next (n R : Nat) (E V : Nat → Prop) (d : Nat) : Prop :=
  d < n ∧ ((Late n R d ∧ E d) ∨ (¬ Late n R d ∧ Gate n V d))

def wave (n R : Nat) (E : Nat → Prop) : Nat → Nat → Prop
  | 0 => fun _ => False
  | t+1 => next n R E (wave n R E t)

variable {n R H d b : Nat} {E S : Nat → Prop}

/-- Every actual dependency of a nonlate row is separated on the scale
    of that row. This holds even if the guessed bits are all wrong. -/
theorem gap (hn : n ≤ 2^H) (hd : d < n) (h : ¬ Late n R d)
    (hb : b < d) (hc : ¬ Nat.Coprime (n-d) (n-b)) :
    d < (d-b) * rate R H := by
  classical
  apply Classical.byContradiction
  intro bad
  apply hc
  apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
  intro p hp hu hv
  have hgap := Nat.dvd_sub hv hu
  rw [show n-b-(n-d) = d-b by omega] at hgap
  have hle := Nat.le_of_dvd (by omega : 0 < d-b) hgap
  have h2 := hp.1
  have hj := (Nat.log2_lt (by omega : p ≠ 0)).mpr (show p < 2^H by omega)
  have hrate : rate R p.log2 ≤ rate R H :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have hlow := Nat.log2_self_le (by omega : p ≠ 0)
  exact h ⟨p,hp,hu,Nat.le_trans (Nat.mul_le_mul (Nat.le_trans hlow hle) hrate) (by omega)⟩

/-- A full round on level i grows the certified prefix by 2^i / K.
    The invariant uses cross multiplication so it also handles 2^i < K. -/
theorem stable (hn : n ≤ 2^H) (hr : 0 < R) (E : Nat → Prop)
    (i t : Nat) (ht : 1 + i * rate R H ≤ t) (hd : d < 2^i) :
    wave n R E (t+1) d ↔ wave n R E t d := by
  let K := rate R H
  have hk : 0 < K := Nat.mul_pos hr (Nat.mul_pos (by omega) (by omega))
  induction i generalizing d t with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      simp only [Nat.pow_zero] at hd
      have : d = 0 := by omega
      subst d
      simp [wave,next,Gate]
  | succ i ih =>
    have aux : ∀ j t a : Nat, 1 + i*K + j ≤ t → a*K < (K+j)*2^i →
        (wave n R E (t+1) a ↔ wave n R E t a) := by
      intro j
      induction j with
      | zero =>
        intro t a ht' ha
        rw [Nat.add_zero,Nat.mul_comm K] at ha
        exact ih t ht' (Nat.lt_of_mul_lt_mul_right ha)
      | succ j prev =>
        intro t a ht' ha
        cases t with
        | zero => omega
        | succ t =>
          by_cases hsmall : a < 2^i
          · exact ih _ (by change 1+i*K ≤ _; omega) hsmall
          by_cases han : a < n
          · by_cases hl : Late n R a
            · simp only [wave,next,hl,true_and,not_true,false_and,or_false]
            have eq : Gate n (wave n R E (t+1)) a ↔ Gate n (wave n R E t) a := by
              have dep : ∀ c, c < a → ¬ Nat.Coprime (n-a) (n-c) →
                  (wave n R E (t+1) c ↔ wave n R E t c) := by
                intro c hca hnc
                have hg : a < (a-c)*K := gap hn han hl hca hnc
                rw [Nat.sub_mul] at hg
                rw [← Nat.add_assoc, Nat.add_mul (K+j) 1, Nat.one_mul] at ha
                exact prev t c (by omega) (by omega)
              constructor
              · intro h c hca hsel
                exact Classical.byContradiction fun hnc =>
                  hnc (h c hca ((dep c hca hnc).mpr hsel))
              · intro h c hca hsel
                exact Classical.byContradiction fun hnc =>
                  hnc (h c hca ((dep c hca hnc).mp hsel))
            exact and_congr_right fun _ => or_congr Iff.rfl (and_congr Iff.rfl eq)
          · simp only [wave,next,han,false_and]
    apply aux K t d
    · rw [Nat.succ_mul] at ht
      change 1 + i*K + K ≤ t
      rwa [Nat.add_assoc]
    · rw [Nat.pow_succ] at hd
      have h' := Nat.mul_lt_mul_of_pos_right hd hk
      rw [Nat.add_mul, Nat.mul_comm K]
      rwa [Nat.mul_assoc, Nat.two_mul, Nat.mul_add] at h'

def rounds (n R : Nat) : Nat :=
  1 + (n.log2+1) * rate R (n.log2+1)

def readout (n R : Nat) (E : Nat → Prop) := wave n R E (rounds n R)

theorem fixed (hr : 0 < R) (E : Nat → Prop) (d : Nat) :
    readout n R E d ↔ next n R E (readout n R E) d := by
  by_cases h : d < n
  · have hn : n < 2^(n.log2+1) := Nat.lt_log2_self
    exact (stable (Nat.le_of_lt hn) hr E (n.log2+1) (rounds n R) (Nat.le_refl _) (by omega : d < _)).symm
  · simp [readout,rounds,Nat.add_comm 1 _,wave,next,h]

/-- Only late bits are audited. Their correctness is checked against
    the final parallel readout, including all guessed zeros. -/
def Valid (n R : Nat) (E : Nat → Prop) : Prop :=
  ∀ d, E d ↔ d < n ∧ Late n R d ∧ Gate n (readout n R E) d

def pins (n R : Nat) (S : Nat → Prop) (d : Nat) := S d ∧ Late n R d

theorem decode (hr : 0 < R) (he : Valid n R E) :
    Greedy n (readout n R E) := by
  intro d
  rw [fixed hr, next, he d]
  by_cases hl : Late n R d <;> simp [hl,Gate]

theorem reconstruct (hr : 0 < R) (hs : Greedy n S) :
    readout n R (pins n R S) = S := by
  funext a
  apply propext
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [fixed hr,next]
    by_cases hl : Late n R a
    · simp [hl,pins]
      exact fun h => ((hs a).mp h).1
    · simp only [hl,false_and,not_false_eq_true,true_and,false_or]
      rw [hs a]
      exact and_congr_right fun _ =>
        ⟨fun h b hb h' => h b hb ((ih b hb).mpr h'),
         fun h b hb h' => h b hb ((ih b hb).mp h')⟩

theorem valid_iff (hr : 0 < R) (hs : Greedy n S) :
    Valid n R E ↔ E = pins n R S := by
  constructor
  · intro he
    have heq := greedy_unique (decode hr he) hs
    funext a
    apply propext
    rw [he a,heq,pins,hs a]
    simp [Gate,and_comm,and_left_comm]
  · intro he
    subst E
    intro a
    rw [reconstruct hr hs,pins,hs a]
    simp [Gate,and_comm,and_left_comm]

/-- The mass of one band, after clearing denominators. -/
theorem scale_list (L : List Nat) (m : Nat) (hm : 0 < m)
    (h : ∀ d ∈ L, m ≤ d) : harmonic L * (m : Rat) ≤ (L.length : Rat) := by
  induction L with
  | nil => change (0 : Rat) * m ≤ 0; rw [Rat.zero_mul]; exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxp : (0:Rat) < (x:Rat) := Rat.natCast_pos.mpr (by omega)
    have hnon : 0 ≤ (1:Rat) / (x:Rat) := by
      rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr hxp)
    have he := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hx) hnon
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hxp)] at he
    have hi := ih (fun d hd => h d (by simp [hd]))
    change (1 / (x : Rat) + harmonic xs) * m ≤ ((xs.length + 1 : Nat) : Rat)
    rw [Rat.add_mul,Rat.natCast_add,Rat.add_comm]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hi) (Rat.add_le_add_left.mpr he)

def unit (x : Nat) : Rat := 1 / (x:Rat)

theorem unit_cancel (x y : Nat) (hx : 0 < x) :
    unit x * ((x*y : Nat):Rat) = (y:Rat) := by
  rw [unit,Rat.natCast_mul,← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hx)),Rat.one_mul]

theorem band_cost (hr : 0 < R) (i : Nat) (L : List Nat)
    (hlen : L.length ≤ 2^i) (h : ∀ d ∈ L, price R i ≤ d) :
    harmonic L + unit (R*(i+2)) ≤ unit (R*(i+1)) := by
  have hm : 0 < price R i :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hr (Nat.mul_pos (by omega) (by omega)))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hm)
  have lo : price R i = R*(i+2) * (2^i*(i+1)) := by
    unfold price rate
    ac_rfl
  have hi : price R i = R*(i+1) * (2^i*(i+2)) := by
    unfold price rate
    ac_rfl
  have hlo := unit_cancel (R*(i+2)) (2^i*(i+1)) (Nat.mul_pos hr (by omega))
  have hhi := unit_cancel (R*(i+1)) (2^i*(i+2)) (Nat.mul_pos hr (by omega))
  rw [← lo] at hlo
  rw [← hi] at hhi
  rw [Rat.add_mul,hlo,hhi]
  apply Rat.le_trans (Rat.add_le_add_right.mpr (scale_list L _ hm h))
  rw [← Rat.natCast_add,Rat.natCast_le_natCast,Nat.mul_add (2^i) i 2,
    Nat.mul_add (2^i) i 1,Nat.mul_one,Nat.mul_two]
  omega

theorem split_cost (L : List Nat) (P : Nat → Prop) [DecidablePred P] :
    harmonic L = harmonic (L.filter fun d => decide (P d)) +
      harmonic (L.filter fun d => !decide (P d)) := by
  induction L with
  | nil => simp [harmonic,Rat.add_zero]
  | cons d ds ih =>
    have hc (l : List Nat) : harmonic (d::l) = unit d + harmonic l := rfl
    by_cases h : P d
    · simp only [List.filter_cons,h,decide_true,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false,hc,ih,Rat.add_assoc]
    · simp only [List.filter_cons,h,decide_false,Bool.not_false,Bool.false_eq_true,
        ite_true,ite_false,hc,ih]
      exact Rat.add_left_comm _ _ _

def Below (n R i d : Nat) : Prop :=
  ∃ p, Prime p ∧ p ∣ n-d ∧ price R p.log2 ≤ d ∧ p < 2^i

theorem telescope (hs : Greedy n S) (hr : 0 < R) (i : Nat) (L : List Nat)
    (hnd : L.Nodup) (h : ∀ d ∈ L, S d ∧ Below n R i d) :
    harmonic L + unit (R*(i+1)) ≤ unit R := by
  classical
  induction i generalizing L with
  | zero =>
    cases L with
    | nil =>
      rw [Nat.mul_one]
      change 0 + unit R ≤ _
      rw [Rat.zero_add]
      exact Rat.le_refl
    | cons d ds =>
      obtain ⟨_,p,hp,_,_,hz⟩ := h d (by simp)
      have := hp.1
      simp only [Nat.pow_zero] at hz
      omega
  | succ i ih =>
    let P := Below n R i
    let U := L.filter fun d => decide (P d)
    let V := L.filter fun d => !decide (P d)
    have small := ih U (List.Nodup.sublist List.filter_sublist hnd) (by
      intro d hd
      obtain ⟨hdL,hp⟩ := List.mem_filter.mp hd
      exact ⟨(h d hdL).1, of_decide_eq_true hp⟩)
    have big : ∀ d ∈ V, price R i ≤ d ∧
        d ∈ (List.range' (2^i) (2^i)).map (owner n S) := by
      intro d hd
      obtain ⟨hdL,hno⟩ := List.mem_filter.mp hd
      have hn : ¬ Below n R i d := by simpa [P] using hno
      obtain ⟨hS,p,hp,hdiv,hm,ht⟩ := h d hdL
      have hl : 2^i ≤ p := Nat.le_of_not_lt fun hlt => hn ⟨p,hp,hdiv,hm,hlt⟩
      have hnz : p ≠ 0 := by have := hp.1; omega
      have he : p.log2 = i := by
        have hlt := (Nat.log2_lt hnz).mpr ht
        have hge : ¬ p.log2 < i := fun hlt => Nat.not_lt_of_ge hl ((Nat.log2_lt hnz).mp hlt)
        omega
      rw [he] at hm
      refine ⟨hm,List.mem_map.mpr ⟨p,?_,(owner_spec hs hp ((hs d).mp hS).1).mpr ⟨hS,hdiv⟩⟩⟩
      rw [Nat.pow_succ] at ht
      exact List.mem_range'.mpr ⟨p - 2^i,by omega,by omega⟩
    have hnV : V.Nodup := List.Nodup.sublist List.filter_sublist hnd
    have len : V.length ≤ 2^i := by
      have hl := hnV.length_le_of_subset (l₂ := (List.range' (2^i) (2^i)).map (owner n S))
        (fun {d} hd => (big d hd).2)
      simpa using hl
    have cost := band_cost hr i V len (fun d hd => (big d hd).1)
    rw [split_cost L P,Rat.add_assoc]
    exact Rat.le_trans (Rat.add_le_add_left.mpr cost) small

theorem unit_nonneg {x : Nat} (hx : 0 < x) : 0 ≤ unit x := by
  rw [unit,Rat.div_def,Rat.one_mul]
  exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hx))

theorem cost_pins (hs : Greedy n S) (hr : 0 < R) :
    greedyCost n (pins n R S) ≤ unit R := by
  classical
  let L := greedySupport n (pins n R S)
  have nd : L.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have hL : ∀ d ∈ L, S d ∧ Below n R (n.log2+1) d := by
    intro d hd
    obtain ⟨hlt,hsel⟩ := List.mem_filter.mp hd
    have hd' := List.mem_range.mp hlt
    obtain ⟨_,hsd,p,hp,hu,hv⟩ := of_decide_eq_true hsel
    have hm := Nat.le_of_dvd (by omega : 0 < n-d) hu
    have hh : n < 2^(n.log2+1) := Nat.lt_log2_self
    exact ⟨hsd,p,hp,hu,hv,by omega⟩
  have e := telescope hs hr _ L nd hL
  apply Rat.le_trans _ e
  rw [← Rat.add_zero (greedyCost n (pins n R S))]
  exact Rat.add_le_add_left.mpr (unit_nonneg (Nat.mul_pos hr (by omega)))

def residual (n R : Nat) (E : Nat → Prop) (d : Nat) :=
  readout n R E d ∧ ¬ Late n R d

theorem exact_cost (hr : 0 < R) (hs : Greedy n S) (he : Valid n R E) :
    greedyCost n S = greedyCost n E + greedyCost n (residual n R E) := by
  classical
  rw [(valid_iff hr hs).mp he]
  unfold greedyCost
  rw [split_cost _ (Late n R)]
  unfold greedySupport residual
  rw [reconstruct hr hs,List.filter_filter,List.filter_filter]
  congr 2 <;> apply List.filter_congr <;> intro d _ <;>
    apply Bool.eq_iff_iff.mpr <;> simp [pins,and_assoc,and_comm,and_left_comm]

theorem certificate (hr : 0 < R) (hs : Greedy n S) (he : Valid n R E) :
    greedyCost n (residual n R E) ≤ greedyCost n S ∧
    greedyCost n S ≤ unit R + greedyCost n (residual n R E) := by
  classical
  rw [exact_cost hr hs he]
  constructor
  · suffices h : 0 ≤ greedyCost n E by
      exact Rat.le_trans (by rw [Rat.zero_add]; exact Rat.le_refl)
        (Rat.add_le_add_right.mpr h)
    have aux (L : List Nat) (h : ∀ d ∈ L, 0 < d) : 0 ≤ harmonic L := by
      induction L with
      | nil => exact Rat.le_refl
      | cons d ds ih =>
        exact Rat.add_nonneg (unit_nonneg (h d (by simp))) (ih (fun x hx => h x (by simp [hx])))
    exact aux (greedySupport n E) (fun _ hd =>
      (of_decide_eq_true (List.mem_filter.mp hd).2).1)
  · exact Rat.add_le_add_right.mpr (by rw [(valid_iff hr hs).mp he]; exact cost_pins hs hr)

def ResidualGrowth (R : Nat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ E, Valid n R E →
    (C:Rat) ≤ greedyCost n (residual n R E)

theorem growth_iff (hr : 0 < R) : GreedyDivergence ↔ ResidualGrowth R := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (1+C)
    refine ⟨N,fun n hn E he => ?_⟩
    have h1 : unit R ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hr)
      rw [unit,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hr)),Rat.one_mul]
      exact Rat.natCast_le_natCast.mpr hr
    have h2 := Rat.le_trans (hN n hn _ (selected_greedy n))
      (certificate hr (selected_greedy n) he).2
    change (((1+C):Nat):Rat) ≤ _ at h2
    rw [Rat.natCast_add] at h2
    exact Rat.add_le_add_left.mp (Rat.le_trans h2 (Rat.add_le_add_right.mpr h1))
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,fun n hn S hs => ?_⟩
    have he : Valid n R (pins n R S) := (valid_iff hr hs).mpr rfl
    exact Rat.le_trans (hN n hn _ he) (certificate hr hs he).1

/-- At cutoff X one needs at most one positive bit per prime below 2^j
    when the j-th price has not been reached. Zeros need no storage. -/
theorem local_count {X j : Nat} (hr : 0 < R) (he : Valid n R E)
    (hX : X < price R j) (L : List Nat) (hnd : L.Nodup)
    (h : ∀ d ∈ L, E d ∧ d ≤ X) : L.length ≤ 2^j := by
  have hs := selected_greedy n
  rw [(valid_iff hr hs).mp he] at h
  have sub : L ⊆ (List.range (2^j)).map (owner n (selected n)) := by
    intro d hd
    obtain ⟨⟨hS,p,hp,hdiv,hprice⟩,hle⟩ := h d hd
    have hlog : p.log2 < j := by
      apply Nat.lt_of_not_ge
      intro hge
      have hmon : price R j ≤ price R p.log2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hge)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      omega
    have hlt := (Nat.log2_lt (by have := hp.1; omega : p ≠ 0)).mp hlog
    exact List.mem_map.mpr ⟨p,List.mem_range.mpr hlt,
      (owner_spec hs hp ((hs d).mp hS).1).mpr ⟨hS,hdiv⟩⟩
  simpa using hnd.length_le_of_subset sub

/-- Deleting one late bit can release many rows. The remaining bits may
    be any subset of genuine selections. This includes both deleting only
    b from the true pins and the all-zero shortcut. -/
theorem release (hr : 0 < R) (hs : Greedy n S)
    {a : Nat} (ha : a < n) (hl : ¬ Late n R a)
    (hb : b < a) (hsb : S b) (hg : ¬ Nat.Coprime (n-a) (n-b))
    (subset : ∀ c, E c → S c) (off : ¬ E b)
    (h : ∀ c, c < a → ¬ Nat.Coprime (n-a) (n-c) →
      (c = b ∧ Late n R c) ∨ (0 < c ∧ ¬ Nat.Coprime (n-c) n)) :
    ¬ S a ∧ residual n R E a := by
  have hzero : readout n R E 0 := by
    apply (fixed hr E 0).mpr
    refine ⟨by omega,Or.inr ⟨?_,fun c hc => by omega⟩⟩
    rintro ⟨p,_,_,he⟩
    have pos : 0 < price R p.log2 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hr (Nat.mul_pos (by omega) (by omega)))
    omega
  refine ⟨fun hsa => hg (((hs a).mp hsa).2 b hb hsb),?_,hl⟩
  apply (fixed hr E a).mpr
  refine ⟨ha,Or.inr ⟨hl,?_⟩⟩
  intro c hc hsel
  apply Classical.byContradiction
  intro hnc
  have htrue : ¬ E c := by
    intro hpin
    rcases h c hc hnc with ⟨he,_⟩ | ⟨hc0,hn⟩
    · subst c
      exact off hpin
    · exact hn (((hs c).mp (subset c hpin)).2 0 hc0 (greedy_zero hs (by omega)))
  obtain ⟨_,hx | ⟨hlc,hgate⟩⟩ := (fixed hr E c).mp hsel
  · exact htrue hx.2
  rcases h c hc hnc with ⟨_,he⟩ | ⟨hc0,hn⟩
  · exact hlc he
  · exact hn (hgate 0 hc0 hzero)

set_option maxRecDepth 2000 in
theorem false_empty :
    selected 110 17 ∧ Late 110 1 17 ∧ ¬ selected 110 79 ∧
    residual 110 1 (fun _ => False) 79 := by
  have hs := selected_greedy 110
  have h0 := greedy_zero hs (by decide)
  have hb : selected 110 17 := by
    refine (hs 17).mpr ⟨by decide,?_⟩
    intro b hlt hsel
    by_cases hz : b = 0
    · subst b
      decide
    have ht : (List.range 17).all (fun c =>
        decide (Nat.gcd (110-c) 110 = 1 → Nat.gcd (110-17) (110-c) = 1)) = true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ht b (List.mem_range.mpr hlt))
      (((hs b).mp hsel).2 0 (by omega) h0)
  have hp : Prime 3 := by
    refine ⟨by decide,fun d hd => ?_⟩
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    have hd0 : d ≠ 0 := by intro h; subst d; simp at hd
    have hd2 : d ≠ 2 := by intro h; subst d; exact (by decide : ¬ 2 ∣ 3) hd
    omega
  have hl : Late 110 1 17 := ⟨3,hp,by decide,by decide⟩
  have hn : ¬ Late 110 1 79 := by
    rintro ⟨p,hp',hu,hv⟩
    have hle : p ≤ 31 := Nat.le_of_dvd (by decide : 0 < 110-79) hu
    have ht : (List.range 32).all (fun q => decide
      (1 < q → (110-79) % q = 0 → 79 < price 1 q.log2)) = true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp ht p (List.mem_range.mpr (by omega)))
      hp'.1 (Nat.mod_eq_zero_of_dvd hu)
    omega
  refine ⟨hb,hl,release (by decide) hs (by decide) hn (by decide) hb (by decide)
    (fun _ h => False.elim h) (fun h => h) ?_⟩
  intro c hc hx
  have ht : (List.range 79).all (fun a => decide
    (Nat.gcd (110-79) (110-a) ≠ 1 → a = 17 ∨ a = 48)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp ht c (List.mem_range.mpr hc)) hx with h|h
  · subst c
    exact Or.inl ⟨rfl,hl⟩
  · subst c
    exact Or.inr ⟨by decide,by decide⟩
#print axioms gap
#print axioms stable
#print axioms fixed
#print axioms decode
#print axioms reconstruct
#print axioms valid_iff
#print axioms scale_list
#print axioms unit_cancel
#print axioms band_cost
#print axioms split_cost
#print axioms telescope
#print axioms unit_nonneg
#print axioms cost_pins
#print axioms exact_cost
#print axioms certificate
#print axioms growth_iff
#print axioms local_count
#print axioms release
#print axioms false_empty
end Erdos460.Acquisition.Clock
