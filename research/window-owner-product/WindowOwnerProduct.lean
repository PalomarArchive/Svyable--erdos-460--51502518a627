import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true
namespace Erdos460.Acquisition

/-- A positive chronological blocker larger than the reserved cutoff. -/
def WindowBlocker (n Y : Nat) (tau : Nat → Nat) (d r : Nat) : Prop :=
  Prime r ∧ Y < r ∧ r ∣ n-d ∧ 0 < tau r ∧ tau r < d ∧ r ∣ d-tau r

theorem window_blocker_exists {n Y d p : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : d < n) (hp : Prime p) (hpd : p ∣ n-d)
    (ht : d < tau p) (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n) :
    ∃ r, WindowBlocker n Y tau d r := by
  obtain ⟨r,hr,_,hrd,hrt,_⟩ := delayed_gap h hd hp hpd ht
  have hn : ¬ r ∣ n := fun hdiv =>
    Nat.not_coprime_of_dvd_of_dvd hr.1 hrd hdiv he
  have hlarge : Y < r := by
    by_cases hle : r ≤ Y
    · exact False.elim (hn (hw r hr hle))
    · omega
  have hrmark := h.incidence r hr (by omega)
  have hpos : 0 < tau r := by
    by_cases hz : tau r = 0
    · rw [hz, Nat.sub_zero] at hrmark
      exact False.elim (hn hrmark)
    · omega
  have hgap := Nat.dvd_sub hrmark hrd
  rw [show n-tau r-(n-d)=d-tau r by omega] at hgap
  exact ⟨r,hr,hlarge,hrd,hpos,hrt,hgap⟩

theorem window_distinct_prime_coprime {r s : Nat}
    (hr : Prime r) (hs : Prime s) (hne : r ≠ s) : Nat.Coprime r s := by
  change Nat.gcd r s = 1
  rcases hr.2 _ (Nat.gcd_dvd_left r s) with h1 | h2
  · exact h1
  · have hrs : r ∣ s := h2 ▸ Nat.gcd_dvd_right r s
    rcases hs.2 r hrs with h1 | h2
    · have := hr.1
      omega
    · exact False.elim (hne h2)

/-- All eligible delayed rows in a short window admit simultaneous
witnesses. Different rows have coprime blocker labels, not necessarily
different owner offsets. -/
theorem window_blocker_map {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows : List Nat) (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n) :
    ∃ r : Nat → Nat, (∀ d ∈ rows, WindowBlocker n Y tau d (r d)) ∧
      rows.Pairwise (fun d e => Nat.Coprime (r d) (r e)) := by
  classical
  have hex : ∀ d, d ∈ rows → ∃ r, WindowBlocker n Y tau d r := by
    intro d hd
    obtain ⟨_,_,hdn,hp,hpd,ht,he⟩ := hr d hd
    exact window_blocker_exists h hdn hp hpd ht he hw
  let r : Nat → Nat := fun d => if hd : d ∈ rows then Classical.choose (hex d hd) else 1
  have hb : ∀ d ∈ rows, WindowBlocker n Y tau d (r d) := by
    intro d hd
    simpa [r,hd] using Classical.choose_spec (hex d hd)
  refine ⟨r,hb,hs.imp_of_mem ?_⟩
  intro d e hd he hde
  obtain ⟨hp,hY,hdiv,_,_,_⟩ := hb d hd
  obtain ⟨hq,_,hdiv',_,_,_⟩ := hb e he
  apply window_distinct_prime_coprime hp hq
  intro heq
  rw [← heq] at hdiv'
  have hg := Nat.dvd_sub hdiv hdiv'
  have hdn := (hr d hd).2.2.1
  have hen := (hr e he).2.2.1
  rw [show n-d-(n-e)=e-d by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0 < e-d) hg
  have hlo := (hr d hd).1
  have hhi := (hr e he).2.1
  omega

private theorem member_dvd_product {r : Nat} {xs : List Nat} (h : r ∈ xs) :
    r ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rw [List.prod_cons]
    rcases h with rfl | h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

private theorem coprime_product {r : Nat} (xs : List Nat)
    (h : ∀ q ∈ xs, Nat.Coprime r q) : Nat.Coprime r xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (ih (fun s hs => h s (List.mem_cons_of_mem q hs)))

private theorem product_dvd_of_coprime {m : Nat} (xs : List Nat)
    (hc : xs.Pairwise Nat.Coprime) (hd : ∀ p ∈ xs, p ∣ m) :
    xs.prod ∣ m := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    rw [List.pairwise_cons] at hc
    exact (coprime_product ps hc.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hc.2 (fun q hq => hd q (List.mem_cons_of_mem p hq)))

private theorem power_le_product (Y : Nat) (xs : List Nat)
    (h : ∀ p ∈ xs, Y ≤ p) : Y ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun q hq => h q (List.mem_cons_of_mem p hq))) (h p (by simp))

/-- Owner fibre: a single earlier owner has to pay a distinct prime
for each assigned close row. Its available product divides not merely
its mark, but the gcd with the product of all later row gaps.
This is a sharper, witness-independent owner capacity. -/
theorem window_owner_gcd_capacity {n Y a : Nat} {tau r : Nat → Nat}
    (h : Ledger n tau) (ha : a < n) (rows : List Nat)
    (hb : ∀ d ∈ rows, WindowBlocker n Y tau d (r d))
    (hc : rows.Pairwise (fun d e => Nat.Coprime (r d) (r e))) :
    let fibre := rows.filter (fun d => tau (r d) == a)
    let gaps := (rows.filter (fun d => a < d)).map (fun d => d-a)
    let labels := fibre.map r
    labels.prod ∣ Nat.gcd (n-a) gaps.prod ∧
      (Y+1)^fibre.length ≤ Nat.gcd (n-a) gaps.prod := by
  dsimp only
  let fibre := rows.filter (fun d => tau (r d) == a)
  let gaps := (rows.filter (fun d => a < d)).map (fun d => d-a)
  let labels := fibre.map r
  change labels.prod ∣ Nat.gcd (n-a) gaps.prod ∧
      (Y+1)^fibre.length ≤ Nat.gcd (n-a) gaps.prod
  have hcop : labels.Pairwise Nat.Coprime :=
    (hc.filter _).map r (fun _ _ h => h)
  have hprops : ∀ q ∈ labels, Prime q ∧ Y < q ∧ q ∣ n-a ∧ q ∣ gaps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hdr,heq⟩ := List.mem_filter.mp hd
    have he : tau (r d) = a := by simpa using heq
    obtain ⟨hp,hY,_,_,hlt,hgap⟩ := hb d hdr
    have hmark := h.incidence (r d) hp (by omega)
    rw [he] at hmark hlt hgap
    have hmem : d-a ∈ gaps := List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨hdr,by simpa using hlt⟩,rfl⟩
    exact ⟨hp,hY,hmark,Nat.dvd_trans hgap (member_dvd_product hmem)⟩
  have hdiv := product_dvd_of_coprime labels hcop (fun q hq =>
    Nat.dvd_gcd (hprops q hq).2.2.1 (hprops q hq).2.2.2)
  refine ⟨hdiv,?_⟩
  have hp := power_le_product (Y+1) labels (fun q hq => by
    have := (hprops q hq).2.1
    omega)
  have he : labels.length = fibre.length := List.length_map r
  rw [he] at hp
  exact Nat.le_trans hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv)

/-- The arithmetic ceiling of one earlier owner, using every future row
in the window, independently of which blocker witnesses are selected. -/
def windowOwnerGcd (n : Nat) (rows : List Nat) (a : Nat) : Nat :=
  Nat.gcd (n-a) ((rows.filter (fun d => a < d)).map (fun d => d-a)).prod

private theorem product_positive (xs : List Nat) (h : ∀ q ∈ xs, 0 < q) :
    0 < xs.prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h q (by simp)) (ih (fun p hp => h p (List.mem_cons_of_mem q hp)))

/-- Global product capacity: all close eligible delayed rows must fit in
the gcd budgets of their actual earlier owners. No distinct-owner
hypothesis and no selection of one canonical blocker per owner is needed. -/
theorem window_global_gcd_capacity {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < n)
    (hcover : ∀ q, Prime q → 0 < tau q → tau q < L+Y → tau q ∈ owners) :
    (Y+1)^rows.length ≤ (owners.map (windowOwnerGcd n rows)).prod := by
  obtain ⟨r,hb,hc⟩ := window_blocker_map h rows hs hw hr
  let caps := owners.map (windowOwnerGcd n rows)
  have hcop : (rows.map r).Pairwise Nat.Coprime := hc.map r (fun _ _ h => h)
  have hdiv : ∀ q ∈ rows.map r, q ∣ caps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp,_,_,hpos,hlt,hgap⟩ := hb d hd
    have hu := (hr d hd).2.1
    have hown := hcover (r d) hp hpos (by omega)
    have hmark := h.incidence (r d) hp (by have := (hr d hd).2.2.1; omega)
    have hmem : d-tau (r d) ∈
        (rows.filter (fun e => tau (r d) < e)).map (fun e => e-tau (r d)) :=
      List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,by simpa using hlt⟩,rfl⟩
    have hcap : r d ∣ windowOwnerGcd n rows (tau (r d)) :=
      Nat.dvd_gcd hmark (Nat.dvd_trans hgap (member_dvd_product hmem))
    have hcapmem : windowOwnerGcd n rows (tau (r d)) ∈ caps :=
      List.mem_map.mpr ⟨tau (r d),hown,rfl⟩
    exact Nat.dvd_trans hcap (member_dvd_product hcapmem)
  have hprod := product_dvd_of_coprime (rows.map r) hcop hdiv
  have hpos : 0 < caps.prod := product_positive caps (by
    intro c hc
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hc
    exact Nat.gcd_pos_of_pos_left _ (by have := ha a ham; omega))
  have hpow := power_le_product (Y+1) (rows.map r) (by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    have := (hb d hd).2.1
    omega)
  rw [List.length_map] at hpow
  exact Nat.le_trans hpow (Nat.le_of_dvd hpos hprod)

/-- A capacity deficit rules out simultaneous delay: some prime is
acquired by its candidate row. This is a finite forcing certificate,
not an asymptotic supply or selected-weight lower bound. -/
theorem window_capacity_forces_timely {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < n)
    (hcover : ∀ q, Prime q → 0 < tau q → tau q < L+Y → tau q ∈ owners)
    (hdef : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^rows.length) :
    ∃ d ∈ rows, tau (p d) ≤ d := by
  classical
  apply Classical.byContradiction
  intro hex
  have hd : ∀ d ∈ rows, d < tau (p d) := by
    intro d hm
    apply Classical.byContradiction
    intro hbad
    exact hex ⟨d,hm,by omega⟩
  have hall : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n := by
    intro d hm
    obtain ⟨hL,hU,hn,hp,hdiv,he⟩ := hr d hm
    exact ⟨hL,hU,hn,hp,hdiv,hd d hm,he⟩
  have hc := window_global_gcd_capacity h rows owners hs hw hall ha hcover
  omega

/-- Prefix-only forcing. To exclude an entirely empty future window,
only the earlier owner list is needed. Each candidate must carry an
anchor-eligible prime not acquired before the window. A deficit in the
prefix gcd capacity forces a genuinely fresh offset in that window. -/
theorem prefix_capacity_forces_fresh {n Y L : Nat} {tau p : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·)) (horizon : L+Y < n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧
      Prime (p d) ∧ p d ∣ n-d ∧ L ≤ tau (p d) ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < L)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners)
    (hdef : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^rows.length) :
    ∃ a, L ≤ a ∧ a ≤ L+Y ∧ Fresh n tau a := by
  classical
  apply Classical.byContradiction
  intro hempty
  have hsch := ledger_to_schedule h
  have hexclude : ∀ q, Prime q → tau q ≤ L+Y → tau q < L := by
    intro q hq hqbound
    apply Classical.byContradiction
    intro hn
    have hqfresh := ((hsch.owns q hq _ (by omega)).mp rfl).1
    exact hempty ⟨tau q,by omega,hqbound,hqfresh⟩
  have hall : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Prime (p d) ∧ p d ∣ n-d ∧ d < tau (p d) ∧ Nat.Coprime (n-d) n := by
    intro d hd
    obtain ⟨hlo,hhi,hp,hpd,ht,he⟩ := hr d hd
    have hdelay : d < tau (p d) := by
      apply Classical.byContradiction
      intro hbad
      have hh := hexclude (p d) hp (by omega)
      omega
    exact ⟨hlo,hhi,by omega,hp,hpd,hdelay,he⟩
  have hc := window_global_gcd_capacity h rows owners hs hw hall
    (fun a hm => by have := ha a hm; omega)
    (fun q hq hpos hlt => hprefix q hq hpos (hexclude q hq (by omega)))
  omega

/-- In a wheel-width interval the anchor-eligible marks cannot conflict
with each other. Their selection is determined by the owner prefix alone. -/
theorem short_window_fresh_iff_prefix {n Y L d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hlo : L ≤ d) (hhi : d ≤ L+Y) (hd : d < n)
    (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n) :
    Fresh n tau d ↔ ∀ q, Prime q → q ∣ n-d → L ≤ tau q := by
  constructor
  · intro hf q hq hqd
    exact Nat.le_trans hlo (hf.2 q hq hqd)
  · intro hpfx
    refine ⟨hd,?_⟩
    intro q hq hqd
    apply Classical.byContradiction
    intro hbad
    have hlow := hpfx q hq hqd
    have hn : ¬ q ∣ n := fun hdiv =>
      Nat.not_coprime_of_dvd_of_dvd hq.1 hqd hdiv he
    have hlarge : Y < q := by
      by_cases hle : q ≤ Y
      · exact False.elim (hn (hw q hq hle))
      · omega
    have ho := h.incidence q hq (by omega)
    have hg := Nat.dvd_sub ho hqd
    rw [show n-tau q-(n-d)=d-tau q by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0 < d-tau q) hg
    omega

/-- Every rejected eligible row in a short window has a positive
blocker strictly before the window; intra-window blocking is impossible. -/
theorem short_window_rejected_blocker {n Y L d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hlo : L ≤ d) (hhi : d ≤ L+Y) (hd : d < n)
    (he : Nat.Coprime (n-d) n)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hbad : ¬ Fresh n tau d) :
    ∃ r, WindowBlocker n Y tau d r ∧ tau r < L := by
  classical
  have hex : ∃ r, Prime r ∧ r ∣ n-d ∧ tau r < L := by
    apply Classical.byContradiction
    intro hn
    apply hbad
    apply (short_window_fresh_iff_prefix h hlo hhi hd he hw).mpr
    intro q hq hqd
    apply Classical.byContradiction
    intro hlt
    exact hn ⟨q,hq,hqd,by omega⟩
  obtain ⟨r,hr,hrd,hrt⟩ := hex
  have hn : ¬ r ∣ n := fun hdiv =>
    Nat.not_coprime_of_dvd_of_dvd hr.1 hrd hdiv he
  have hlarge : Y < r := by
    by_cases hle : r ≤ Y
    · exact False.elim (hn (hw r hr hle))
    · omega
  have hmark := h.incidence r hr (by omega)
  have hpos : 0 < tau r := by
    by_cases hz : tau r = 0
    · rw [hz,Nat.sub_zero] at hmark
      exact False.elim (hn hmark)
    · omega
  have hgap := Nat.dvd_sub hmark hrd
  rw [show n-tau r-(n-d)=d-tau r by omega] at hgap
  exact ⟨r,⟨hr,hlarge,hrd,hpos,by omega,hgap⟩,hrt⟩

/-- Quantitative prefix capacity for ANY rejected sublist, including
rows with no unacquired prime. The ceiling is computed on the entire
eligible row set, not on the unknown rejected sublist. -/
theorem prefix_rejected_product_bound {n Y L : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows rejected owners : List Nat)
    (hs : rejected.Pairwise (· < ·)) (hsub : ∀ d ∈ rejected, d ∈ rows)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rejected, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Nat.Coprime (n-d) n ∧ ¬ Fresh n tau d)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners) :
    (Y+1)^rejected.length ≤ (owners.map (windowOwnerGcd n rows)).prod := by
  classical
  have hex : ∀ d, d ∈ rejected → ∃ r, WindowBlocker n Y tau d r ∧ tau r < L := by
    intro d hd
    obtain ⟨hlo,hhi,hn,he,hbad⟩ := hr d hd
    exact short_window_rejected_blocker h hlo hhi hn he hw hbad
  let r : Nat → Nat := fun d => if hd : d ∈ rejected then Classical.choose (hex d hd) else 1
  have hb : ∀ d ∈ rejected, WindowBlocker n Y tau d (r d) ∧ tau (r d) < L := by
    intro d hd
    simpa [r,hd] using Classical.choose_spec (hex d hd)
  have hpairs : rejected.Pairwise (fun d e => Nat.Coprime (r d) (r e)) := by
    apply hs.imp_of_mem
    intro d e hd he hde
    obtain ⟨hp,hY,hdiv,_,_,_⟩ := (hb d hd).1
    obtain ⟨hq,_,hdiv',_,_,_⟩ := (hb e he).1
    apply window_distinct_prime_coprime hp hq
    intro heq
    rw [← heq] at hdiv'
    have hg := Nat.dvd_sub hdiv hdiv'
    have hdn := (hr d hd).2.2.1
    have hen := (hr e he).2.2.1
    rw [show n-d-(n-e)=e-d by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0 < e-d) hg
    have hlo := (hr d hd).1
    have hhi := (hr e he).2.1
    omega
  let caps := owners.map (windowOwnerGcd n rows)
  have hcop : (rejected.map r).Pairwise Nat.Coprime := hpairs.map r (fun _ _ h => h)
  have hdiv : ∀ q ∈ rejected.map r, q ∣ caps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp,_,_,hpos,hlt,hgap⟩ := (hb d hd).1
    have hown := hprefix (r d) hp hpos (hb d hd).2
    have hmark := h.incidence (r d) hp (by have := (hr d hd).2.2.1; omega)
    have hmem : d-tau (r d) ∈
        (rows.filter (fun e => tau (r d) < e)).map (fun e => e-tau (r d)) :=
      List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hsub d hd,by simpa using hlt⟩,rfl⟩
    have hcap : r d ∣ windowOwnerGcd n rows (tau (r d)) :=
      Nat.dvd_gcd hmark (Nat.dvd_trans hgap (member_dvd_product hmem))
    exact Nat.dvd_trans hcap (member_dvd_product (List.mem_map.mpr ⟨tau (r d),hown,rfl⟩))
  have hprod := product_dvd_of_coprime (rejected.map r) hcop hdiv
  have hpos : 0 < caps.prod := product_positive caps (by
    intro c hc
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hc
    exact Nat.gcd_pos_of_pos_left _ (by have := ha a ham; omega))
  have hpow := power_le_product (Y+1) (rejected.map r) (by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    have := (hb d hd).1.2.1
    omega)
  rw [List.length_map] at hpow
  exact Nat.le_trans hpow (Nat.le_of_dvd hpos hprod)

/-- Direct cardinality form: a finite prefix capacity below the next
power excludes more than K rejected rows in the short window. -/
theorem prefix_rejected_count_le {n Y L K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows rejected owners : List Nat)
    (hs : rejected.Pairwise (· < ·)) (hsub : ∀ d ∈ rejected, d ∈ rows)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rejected, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Nat.Coprime (n-d) n ∧ ¬ Fresh n tau d)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners)
    (hcap : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^(K+1)) :
    rejected.length ≤ K := by
  have hbound := prefix_rejected_product_bound h rows rejected owners hs hsub hw hr ha hprefix
  apply Classical.byContradiction
  intro hbad
  have hpow := Nat.pow_le_pow_right (by omega : 0 < Y+1)
    (by omega : K+1 ≤ rejected.length)
  omega

open Classical in
noncomputable def freshFlag (n : Nat) (tau : Nat → Nat) (d : Nat) : Bool :=
  decide (Fresh n tau d)

private theorem filter_partition_length (f : Nat → Bool) (rows : List Nat) :
    (rows.filter f).length + (rows.filter (fun d => !f d)).length = rows.length := by
  induction rows with
  | nil => simp
  | cons d ds ih =>
    cases hf : f d <;> simp [hf] <;> omega

/-- Quantitative selection floor on an entire eligible short window.
The prefix alone supplies the capacity; at most K rows can be rejected
if that capacity is below the (K+1)-st power of the cutoff plus one. -/
theorem prefix_selected_count_lower {n Y L K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· < ·))
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ n)
    (hr : ∀ d ∈ rows, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧ Nat.Coprime (n-d) n)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → 0 < tau q → tau q < L → tau q ∈ owners)
    (hcap : (owners.map (windowOwnerGcd n rows)).prod < (Y+1)^(K+1)) :
    rows.length-K ≤ (rows.filter (freshFlag n tau)).length := by
  classical
  let rejected := rows.filter (fun d => !freshFlag n tau d)
  have hsub : ∀ d ∈ rejected, d ∈ rows := fun d hd => (List.mem_filter.mp hd).1
  have hbad : ∀ d ∈ rejected, L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
      Nat.Coprime (n-d) n ∧ ¬ Fresh n tau d := by
    intro d hd
    obtain ⟨hlo,hhi,hn,he⟩ := hr d (hsub d hd)
    refine ⟨hlo,hhi,hn,he,?_⟩
    have hf := (List.mem_filter.mp hd).2
    simpa [freshFlag] using hf
  have hc := prefix_rejected_count_le h rows rejected owners
    (hs.filter _) hsub hw hbad ha hprefix hcap
  have hsum := filter_partition_length (freshFlag n tau) rows
  change (rows.filter (freshFlag n tau)).length + rejected.length = rows.length at hsum
  omega

/-- A row-specific roughness certificate, valid at arbitrary anchors.
The row price need not be the exact least prime factor. -/
def PricedRow (n Y L : Nat) (price : Nat → Nat) (d : Nat) : Prop :=
  L ≤ d ∧ d ≤ L+Y ∧ d < n ∧
    Y < price d ∧ ∀ q, Prime q → q ∣ n-d → price d ≤ q

theorem priced_row_prefix_blocker {n Y L d : Nat} {tau price : Nat → Nat}
    (h : Ledger n tau) (hr : PricedRow n Y L price d)
    (hbad : ¬ Fresh n tau d) :
    ∃ q, Prime q ∧ price d ≤ q ∧ q ∣ n-d ∧ tau q < L ∧ q ∣ d-tau q := by
  obtain ⟨hlo,hhi,hn,hprice,hp⟩ := hr
  classical
  have hex : ∃ q, Prime q ∧ q ∣ n-d ∧ tau q < d := by
    apply Classical.byContradiction
    intro hh
    apply hbad
    refine ⟨hn,?_⟩
    intro q hq hqd
    apply Classical.byContradiction
    intro hlt
    exact hh ⟨q,hq,hqd,by omega⟩
  obtain ⟨q,hq,hqd,hqt⟩ := hex
  have hqprice := hp q hq hqd
  have hmark := h.incidence q hq (by omega)
  have hg := Nat.dvd_sub hmark hqd
  rw [show n-tau q-(n-d)=d-tau q by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0 < d-tau q) hg
  exact ⟨q,hq,hqprice,hqd,by omega,hg⟩

private theorem product_map_le {f g : Nat → Nat} (xs : List Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).prod ≤ (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- All anchors, no wheel-divisibility hypothesis. Every rejected
priced row consumes its own tariff, and the product of these tariffs
is bounded by prefix gcd capacity. The anchor zero is included in
the covering prefix. -/
theorem priced_rejected_product_bound {n Y L : Nat} {tau price : Nat → Nat}
    (h : Ledger n tau) (rows rejected owners : List Nat)
    (hs : rejected.Pairwise (· ≠ ·)) (hsub : ∀ d ∈ rejected, d ∈ rows)
    (hr : ∀ d ∈ rejected, PricedRow n Y L price d ∧ ¬ Fresh n tau d)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → tau q < L → tau q ∈ owners) :
    (rejected.map price).prod ≤ (owners.map (windowOwnerGcd n rows)).prod := by
  classical
  have hex : ∀ d, d ∈ rejected →
      ∃ q, Prime q ∧ price d ≤ q ∧ q ∣ n-d ∧ tau q < L ∧ q ∣ d-tau q := by
    intro d hd
    exact priced_row_prefix_blocker h (hr d hd).1 (hr d hd).2
  let r : Nat → Nat := fun d => if hd : d ∈ rejected then Classical.choose (hex d hd) else 1
  have hb : ∀ d ∈ rejected,
      Prime (r d) ∧ price d ≤ r d ∧ r d ∣ n-d ∧ tau (r d) < L ∧ r d ∣ d-tau (r d) := by
    intro d hd
    simpa [r,hd] using Classical.choose_spec (hex d hd)
  have hpairs : rejected.Pairwise (fun d e => Nat.Coprime (r d) (r e)) := by
    apply hs.imp_of_mem
    intro d e hd he hne
    obtain ⟨hp,hprice,hdiv,_,_⟩ := hb d hd
    obtain ⟨hq,_,hdiv',_,_⟩ := hb e he
    apply window_distinct_prime_coprime hp hq
    intro heq
    rw [← heq] at hdiv'
    obtain ⟨hdlo,hdhi,hdn,hdprice,_⟩ := (hr d hd).1
    obtain ⟨helo,hehi,hen,_,_⟩ := (hr e he).1
    by_cases hde : d < e
    · have hg := Nat.dvd_sub hdiv hdiv'
      rw [show n-d-(n-e)=e-d by omega] at hg
      have hle := Nat.le_of_dvd (by omega : 0 < e-d) hg
      omega
    · have hg := Nat.dvd_sub hdiv' hdiv
      rw [show n-e-(n-d)=d-e by omega] at hg
      have hle := Nat.le_of_dvd (by omega : 0 < d-e) hg
      omega
  let caps := owners.map (windowOwnerGcd n rows)
  have hcop : (rejected.map r).Pairwise Nat.Coprime := hpairs.map r (fun _ _ h => h)
  have hdiv : ∀ q ∈ rejected.map r, q ∣ caps.prod := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hp,_,_,hlt,hgap⟩ := hb d hd
    obtain ⟨hlo,_,hn,_,_⟩ := (hr d hd).1
    have hown := hprefix (r d) hp hlt
    have hmark := h.incidence (r d) hp (by omega)
    have hmem : d-tau (r d) ∈
        (rows.filter (fun e => tau (r d) < e)).map (fun e => e-tau (r d)) :=
      List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hsub d hd,by
        have hlt' : tau (r d) < d := by omega
        simpa using hlt'⟩,rfl⟩
    have hcap : r d ∣ windowOwnerGcd n rows (tau (r d)) :=
      Nat.dvd_gcd hmark (Nat.dvd_trans hgap (member_dvd_product hmem))
    exact Nat.dvd_trans hcap (member_dvd_product (List.mem_map.mpr ⟨tau (r d),hown,rfl⟩))
  have hprod := product_dvd_of_coprime (rejected.map r) hcop hdiv
  have hpos : 0 < caps.prod := product_positive caps (by
    intro c hc
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp hc
    exact Nat.gcd_pos_of_pos_left _ (by have := ha a ham; omega))
  exact Nat.le_trans (product_map_le rejected (fun d hd => (hb d hd).2.1))
    (Nat.le_of_dvd hpos hprod)

private theorem sorted_prefix_product_le {xs ys : List Nat}
    (h : ys.Sublist xs) (hs : xs.Pairwise (· ≤ ·)) :
    (xs.take ys.length).prod ≤ ys.prod := by
  induction h with
  | slnil => simp
  | @cons ys xs a h ih =>
    rw [List.pairwise_cons] at hs
    have hih := ih hs.2
    cases hlen : ys.length with
    | zero =>
      simpa [hlen] using hih
    | succ k =>
      have hk : k < xs.length := by have := h.length_le; omega
      rw [List.take_succ_cons,List.prod_cons]
      rw [hlen,List.take_succ_eq_append_getElem hk,List.prod_append] at hih
      simp only [List.prod_cons,List.prod_nil,Nat.mul_one] at hih
      have hle := hs.1 xs[k] (List.getElem_mem hk)
      rw [Nat.mul_comm a]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hle) hih
  | @cons_cons ys xs a h ih =>
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons,List.take_succ_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih hs.2)

/-- Direct count floor from the product of the K+1 cheapest row
tariffs. Rows are listed in nondecreasing price order, with distinct
offsets. No assumption on n beyond the listed hypotheses. -/
theorem priced_selected_count_lower {n Y L K : Nat} {tau price : Nat → Nat}
    (h : Ledger n tau) (rows owners : List Nat)
    (hs : rows.Pairwise (· ≠ ·))
    (hsort : rows.Pairwise (fun d e => price d ≤ price e))
    (hr : ∀ d ∈ rows, PricedRow n Y L price d)
    (ha : ∀ a ∈ owners, a < n)
    (hprefix : ∀ q, Prime q → tau q < L → tau q ∈ owners)
    (hcap : (owners.map (windowOwnerGcd n rows)).prod <
      ((rows.take (K+1)).map price).prod) :
    rows.length-K ≤ (rows.filter (freshFlag n tau)).length := by
  classical
  let rejected := rows.filter (fun d => !freshFlag n tau d)
  have hsub : rejected.Sublist rows := List.filter_sublist
  have hbad : ∀ d ∈ rejected, PricedRow n Y L price d ∧ ¬ Fresh n tau d := by
    intro d hd
    have hf := (List.mem_filter.mp hd).2
    exact ⟨hr d (hsub.subset hd),by simpa [freshFlag] using hf⟩
  have hp := priced_rejected_product_bound h rows rejected owners
    (hs.sublist hsub) hsub.subset hbad ha hprefix
  have hlen : rejected.length ≤ K := by
    apply Classical.byContradiction
    intro hn
    have htake := List.take_sublist (K+1) rejected
    have hmap := (htake.trans hsub).map price
    have hsort' : (rows.map price).Pairwise (· ≤ ·) := hsort.map _ (fun _ _ h => h)
    have hlow := sorted_prefix_product_le hmap hsort'
    have he : ((rejected.take (K+1)).map price).length = K+1 := by
      rw [List.length_map,List.length_take]
      omega
    rw [he,← List.map_take] at hlow
    have hle : ((rejected.take (K+1)).map price).prod ≤ (rejected.map price).prod := by
      have hsplit := congrArg (fun xs => (xs.map price).prod) (List.take_append_drop (K+1) rejected)
      simp only [List.map_append,List.prod_append] at hsplit
      have hpos : 0 < ((rejected.drop (K+1)).map price).prod := product_positive _ (by
        intro q hq
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
        have hmem : d ∈ rejected := (List.drop_sublist _ _).subset hd
        have := (hr d (hsub.subset hmem)).2.2.2.1
        omega)
      rw [← hsplit]
      exact Nat.le_mul_of_pos_right _ hpos
    omega
  have hsum := filter_partition_length (freshFlag n tau) rows
  change (rows.filter (freshFlag n tau)).length + rejected.length = rows.length at hsum
  omega

private def rowRecip (d : Nat) : Rat := (1 : Rat) / (d : Rat)

private theorem rowRecip_nonneg (d : Nat) : 0 ≤ rowRecip d := by
  have he : rowRecip d = Rat.divInt 1 (Int.ofNat d) := by
    rw [Rat.divInt_eq_div]
    rfl
  rw [he]
  exact Rat.divInt_nonneg (by decide) (Int.natCast_nonneg _)

private theorem rowRecip_antitone {d U : Nat} (hd : 0 < d) (hdu : d ≤ U) :
    rowRecip U ≤ rowRecip d := by
  have hp : (0 : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr hd
  have hU_nat : 0 < U := Nat.lt_of_lt_of_le hd hdu
  have hU : (0 : Rat) < (U : Rat) := Rat.natCast_lt_natCast.mpr hU_nat
  have hle : (d : Rat) ≤ (U : Rat) := Rat.natCast_le_natCast.mpr hdu
  have hi : (0 : Rat) < (U : Rat)⁻¹ := Rat.inv_pos.mpr hU
  unfold rowRecip
  rw [Rat.div_def,Rat.div_def,Rat.one_mul,Rat.one_mul]
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)]
  have hh := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hi)
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hU)] at hh

private theorem harmonic_cons_eq (d : Nat) (xs : List Nat) :
    harmonic (d::xs) = rowRecip d + harmonic xs := rfl

private theorem harmonic_append_eq (xs ys : List Nat) :
    harmonic (xs++ys) = harmonic xs + harmonic ys := by
  induction xs with
  | nil => simp [harmonic,Rat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append,harmonic_cons_eq,harmonic_cons_eq,ih,Rat.add_assoc]

private theorem harmonic_erase_eq (d : Nat) (xs : List Nat) (hd : d ∈ xs) :
    harmonic xs = rowRecip d + harmonic (xs.erase d) := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    by_cases he : x = d
    · subst x
      rw [List.erase_cons_head,harmonic_cons_eq]
    · have hd' : d ∈ xs := by
        rcases List.mem_cons.mp hd with he' | hh
        · exact False.elim (he he'.symm)
        · exact hh
      rw [List.erase_cons_tail (by simpa using he),harmonic_cons_eq,ih hd',harmonic_cons_eq]
      rw [← Rat.add_assoc,Rat.add_comm (rowRecip x),Rat.add_assoc]

private theorem harmonic_subset_le (xs ys : List Nat) (hn : xs.Nodup)
    (hs : ∀ d ∈ xs, d ∈ ys) : harmonic xs ≤ harmonic ys := by
  induction xs generalizing ys with
  | nil =>
    change 0 ≤ harmonic ys
    induction ys with
    | nil => exact Rat.le_refl
    | cons y ys ih =>
      rw [harmonic_cons_eq]
      exact Rat.add_nonneg (rowRecip_nonneg y) (ih (by simp))
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hxys := hs x (by simp)
    have hsub : ∀ d ∈ xs, d ∈ ys.erase x := by
      intro d hd
      apply (List.mem_erase_of_ne (by intro he; subst d; exact hx hd)).mpr
      exact hs d (List.mem_cons_of_mem x hd)
    rw [harmonic_cons_eq,harmonic_erase_eq x ys hxys]
    exact Rat.add_le_add_left.mpr (ih _ hxs hsub)

private theorem harmonic_count_floor (xs : List Nat) (U : Nat)
    (h : ∀ d ∈ xs, 0 < d ∧ d ≤ U) :
    (xs.length : Rat) * rowRecip U ≤ harmonic xs := by
  induction xs with
  | nil => simp [harmonic,Rat.zero_mul]
  | cons d xs ih =>
    have hd := h d (by simp)
    have hrec := rowRecip_antitone hd.1 hd.2
    have ht := ih (fun e he => h e (List.mem_cons_of_mem d he))
    rw [harmonic_cons_eq,List.length_cons,Rat.natCast_add,Rat.add_mul]
    change (xs.length : Rat) * rowRecip U + (1 : Rat) * rowRecip U ≤ _
    rw [Rat.one_mul,Rat.add_comm ((xs.length : Rat) * rowRecip U)]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hrec) (Rat.add_le_add_left.mpr ht)

/-- A certificate for an arbitrary-anchor window. Its rows are sorted
by tariff, not necessarily by offset. Its owners may be an upper
relaxation of the real earlier owners, including anchor zero. -/
structure PricedWindow where
  L : Nat
  Y : Nat
  K : Nat
  rows : List Nat
  owners : List Nat
  price : Nat → Nat

def PricedWindow.Valid (n : Nat) (tau : Nat → Nat) (b : PricedWindow) : Prop :=
  0 < b.L ∧ b.rows.Pairwise (· ≠ ·) ∧
  b.rows.Pairwise (fun d e => b.price d ≤ b.price e) ∧
  (∀ d ∈ b.rows, PricedRow n b.Y b.L b.price d) ∧
  (∀ a ∈ b.owners, a < n) ∧
  (∀ q, Prime q → tau q < b.L → tau q ∈ b.owners) ∧
  (b.owners.map (windowOwnerGcd n b.rows)).prod <
      ((b.rows.take (b.K+1)).map b.price).prod

def PricedWindow.credit (b : PricedWindow) : Rat :=
  ((b.rows.length-b.K : Nat) : Rat) * rowRecip (b.L+b.Y)

noncomputable def PricedWindow.accepted (n : Nat) (tau : Nat → Nat)
    (b : PricedWindow) : List Nat := b.rows.filter (freshFlag n tau)

theorem priced_window_credit_le {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (b : PricedWindow) (hv : b.Valid n tau) :
    b.credit ≤ harmonic (b.accepted n tau) := by
  obtain ⟨hL,hs,hprice,hr,ha,hprefix,hcap⟩ := hv
  have hc := priced_selected_count_lower h b.rows b.owners hs hprice hr ha hprefix hcap
  have hc' : b.rows.length-b.K ≤ (b.accepted n tau).length := hc
  have hr' : ∀ d ∈ b.accepted n tau, 0 < d ∧ d ≤ b.L+b.Y := by
    intro d hd
    have hmem : d ∈ b.rows := (List.mem_filter.mp hd).1
    have hh := hr d hmem
    exact ⟨by have := hh.1; omega,hh.2.1⟩
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hc') (rowRecip_nonneg _))
    (harmonic_count_floor _ _ hr')

/-- Disjoint-window assembly. No owner or rejection budget is added
twice as selected mass: only distinct actual selected offsets are billed. -/
theorem priced_windows_credit_le {n : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (bs : List PricedWindow)
    (hv : ∀ b ∈ bs, b.Valid n tau)
    (hdisj : (bs.flatMap (·.rows)).Nodup) :
    (bs.map PricedWindow.credit).sum ≤ ledgerCost n tau := by
  classical
  have hsum : (bs.map PricedWindow.credit).sum ≤
      harmonic (bs.flatMap (PricedWindow.accepted n tau)) := by
    induction bs with
    | nil => exact Rat.le_refl
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons]
      rw [harmonic_append_eq]
      have hb := priced_window_credit_le h b (hv b (by simp))
      have htail : (bs.flatMap (·.rows)).Nodup := (List.nodup_append.mp hdisj).2.1
      have hi := ih (fun c hc => hv c (List.mem_cons_of_mem b hc)) htail
      exact Rat.le_trans (Rat.add_le_add_right.mpr hb) (Rat.add_le_add_left.mpr hi)
  have hfilter : bs.flatMap (PricedWindow.accepted n tau) =
      (bs.flatMap (·.rows)).filter (freshFlag n tau) := by
    clear hv hdisj hsum
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.filter_append,PricedWindow.accepted] at *
      rw [ih]
  have hnodup : (bs.flatMap (PricedWindow.accepted n tau)).Nodup := by
    rw [hfilter]
    exact hdisj.sublist List.filter_sublist
  have hmem : ∀ d ∈ bs.flatMap (PricedWindow.accepted n tau), d ∈ greedySupport n (Fresh n tau) := by
    intro d hd
    obtain ⟨b,hb,hacc⟩ := List.mem_flatMap.mp hd
    obtain ⟨hr,hf⟩ := List.mem_filter.mp hacc
    have hvalid := hv b hb
    have hrow := hvalid.2.2.2.1 d hr
    have hpos : 0 < d := by have := hvalid.1; have := hrow.1; omega
    have hdn := hrow.2.2.1
    have hf' : Fresh n tau d := by simpa [freshFlag] using hf
    unfold greedySupport
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hdn,decide_eq_true ⟨hpos,hf'⟩⟩
  rw [cost_eq h]
  exact Rat.le_trans hsum (harmonic_subset_le _ _ hnodup hmem)

/-- The uniform analytic gate has the exact all-input quantifiers.
No primorial transfer, density-one argument or extra mathematical
premise is hidden in the reduction. -/
def PricedWindowDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ tau, Ledger n tau →
    ∃ bs : List PricedWindow, (∀ b ∈ bs, b.Valid n tau) ∧
      (bs.flatMap (·.rows)).Nodup ∧
      Rat.ofInt (Int.ofNat C) ≤ (bs.map PricedWindow.credit).sum

theorem divergence_of_priced_windows (hw : PricedWindowDivergence) : TranslatedDivergence := by
  apply translated_divergence_iff.mpr
  intro C
  obtain ⟨N,hN⟩ := hw C
  refine ⟨N,?_⟩
  intro n hn tau h
  obtain ⟨bs,hv,hd,hc⟩ := hN n hn tau h
  exact Rat.le_trans hc (priced_windows_credit_le h bs hv hd)

/-- A genuinely restricted grid gate, excluding the tautological
singleton certificate that simply restates actual selection.
The width and horizon are chosen independently of the greedy ledger. -/
def FixedGridDivergence (width cutoff : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ tau, Ledger n tau →
    ∃ bs : List PricedWindow,
      (∀ b ∈ bs, b.Valid n tau ∧ b.Y = width n ∧
        0 < b.L ∧ (width n+1) ∣ b.L ∧ b.L+b.Y ≤ cutoff n) ∧
      (bs.flatMap (·.rows)).Nodup ∧
      Rat.ofInt (Int.ofNat C) ≤ (bs.map PricedWindow.credit).sum

theorem divergence_of_fixed_grid {width cutoff : Nat → Nat}
    (hw : FixedGridDivergence width cutoff) : TranslatedDivergence := by
  apply divergence_of_priced_windows
  intro C
  obtain ⟨N,hN⟩ := hw C
  refine ⟨N,?_⟩
  intro n hn tau h
  obtain ⟨bs,hv,hd,hc⟩ := hN n hn tau h
  exact ⟨bs,fun b hb => (hv b hb).1,hd,hc⟩

/-- One explicit all-input analytic target; other predetermined
scales may be more effective. This proposition is NOT established. -/
def LogGridDivergence : Prop :=
  FixedGridDivergence (fun n => max 2 n.log2) (fun n => Nat.sqrt (n-1))

theorem divergence_of_log_grid (h : LogGridDivergence) : TranslatedDivergence :=
  divergence_of_fixed_grid h

#print axioms divergence_of_fixed_grid
#print axioms divergence_of_log_grid

#print axioms priced_window_credit_le
#print axioms priced_windows_credit_le
#print axioms divergence_of_priced_windows

#print axioms priced_row_prefix_blocker
#print axioms priced_rejected_product_bound
#print axioms priced_selected_count_lower

#print axioms prefix_selected_count_lower

#print axioms short_window_fresh_iff_prefix
#print axioms short_window_rejected_blocker
#print axioms prefix_rejected_product_bound
#print axioms prefix_rejected_count_le

#print axioms prefix_capacity_forces_fresh
#print axioms window_global_gcd_capacity
#print axioms window_capacity_forces_timely

#print axioms window_blocker_exists
#print axioms window_distinct_prime_coprime
#print axioms window_blocker_map
#print axioms window_owner_gcd_capacity

end Erdos460.Acquisition
