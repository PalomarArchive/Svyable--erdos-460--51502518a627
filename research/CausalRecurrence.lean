import Init

namespace Erdos460Causal

/-- Strict anchored acceptance rule in offset coordinates. -/
def Greedy (n : Nat) (B : Nat → Prop) : Prop :=
  ∀ d, 0 < d → d < n →
    (B d ↔ Nat.Coprime (n-d) n ∧
      ∀ a, 0 < a → a < d → B a → Nat.Coprime (n-d) (n-a))

/-- A candidate interacts with an earlier mark only through the gap. -/
theorem gap_coprime {n a d : Nat} (had : a ≤ d) (hdn : d ≤ n) :
    Nat.Coprime (n-d) (n-a) ↔ Nat.Coprime (n-d) (d-a) := by
  unfold Nat.Coprime
  have h := Nat.gcd_sub_self_right (m := n-d) (n := n-a) (by omega)
  rw [show n-a-(n-d) = d-a by omega] at h
  rw [h]

/-- One arithmetic integer encodes all previous causal gaps, anchor included. -/
def gapProduct (d : Nat) (history : List Nat) : Nat :=
  d * (history.map (fun a => d-a)).prod

theorem coprime_prod (m : Nat) (l : List Nat) :
    Nat.Coprime m l.prod ↔ ∀ x ∈ l, Nat.Coprime m x := by
  induction l with
  | nil => simp [Nat.Coprime]
  | cons a l ih =>
    simp only [List.prod_cons, Nat.coprime_mul_iff_right, ih, List.mem_cons]
    constructor
    · intro ⟨ha, hl⟩ x hx
      cases hx with
      | inl h => exact h ▸ ha
      | inr h => exact hl x h
    · intro h
      exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem gap_product_iff {n d : Nat} {history : List Nat}
    (hdn : d ≤ n) (h : ∀ a ∈ history, a ≤ d) :
    Nat.Coprime (n-d) (gapProduct d history) ↔
      Nat.Coprime (n-d) n ∧
        ∀ a ∈ history, Nat.Coprime (n-d) (n-a) := by
  unfold gapProduct
  rw [Nat.coprime_mul_iff_right, coprime_prod]
  have hanchor := gap_coprime (a := 0) (by omega : 0 ≤ d) hdn
  simp only [Nat.sub_zero] at hanchor
  constructor
  · intro ⟨hc, hh⟩
    refine ⟨hanchor.mpr hc, ?_⟩
    intro a ha
    exact (gap_coprime (h a ha) hdn).mpr (hh (d-a) (List.mem_map.mpr ⟨a,ha,rfl⟩))
  · intro ⟨hc, hh⟩
    refine ⟨hanchor.mp hc, ?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (gap_coprime (h a ha) hdn).mp (hh a ha)

/-- No factorization, no oracle, and no free choice of a cover.
The state holds exactly the previously accepted offsets, newest first. -/
def scan (n : Nat) : Nat → List Nat
  | 0 => []
  | d+1 =>
    let history := scan n d
    if d+1 < n ∧ Nat.Coprime (n-(d+1)) (gapProduct (d+1) history)
    then (d+1) :: history
    else history

theorem scan_bounds (n D : Nat) : ∀ a ∈ scan n D, 0 < a ∧ a ≤ D ∧ a < n := by
  induction D with
  | zero => simp [scan]
  | succ D ih =>
    intro a ha
    simp only [scan] at ha
    split at ha
    · rename_i h
      rcases List.mem_cons.mp ha with he | hm
      · omega
      · have := ih a hm
        omega
    · have := ih a ha
      omega

theorem scan_old {n D a : Nat} (ha : a ≤ D) :
    a ∈ scan n (D+1) ↔ a ∈ scan n D := by
  simp only [scan]
  split
  · rw [List.mem_cons]
    constructor
    · intro h
      rcases h with h | h
      · omega
      · exact h
    · exact Or.inr
  · rfl

theorem scan_prefix {n D E a : Nat} (hDE : D ≤ E) (ha : a ≤ D) :
    a ∈ scan n E ↔ a ∈ scan n D := by
  induction E with
  | zero =>
    have : D = 0 := by omega
    subst D
    rfl
  | succ E ih =>
    by_cases he : D = E+1
    · subst D
      rfl
    · exact (scan_old (by omega : a ≤ E)).trans (ih (by omega))

theorem scan_new {n d : Nat} (hd : 0 < d) (hdn : d < n) :
    d ∈ scan n d ↔ Nat.Coprime (n-d) (gapProduct d (scan n (d-1))) := by
  cases d with
  | zero => omega
  | succ d =>
    simp only [scan, Nat.add_sub_cancel, hdn, true_and]
    split
    · rename_i h
      exact iff_of_true (by simp) h
    · rename_i h
      apply iff_of_false
      · intro hm
        have := scan_bounds n d (d+1) hm
        omega
      · exact h

/-- Kernel-checked refinement from the executable recurrence to the
exact full strict greedy specification. -/
theorem scan_greedy (n : Nat) : Greedy n (fun d => d ∈ scan n (n-1)) := by
  intro d hd hdn
  change d ∈ scan n (n-1) ↔ Nat.Coprime (n-d) n ∧
    ∀ a, 0 < a → a < d → a ∈ scan n (n-1) → Nat.Coprime (n-d) (n-a)
  rw [scan_prefix (by omega : d ≤ n-1) (by omega : d ≤ d),
    scan_new hd hdn, gap_product_iff (by omega : d ≤ n)
      (fun a ha => by have := scan_bounds n (d-1) a ha; omega)]
  constructor
  · intro ⟨hc, hh⟩
    refine ⟨hc, ?_⟩
    intro a ha had hm
    exact hh a ((scan_prefix (by omega : d-1 ≤ n-1) (by omega : a ≤ d-1)).mp hm)
  · intro ⟨hc, hh⟩
    refine ⟨hc, ?_⟩
    intro a ha
    obtain ⟨ha0, hal, _⟩ := scan_bounds n (d-1) a ha
    exact hh a ha0 (by omega)
      ((scan_prefix (by omega : d-1 ≤ n-1) hal).mpr ha)

/-- Any purported greedy trajectory agrees with the executable one at
every strict offset; a cheap but non-realizable cover cannot substitute. -/
theorem greedy_unique {n : Nat} {B C : Nat → Prop}
    (hB : Greedy n B) (hC : Greedy n C) :
    ∀ d, 0 < d → d < n → (B d ↔ C d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hdn
    rw [hB d hd hdn, hC d hd hdn]
    constructor
    · intro ⟨hc, hh⟩
      exact ⟨hc, fun a ha had hm => hh a ha had ((ih a had ha (by omega)).mpr hm)⟩
    · intro ⟨hc, hh⟩
      exact ⟨hc, fun a ha had hm => hh a ha had ((ih a had ha (by omega)).mp hm)⟩

/-- Exact canonical rational weight: no analytic surrogate. -/
def weight (n : Nat) : Rat :=
  ((scan n (n-1)).map (fun (a : Nat) => if h : a = 0 then 0 else Rat.normalize 1 a h)).sum

/-- The two winning shapes are definitions, never assumed as theorems. -/
def Diverges : Prop :=
  ∀ C : Rat, ∃ N : Nat, ∀ n : Nat, N ≤ n → C < weight n

def BoundedSubsequence : Prop :=
  ∃ C : Rat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ weight n ≤ C

/-- The scan never counts an offset twice. -/
theorem scan_nodup (n D : Nat) : (scan n D).Nodup := by
  induction D with
  | zero => simp [scan]
  | succ D ih =>
    simp only [scan]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hm
      have := scan_bounds n D (D+1) hm
      omega
    · exact ih

/-- A positive result and a bounded countersequence are exact negations,
not different asymptotic questions. Rational thresholds suffice for the
rational-valued executable weight. -/
theorem not_diverges_iff : ¬ Diverges ↔ BoundedSubsequence := by
  classical
  unfold Diverges BoundedSubsequence
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    apply h
    intro C
    apply Classical.byContradiction
    intro hC
    apply hno
    refine ⟨C, ?_⟩
    intro N
    apply Classical.byContradiction
    intro hn
    apply hC
    refine ⟨N, ?_⟩
    intro n hnN
    apply Classical.byContradiction
    intro hlt
    exact hn ⟨n,hnN,Rat.not_lt.mp hlt⟩
  · intro ⟨C,hC⟩ hd
    obtain ⟨N,hN⟩ := hd C
    obtain ⟨n,hn,hw⟩ := hC N
    exact (Rat.not_lt.mpr hw) (hN n hn)

/-- Shifting a mark by a multiple of a gap product preserves its
coprimality bit; unlike a global primorial condition, this is local. -/
theorem coprime_shift {m g M : Nat} (h : g ∣ M) :
    Nat.Coprime (m+M) g ↔ Nat.Coprime m g := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm (m+M) g, Nat.gcd_comm m g, Nat.gcd_rec g (m+M), Nat.gcd_rec g m]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]

/-- Only prime support matters: a multiple of every prime factor of
the gap product suffices, even if the gap product has high powers. -/
theorem coprime_shift_pow {m g M k : Nat} (h : g ∣ M^k) :
    Nat.Coprime (m+M) g ↔ Nat.Coprime m g := by
  constructor
  · intro hc
    apply Nat.gcd_eq_one_iff.mpr
    intro r hrm hrg
    have hrc : Nat.Coprime r (m+M) := (hc.symm).coprime_dvd_left hrg
    have hrM : Nat.Coprime r M := by
      apply Nat.gcd_eq_one_iff.mpr
      intro t htr htM
      exact Nat.gcd_eq_one_iff.mp hrc t htr (Nat.dvd_add (Nat.dvd_trans htr hrm) htM)
    exact (hrM.pow_right k).eq_one_of_dvd (Nat.dvd_trans hrg h)
  · intro hc
    apply Nat.gcd_eq_one_iff.mpr
    intro r hrm hrg
    have hrc : Nat.Coprime r m := (hc.symm).coprime_dvd_left hrg
    have hrM : Nat.Coprime r M := by
      apply Nat.gcd_eq_one_iff.mpr
      intro t htr htM
      have ht := Nat.dvd_sub (Nat.dvd_trans htr hrm) htM
      rw [Nat.add_sub_cancel] at ht
      exact Nat.gcd_eq_one_iff.mp hrc t htr ht
    exact (hrM.pow_right k).eq_one_of_dvd (Nat.dvd_trans hrg h)

/-- Exact asymmetric replay certificate. At accepted offsets preserve
all prime support by a power-divisibility constraint. At rejected offsets it is
enough to preserve a single actual common divisor. No fake selection,
arbitrary assignment of owners, or assumption about later offsets.
A modulus satisfying these constraints repeats the actual prefix. -/
theorem scan_replay {n D M : Nat} (hD : D < n)
    (hcert : ∀ d, 0 < d → d ≤ D →
      let g := gapProduct d (scan n (d-1))
      if Nat.Coprime (n-d) g then ∃ k, g ∣ M^k
      else ∃ r, 1 < r ∧ r ∣ (n-d) ∧ r ∣ g ∧ r ∣ M) :
    scan (n+M) D = scan n D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have hprev : scan (n+M) D = scan n D :=
      ih (by omega) (fun d hd hle => hcert d hd (by omega))
    have hc := hcert (D+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    simp only [scan, hprev, show D+1 < n+M by omega, hD, true_and]
    rw [show n+M-(D+1) = (n-(D+1))+M by omega]
    by_cases h : Nat.Coprime (n-(D+1)) (gapProduct (D+1) (scan n D))
    · simp only [ite_eq_left h] at hc
      obtain ⟨k,hk⟩ := hc
      rw [ite_eq_left h, ite_eq_left ((coprime_shift_pow hk).mpr h)]
    · simp only [ite_eq_right h] at hc
      obtain ⟨r,hr,hrm,hrg,hrM⟩ := hc
      have hneg : ¬ Nat.Coprime (n-(D+1)+M) (gapProduct (D+1) (scan n D)) := by
        intro hh
        have hg := Nat.dvd_gcd (Nat.dvd_add hrm hrM) hrg
        rw [hh.gcd_eq_one] at hg
        have := Nat.le_of_dvd (by decide : 0 < 1) hg
        omega
      rw [ite_eq_right h, ite_eq_right hneg]

/-- The hypotheses of scan_replay, named for the inverse problem. -/
def ReplayCertificate (n D M : Nat) : Prop :=
  ∀ d, 0 < d → d ≤ D →
    let g := gapProduct d (scan n (d-1))
    if Nat.Coprime (n-d) g then ∃ k, g ∣ M^k
    else ∃ r, 1 < r ∧ r ∣ (n-d) ∧ r ∣ g ∧ r ∣ M

theorem accepted_gap_support {n D M d : Nat} (_hD : D < n)
    (hc : ReplayCertificate n D M) (hd : d ∈ scan n D) :
    ∃ k, gapProduct d (scan n (d-1)) ∣ M^k := by
  obtain ⟨hd0,hdD,hdn⟩ := scan_bounds n D d hd
  have hyes := (scan_new hd0 hdn).mp ((scan_prefix hdD (Nat.le_refl d)).mp hd)
  have h := hc d hd0 hdD
  simp only [ite_eq_left hyes] at h; exact h

/-- Every mark coprime to the replay modulus must be selected. -/
theorem coprime_modulus_forces {n D M d : Nat} (hD : D < n)
    (hc : ReplayCertificate n D M) (hd : 0 < d) (hle : d ≤ D)
    (hm : Nat.Coprime (n-d) M) : d ∈ scan n D := by
  have hdn : d < n := by omega
  apply (scan_prefix hle (Nat.le_refl d)).mpr
  apply (scan_new hd hdn).mpr
  apply Classical.byContradiction
  intro hno
  have h := hc d hd hle
  simp only [ite_eq_right hno] at h
  obtain ⟨r,hr,hrm,_,hrM⟩ := h
  have hg := Nat.dvd_gcd hrm hrM
  rw [hm.gcd_eq_one] at hg
  have := Nat.le_of_dvd (by decide : 0 < 1) hg
  omega

theorem gap_factor_dvd {d a : Nat} {l : List Nat} (ha : a ∈ l) :
    d-a ∣ gapProduct d l := by
  have hprod : ∀ x ∈ l.map (fun a => d-a), x ∣ (l.map (fun a => d-a)).prod := by
    generalize l.map (fun a => d-a) = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro y hy
      rcases List.mem_cons.mp hy with he | hm
      · subst y
        exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_trans (ih y hm) (Nat.dvd_mul_left _ _)
  exact Nat.dvd_trans (hprod _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) (Nat.dvd_mul_left _ _)

theorem mod_eq_implies_dvd_gap {a d q : Nat} (had : a ≤ d)
    (h : a % q = d % q) : q ∣ d-a := by
  have hh := Nat.mod_eq_sub_mod (a := d) (b := a) had
  -- subtract the smaller multiple, rather than use a ring tactic
  have ha := Nat.mod_add_div a q
  have hd := Nat.mod_add_div d q
  have hdiv : a / q ≤ d / q := Nat.div_le_div_right had
  have he := Nat.mul_sub_left_distrib q (d/q) (a/q)
  refine ⟨d/q-a/q, ?_⟩
  omega

/-- Missing modulus factors force distinct residues among accepted
offsets and the anchor. This is the finite compression obstruction. -/
theorem accepted_residue_distinct {n D M q a d : Nat} (hD : D < n)
    (hc : ReplayCertificate n D M) (hq : 1 < q)
    (hqm : Nat.Coprime q M) (hd : d ∈ scan n D)
    (ha : a = 0 ∨ a ∈ scan n D) (had : a < d) :
    a % q ≠ d % q := by
  intro he
  obtain ⟨k,hk⟩ := accepted_gap_support hD hc hd
  have hgap : q ∣ d-a := mod_eq_implies_dvd_gap (by omega) he
  have hgd : q ∣ gapProduct d (scan n (d-1)) := by
    rcases ha with hz | ha
    · subst a
      simp only [Nat.sub_zero] at hgap
      exact Nat.dvd_trans hgap (Nat.dvd_mul_right _ _)
    · have hdd := (scan_bounds n D d hd).2.1
      have hmem := (scan_prefix (by omega : d-1 ≤ D) (by omega : a ≤ d-1)).mp ha
      exact Nat.dvd_trans hgap (gap_factor_dvd hmem)
  have hone := (hqm.pow_right k).eq_one_of_dvd (Nat.dvd_trans hgd hk)
  omega

theorem nodup_map_injective {l : List Nat} {f : Nat → Nat}
    (hn : l.Nodup)
    (hi : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      have hab := hi a (by simp) b (by simp [hb]) he.symm
      exact hn.1 (hab ▸ hb)
    · exact ih hn.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))

theorem certificate_count_le {n D M q : Nat} (hD : D < n)
    (hc : ReplayCertificate n D M) (hq : 1 < q)
    (hqm : Nat.Coprime q M) :
    (scan n D).length + 1 ≤ q := by
  let l := 0 :: scan n D
  have hn : l.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,scan_nodup n D⟩
    intro h
    have := scan_bounds n D 0 h
    omega
  have hi : ∀ a ∈ l, ∀ b ∈ l, a%q = b%q → a=b := by
    intro a ha b hb he
    have ha' := List.mem_cons.mp ha
    have hb' := List.mem_cons.mp hb
    rcases Nat.lt_trichotomy a b with hab | hab | hab
    · have hbm : b ∈ scan n D := hb'.resolve_left (by omega)
      exact False.elim (accepted_residue_distinct hD hc hq hqm hbm ha' hab he)
    · exact hab
    · have ham : a ∈ scan n D := ha'.resolve_left (by omega)
      exact False.elim (accepted_residue_distinct hD hc hq hqm ham hb' hab he.symm)
  have hm := nodup_map_injective hn hi
  have hs : l.map (fun a => a%q) ⊆ List.range q := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hlen := hm.length_le_of_subset hs
  simpa [l] using hlen

/-- Exact finite sandwich: any distinct list of modulus-coprime marks
has at most q-1 elements for any nontrivial q coprime to the modulus. -/
theorem certificate_survivor_count {n D M q : Nat} {L : List Nat}
    (hD : D < n) (hc : ReplayCertificate n D M)
    (hq : 1 < q) (hqm : Nat.Coprime q M) (hn : L.Nodup)
    (hL : ∀ d ∈ L, 0 < d ∧ d ≤ D ∧ Nat.Coprime (n-d) M) :
    L.length + 1 ≤ q := by
  have hs : L ⊆ scan n D := by
    intro d hd
    obtain ⟨h0,hle,hm⟩ := hL d hd
    exact coprime_modulus_forces hD hc h0 hle hm
  have hlen := hn.length_le_of_subset hs
  have hbound := certificate_count_le hD hc hq hqm
  omega

/-- Numerical assembly of the elementary counting obstruction.
The two arithmetic inputs (coprime interval count and small omitted
factor) are kept explicit, rather than asserted as Lean theorems. -/
theorem certificate_length_bound {n D M q k : Nat} {L : List Nat}
    (hD : D < n) (hc : ReplayCertificate n D M)
    (hq : 1 < q) (hqm : Nat.Coprime q M) (hn : L.Nodup)
    (hL : ∀ d ∈ L, 0 < d ∧ d ≤ D ∧ Nat.Coprime (n-d) M)
    (hsieve : D ≤ (k+1)*(L.length+2^k))
    (hsmall : q ≤ (k+1)*(2^k+1)+1) :
    D ≤ (k+1)*((k+1)*(2^k+1)+2^k) := by
  have hcount := certificate_survivor_count hD hc hq hqm hn hL
  have hlen : L.length+2^k ≤ (k+1)*(2^k+1)+2^k := by omega
  exact Nat.le_trans hsieve (Nat.mul_le_mul_left _ hlen)

/-- Planned prefix with no arithmetic assumptions. This is the single
endpoint inverse problem, rather than replaying an entire progression. -/
def planned (bits : Nat → Bool) : Nat → List Nat
  | 0 => []
  | d+1 => if bits (d+1) then (d+1) :: planned bits d else planned bits d

theorem planned_bounds (bits : Nat → Bool) (D : Nat) :
    ∀ a ∈ planned bits D, a ≤ D := by
  induction D with
  | zero => simp [planned]
  | succ D ih =>
    intro a ha
    simp only [planned] at ha
    split at ha
    · rcases List.mem_cons.mp ha with h | h
      · omega
      · have := ih a h
        omega
    · have := ih a ha
      omega

/-- Realization at one endpoint: every chosen bit must match exactly
one local coprimality test. No all-shift period constraint is imposed. -/
theorem realize_plan {n D : Nat} {bits : Nat → Bool} (hD : D < n)
    (h : ∀ d, 0 < d → d ≤ D →
       (bits d = true ↔ Nat.Coprime (n-d) (gapProduct d (planned bits (d-1))))) :
    scan n D = planned bits D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have hp := ih (by omega) (fun d hd hle => h d hd (by omega))
    have hd := h (D+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hd
    simp only [scan,planned,hp,hD,true_and]
    cases hb : bits (D+1)
    · have hno : ¬ Nat.Coprime (n-(D+1)) (gapProduct (D+1) (planned bits D)) := by
        intro hh
        have he := hd.mpr hh
        simp [hb] at he
      simp [hno]
    · have hy := hd.mp hb
      simp [hy]

/-- Core-only primality definition, sufficient for the residue theorem. -/
def Atom (p : Nat) : Prop :=
  1 < p ∧ ∀ q : Nat, q ∣ p → q = 1 ∨ q = p

theorem atom_factor {m : Nat} (hm : 1 < m) : ∃ p, Atom p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : Atom m
    · exact ⟨m,hp,Nat.dvd_refl m⟩
    · have he : ∃ q : Nat, q ∣ m ∧ q ≠ 1 ∧ q ≠ m := by
        classical
        apply Classical.byContradiction
        intro hn
        apply hp
        refine ⟨hm,?_⟩
        intro q hq
        by_cases h1 : q = 1
        · exact Or.inl h1
        · apply Or.inr
          apply Classical.byContradiction
          intro hne
          exact hn ⟨q,hq,h1,hne⟩
      obtain ⟨q,hq,h1,hne⟩ := he
      have hle := Nat.le_of_dvd (by omega : 0 < m) hq
      have hqpos : q ≠ 0 := by
        intro hz
        subst q
        simp at hq
        omega
      obtain ⟨p,hp,hpq⟩ := ih q (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpq hq⟩

theorem dvd_gap_mod_eq {a d p : Nat} (had : a ≤ d) (h : p ∣ d-a) :
    a % p = d % p := by
  have hsum : d = a+(d-a) := by omega
  calc
    a % p = (a % p + 0) % p := by simp
    _ = (a % p + (d-a) % p) % p := by rw [Nat.mod_eq_zero_of_dvd h]
    _ = (a+(d-a)) % p := (Nat.add_mod _ _ _).symm
    _ = d % p := by rw [← hsum]

/-- A rejection has a prime witness whose unique selected owner is in
the earlier history (including the anchor). Conversely such a
coincidence of residues forces rejection. -/
theorem reject_iff_residue {n d : Nat} {history : List Nat}
    (hdn : d < n) (hh : ∀ a ∈ history, a < d) (hd : 0 < d) :
    ¬ Nat.Coprime (n-d) (gapProduct d history) ↔
    ∃ p a, Atom p ∧ p ≤ d ∧ a ∈ (0::history) ∧
      n % p = d % p ∧ a % p = d % p := by
  rw [gap_product_iff (by omega : d ≤ n) (fun a ha => by have := hh a ha; omega)]
  constructor
  · intro hno
    classical
    have he : ∃ a ∈ (0::history), ¬ Nat.Coprime (n-d) (n-a) := by
      apply Classical.byContradiction
      intro hn
      apply hno
      constructor
      · apply Classical.byContradiction
        intro h
        exact hn ⟨0,by simp,by simpa using h⟩
      · intro a ha
        apply Classical.byContradiction
        intro h
        exact hn ⟨a,by simp [ha],h⟩
    obtain ⟨a,ha,hno⟩ := he
    have had : a < d := by
      rcases List.mem_cons.mp ha with he | he
      · omega
      · exact hh a he
    let g := (n-d).gcd (n-a)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg1 : 1 < g := by
      change g ≠ 1 at hno
      omega
    obtain ⟨p,hp,hpg⟩ := atom_factor hg1
    have hpd : p ∣ n-d := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpa : p ∣ n-a := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hgap : p ∣ d-a := by
      have h := Nat.dvd_sub hpa hpd
      rwa [show n-a-(n-d) = d-a by omega] at h
    exact ⟨p,a,hp,by have := Nat.le_of_dvd (by omega : 0 < d-a) hgap; omega,
      ha,(dvd_gap_mod_eq (by omega : d ≤ n) hpd).symm,
      dvd_gap_mod_eq (by omega : a ≤ d) hgap⟩
  · intro ⟨p,a,hp,_,ha,hnd,had⟩ hc
    have hap : a ≤ n := by
      rcases List.mem_cons.mp ha with he | he
      · omega
      · have := hh a he; omega
    have hpd := mod_eq_implies_dvd_gap (by omega : d ≤ n) hnd.symm
    have hpa := mod_eq_implies_dvd_gap hap (had.trans hnd.symm)
    have hca : Nat.Coprime (n-d) (n-a) := by
      rcases List.mem_cons.mp ha with he | he
      · simpa [he] using hc.1
      · exact hc.2 a he
    have hpg := Nat.dvd_gcd hpd hpa
    rw [hca.gcd_eq_one] at hpg
    have := Nat.eq_one_of_dvd_one hpg
    have := hp.1
    omega

/-- Extract the exact local conditions from an already realized plan.
Together with realize_plan, this gives both directions in Lean. -/
theorem realized_plan_constraints {n D : Nat} {bits : Nat → Bool}
    (hD : D < n) (h : scan n D = planned bits D) :
    ∀ d, 0 < d → d ≤ D →
      (bits d = true ↔ Nat.Coprime (n-d) (gapProduct d (planned bits (d-1)))) := by
  induction D with
  | zero => intro d hd hle; omega
  | succ D ih =>
    have he : scan n D = planned bits D := by
      have hscan : ∀ a ∈ scan n D, a ≤ D := by
        intro a ha; exact (scan_bounds n D a ha).2.1
      have hplan := planned_bounds bits D
      simp only [scan,planned,hD,true_and] at h
      split at h <;> split at h
      · exact (List.cons.inj h).2
      · have hm : D+1 ∈ planned bits D := by rw [← h]; simp
        have := hplan _ hm
        omega
      · have hm : D+1 ∈ scan n D := by rw [h]; simp
        have := hscan _ hm
        omega
      · exact h
    intro d hd hle
    by_cases hdD : d ≤ D
    · exact ih (by omega) he d hd hdD
    · have hlast : d = D+1 := by omega
      subst d
      simp only [scan,planned,hD,true_and,he] at h
      simp only [Nat.add_sub_cancel]
      split at h <;> split at h
      · rename_i hyes hb
        exact iff_of_true hb hyes
      · rename_i hyes hb
        have hm : D+1 ∈ planned bits D := by rw [← h]; simp
        have := planned_bounds bits D _ hm
        omega
      · rename_i hno hb
        have hm : D+1 ∈ planned bits D := by rw [h]; simp
        have := planned_bounds bits D _ hm
        omega
      · rename_i hno hb
        exact iff_of_false hb hno

theorem atom_two : Atom 2 := by
  refine ⟨by decide,?_⟩
  intro q hq
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hq
  have hpos : q ≠ 0 := by intro h; subst q; simp at hq
  omega

theorem atom_three : Atom 3 := by
  refine ⟨by decide,?_⟩
  intro q hq
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hq
  have hpos : q ≠ 0 := by intro h; subst q; simp at hq
  have hne : q ≠ 2 := by intro h; subst q; exact (by decide : ¬ 2 ∣ 3) hq
  omega

theorem atom_five : Atom 5 := by
  refine ⟨by decide,?_⟩
  intro q hq
  have hle := Nat.le_of_dvd (by decide : 0 < 5) hq
  have hpos : q ≠ 0 := by intro h; subst q; simp at hq
  have h2 : q ≠ 2 := by intro h; subst q; exact (by decide : ¬ 2 ∣ 5) hq
  have h3 : q ≠ 3 := by intro h; subst q; exact (by decide : ¬ 3 ∣ 5) hq
  have h4 : q ≠ 4 := by intro h; subst q; exact (by decide : ¬ 4 ∣ 5) hq
  omega

theorem coprime_atom_of_not_dvd {m p : Nat} (hp : Atom p) (h : ¬ p ∣ m) :
    Nat.Coprime m p := by
  apply Nat.gcd_eq_one_iff.mpr
  intro r hrm hrp
  rcases hp.2 r hrp with he | he
  · exact he
  · exact False.elim (h (he ▸ hrm))

/-- Explicit locally plausible but globally impossible prefix. -/
def conflictBits (d : Nat) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 12

theorem conflict_plan_impossible {n : Nat} (hn : 12 < n) :
    scan n 12 ≠ planned conflictBits 12 := by
  intro he
  have hc := realized_plan_constraints hn he
  have h2 := (hc 2 (by decide) (by decide)).mp (by decide)
  have h4 := (hc 4 (by decide) (by decide)).mp (by decide)
  have h12 := (hc 12 (by decide) (by decide)).mp (by decide)
  have h6 : ¬ Nat.Coprime (n-6) 240 := by
    intro h
    have hb := (hc 6 (by decide) (by decide)).mpr h
    exact (by decide : conflictBits 6 ≠ true) hb
  have h10 : ¬ Nat.Coprime (n-10) 4320 := by
    intro h
    have hb := (hc 10 (by decide) (by decide)).mpr h
    exact (by decide : conflictBits 10 ≠ true) hb
  change Nat.Coprime (n-2) 2 at h2
  change Nat.Coprime (n-4) 24 at h4
  change Nat.Coprime (n-12) 10560 at h12
  have hn2 : n % 2 = 1 := by
    by_cases hh : n%2=0
    · have hd : 2 ∣ n-2 := mod_eq_implies_dvd_gap (by omega) (by omega)
      have := h2.symm.eq_one_of_dvd hd
      omega
    · omega
  have hn3 : n%3=2 := by
    have hc4 : Nat.Coprime (n-4) 3 :=
      h4.coprime_dvd_right (by decide : 3 ∣ 24)
    have hc12 : Nat.Coprime (n-12) 3 :=
      h12.coprime_dvd_right (by decide : 3 ∣ 10560)
    have hne1 : n%3 ≠ 1 := by
      intro hh
      have hd : 3 ∣ n-4 := mod_eq_implies_dvd_gap (by omega) (by omega)
      have := hc4.symm.eq_one_of_dvd hd
      omega
    have hne0 : n%3 ≠ 0 := by
      intro hh
      have hd : 3 ∣ n-12 := mod_eq_implies_dvd_gap (by omega) (by omega)
      have := hc12.symm.eq_one_of_dvd hd
      omega
    omega
  have h62 : Nat.Coprime (n-6) 2 := coprime_atom_of_not_dvd atom_two (by
    intro h; have := dvd_gap_mod_eq (by omega : 6 ≤ n) h; omega)
  have h63 : Nat.Coprime (n-6) 3 := coprime_atom_of_not_dvd atom_three (by
    intro h; have := dvd_gap_mod_eq (by omega : 6 ≤ n) h; omega)
  have h102 : Nat.Coprime (n-10) 2 := coprime_atom_of_not_dvd atom_two (by
    intro h; have := dvd_gap_mod_eq (by omega : 10 ≤ n) h; omega)
  have h103 : Nat.Coprime (n-10) 3 := coprime_atom_of_not_dvd atom_three (by
    intro h; have := dvd_gap_mod_eq (by omega : 10 ≤ n) h; omega)
  have hn51 : n%5=1 := by
    apply Classical.byContradiction
    intro hh
    have hc5 : Nat.Coprime (n-6) 5 := coprime_atom_of_not_dvd atom_five (by
      intro h; have := dvd_gap_mod_eq (by omega : 6 ≤ n) h; omega)
    apply h6
    rw [show (240:Nat)=2^4*3*5 by decide]
    exact ((h62.pow_right 4).mul_right h63).mul_right hc5
  have hn50 : n%5=0 := by
    apply Classical.byContradiction
    intro hh
    have hc5 : Nat.Coprime (n-10) 5 := coprime_atom_of_not_dvd atom_five (by
      intro h; have := dvd_gap_mod_eq (by omega : 10 ≤ n) h; omega)
    apply h10
    rw [show (4320:Nat)=2^5*3^3*5 by decide]
    exact ((h102.pow_right 5).mul_right (h103.pow_right 3)).mul_right hc5
  omega

/-- An assignment of one residue per prime is a globally coupled plan,
not independent choices of blockers for individual rejected offsets. -/
def ResiduePlan (bits : Nat → Bool) (D : Nat) (r : Nat → Nat) : Prop :=
  ∀ d, 0 < d → d ≤ D →
    (bits d = true ↔ ¬ ∃ p a, Atom p ∧ p ≤ d ∧
      a ∈ (0 :: planned bits (d-1)) ∧
      r p = d % p ∧ a % p = d % p)

theorem plan_residue_iff {n D : Nat} {bits : Nat → Bool} {r : Nat → Nat}
    (hD : D < n)
    (hr : ∀ p, Atom p → p ≤ D → n % p = r p) :
    scan n D = planned bits D ↔ ResiduePlan bits D r := by
  have hlocal : ∀ d, 0 < d → d ≤ D →
    (Nat.Coprime (n-d) (gapProduct d (planned bits (d-1))) ↔
      ¬ ∃ p a, Atom p ∧ p ≤ d ∧ a ∈ (0::planned bits (d-1)) ∧
        r p = d % p ∧ a % p = d % p) := by
    intro d hd hle
    have hhist : ∀ a ∈ planned bits (d-1), a < d := by
      intro a ha
      have := planned_bounds bits (d-1) a ha
      omega
    have he := reject_iff_residue (by omega : d < n) hhist hd
    constructor
    · intro hc ⟨p,a,hp,hpd,ha,hres,hgap⟩
      exact (he.mpr ⟨p,a,hp,hpd,ha,(hr p hp (by omega)).trans hres,hgap⟩) hc
    · intro hc
      apply Classical.byContradiction
      intro hno
      obtain ⟨p,a,hp,hpd,ha,hres,hgap⟩ := he.mp hno
      exact hc ⟨p,a,hp,hpd,ha,(hr p hp (by omega)).symm.trans hres,hgap⟩
  constructor
  · intro he d hd hle
    exact (realized_plan_constraints hD he d hd hle).trans (hlocal d hd hle)
  · intro he
    apply realize_plan hD
    intro d hd hle
    exact (he d hd hle).trans (hlocal d hd hle).symm

/-- All primes smaller than q are already owned by the anchor. -/
def SmallPrimeAnchor (n q : Nat) : Prop :=
  ∀ p, Atom p → p < q → p ∣ n

theorem odd_mark {m n : Nat} (hn : n % 2 = 0)
    (hc : Nat.Coprime m n) : m % 2 = 1 := by
  have hn2 : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hn
  by_cases hm : m % 2 = 0
  · have hm2 : 2 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr hm
    have h := Nat.dvd_gcd hm2 hn2
    rw [hc.gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  · omega

theorem odd_offset_of_eligible {n d : Nat} (hd : d ≤ n)
    (hn : n % 2 = 0) (hc : Nat.Coprime (n-d) n) : d % 2 = 1 := by
  have hm := odd_mark hn hc
  omega

/-- An odd divisor of a positive even gap must fit twice. -/
theorem twice_dvd_gap {p a d : Nat} (hp : p % 2 = 1) (had : a < d)
    (ha : a % 2 = d % 2) (hdiv : p ∣ d-a) : 2*p ≤ d-a := by
  obtain ⟨k,hk⟩ := hdiv
  have hmod : (d-a)%2 = k%2 := by
    rw [hk,Nat.mul_mod,hp]
    simp
  have hkEven : k%2=0 := by omega
  have hkpos : 0 < k := by
    by_cases h : k=0
    · simp [h] at hk
      omega
    · omega
  have hle := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
  omega

/-- A non-anchor conflict is delayed by twice the least unreserved
prime. Unlike a fixed-window estimate this is uniform in the depth. -/
theorem collision_lag {n q a d : Nat} (hn : n % 2 = 0)
    (hs : SmallPrimeAnchor n q) (_ha : 0 < a) (had : a < d) (hdn : d < n)
    (hca : Nat.Coprime (n-a) n) (hcd : Nat.Coprime (n-d) n)
    (hno : ¬ Nat.Coprime (n-d) (n-a)) : a+2*q ≤ d := by
  let g := Nat.gcd (n-d) (n-a)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg1 : 1 < g := by
    change g ≠ 1 at hno
    omega
  obtain ⟨p,hp,hpg⟩ := atom_factor hg1
  have hpd : p ∣ n-d := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpa : p ∣ n-a := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpn : Nat.Coprime p n := hcd.coprime_dvd_left hpd
  have hpq : q ≤ p := by
    apply Classical.byContradiction
    intro hh
    have he := hpn.eq_one_of_dvd (hs p hp (by omega))
    have := hp.1
    omega
  have hpo := odd_mark hn hpn
  have hao := odd_offset_of_eligible (by omega : a ≤ n) hn hca
  have hdo := odd_offset_of_eligible (by omega : d ≤ n) hn hcd
  have hgap : p ∣ d-a := by
    have h := Nat.dvd_sub hpa hpd
    rwa [show n-a-(n-d)=d-a by omega] at h
  have hbound := twice_dvd_gap hpo had (hao.trans hdo.symm) hgap
  omega

/-- Exact lagged acceptance for the strict anchored rule. All
positive owners within the most recent 2q-1 offsets are irrelevant. -/
theorem lag_accept_iff {n q d : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hn : n%2=0) (hs : SmallPrimeAnchor n q)
    (hd : 0 < d) (hdn : d < n) :
    B d ↔ Nat.Coprime (n-d) n ∧
      ∀ a, 0 < a → a < d → a+2*q ≤ d → B a →
        Nat.Coprime (n-d) (n-a) := by
  constructor
  · intro hb
    obtain ⟨hc,hh⟩ := (hB d hd hdn).mp hb
    exact ⟨hc,fun a ha had _ hba => hh a ha had hba⟩
  · intro ⟨hc,hh⟩
    apply (hB d hd hdn).mpr
    refine ⟨hc,?_⟩
    intro a ha had hba
    by_cases hgap : a+2*q ≤ d
    · exact hh a ha had hgap hba
    · apply Classical.byContradiction
      intro hno
      have hca := ((hB a ha (by omega)).mp hba).1
      exact hgap (collision_lag hn hs ha had hdn hca hc hno)

/-- Coprimality with a gap depends only on the endpoint residues at
prime factors of the gap. -/
theorem transfer_gap {n m d g : Nat} (hdn : d ≤ n) (hdm : d ≤ m)
    (hnp : d < m)
    (hres : ∀ r, Atom r → r ∣ g → n%r=m%r)
    (hc : Nat.Coprime (n-d) g) : Nat.Coprime (m-d) g := by
  apply Classical.byContradiction
  intro hno
  let h := Nat.gcd (m-d) g
  have hh0 : 0 < h := Nat.gcd_pos_of_pos_left _ (by omega)
  have hh1 : 1 < h := by
    change h ≠ 1 at hno
    omega
  obtain ⟨r,hr,hrh⟩ := atom_factor hh1
  have hrg := Nat.dvd_trans hrh (Nat.gcd_dvd_right (m-d) g)
  have hrm := Nat.dvd_trans hrh (Nat.gcd_dvd_left (m-d) g)
  have hdres := dvd_gap_mod_eq hdm hrm
  have hrn := mod_eq_implies_dvd_gap hdn (hdres.trans (hres r hr hrg).symm)
  have hh := Nat.dvd_gcd hrn hrg
  rw [hc.gcd_eq_one] at hh
  have := Nat.eq_one_of_dvd_one hh
  have := hr.1
  omega

/-- A prime > D/2 can divide no positive even gap through D.
If its own offset is outside the causal past of every step, changing
only this prime coordinate can affect no other acceptance bit. -/
theorem terminal_prime_transfer {n m q D p d : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0) (hs : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hp : p%2=1) (hp2 : 2*p>D) (hplag : D<p+2*q)
    (hres : ∀ r, Atom r → r≤D → r≠p → n%r=m%r)
    (hd : 0<d) (hdD : d≤D) (hdp : d≠p)
    (hprev : ∀ a, 0<a → a<d → a≠p → (B a ↔ C a))
    (hb : B d) : C d := by
  obtain ⟨hca, hhist⟩ := (hB d hd (by omega)).mp hb
  have hcm : Nat.Coprime (m-d) m := by
    have hgap := (gap_coprime (a:=0) (by omega : 0≤d) (by omega : d≤n)).mp hca
    simp only [Nat.sub_zero] at hgap
    have hgapm : Nat.Coprime (m-d) d := by
      apply transfer_gap (by omega : d≤n) (by omega : d≤m) (by omega) _ hgap
      intro r hr hrd
      have hle := Nat.le_of_dvd hd hrd
      have hne : r≠p := by
        intro h
        subst r
        obtain ⟨k,hk⟩ := hrd
        have hk1 : 0<k := by
          by_cases h0 : k=0
          · simp [h0] at hk; omega
          · omega
        by_cases he : k=1
        · simp [he] at hk; omega
        · have := Nat.mul_le_mul_left p (show 2≤k by omega)
          omega
      exact hres r hr (by omega) hne
    exact (gap_coprime (a:=0) (by omega : 0≤d) (by omega : d≤m)).mpr hgapm
  apply (lag_accept_iff hC hm hs hd (by omega)).mpr
  refine ⟨hcm,?_⟩
  intro a ha had hlag hac
  have han : a≠p := by omega
  have hab := (hprev a ha had han).mpr hac
  have hcop := hhist a ha had hab
  have hgap := (gap_coprime (by omega : a≤d) (by omega : d≤n)).mp hcop
  have hao := odd_offset_of_eligible (by omega : a≤n) hn ((hB a ha (by omega)).mp hab).1
  have hdo := odd_offset_of_eligible (by omega : d≤n) hn hca
  apply (gap_coprime (by omega : a≤d) (by omega : d≤m)).mpr
  apply transfer_gap (by omega : d≤n) (by omega : d≤m) (by omega) _ hgap
  intro r hr hrd
  have hle := Nat.le_of_dvd (by omega : 0<d-a) hrd
  have hne : r≠p := by
    intro he
    subst r
    have := twice_dvd_gap hp had (hao.trans hdo.symm) hrd
    omega
  exact hres r hr (by omega) hne

/-- The terminal-prime perturbation theorem: two even endpoints
agreeing at all primes through D except one large terminal prime
have identical greedy bits at every other offset. -/
theorem terminal_prime_independent {n m q D p : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0)
    (hsn : SmallPrimeAnchor n q) (hsm : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hp : p%2=1) (hp2 : 2*p>D) (hplag : D<p+2*q)
    (hres : ∀ r, Atom r → r≤D → r≠p → n%r=m%r) :
    ∀ d, 0<d → d≤D → d≠p → (B d ↔ C d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hdD hdp
    have hprev : ∀ a, 0<a → a<d → a≠p → (B a ↔ C a) := by
      intro a ha had hap
      exact ih a had ha (by omega) hap
    constructor
    · exact terminal_prime_transfer hn hm hsm hB hC hDn hDm hp hp2 hplag hres hd hdD hdp hprev
    · exact terminal_prime_transfer hm hn hsn hC hB hDm hDn hp hp2 hplag
        (fun r hr hle hne => (hres r hr hle hne).symm) hd hdD hdp
        (fun a ha had hap => (hprev a ha had hap).symm)

/-- The terminal coordinates may vary simultaneously. No prime in
this set can divide a positive even gap or influence a later bit. -/
def Terminal (D q p : Nat) : Prop :=
  Atom p ∧ p%2=1 ∧ 2*p>D ∧ D<p+2*q

theorem terminal_divisor_eq {D q r d : Nat} (hr : Terminal D q r)
    (hd : 0<d) (hdD : d≤D) (hdiv : r∣d) : r=d := by
  obtain ⟨k,hk⟩ := hdiv
  have hkpos : 0<k := by
    by_cases h : k=0
    · simp [h] at hk
      omega
    · omega
  by_cases h : k=1
  · simp [h] at hk
    omega
  · have hh := Nat.mul_le_mul_left r (show 2≤k by omega)
    have := hr.2.2.1
    omega

/-- Transfer a selected bit provided the target endpoint is eligible
at that offset. Only nonterminal earlier bits need to agree. -/
theorem terminal_set_transfer {n m q D d : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0) (hs : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hres : ∀ r, Atom r → r≤D → ¬ Terminal D q r → n%r=m%r)
    (hd : 0<d) (hdD : d≤D)
    (hprev : ∀ a, 0<a → a<d → ¬ Terminal D q a → (B a ↔ C a))
    (hcm : Nat.Coprime (m-d) m) (hb : B d) : C d := by
  obtain ⟨hca, hhist⟩ := (hB d hd (by omega)).mp hb
  apply (lag_accept_iff hC hm hs hd (by omega)).mpr
  refine ⟨hcm,?_⟩
  intro a ha had hlag hac
  have han : ¬ Terminal D q a := by
    intro h
    have := h.2.2.2
    omega
  have hab := (hprev a ha had han).mpr hac
  have hcop := hhist a ha had hab
  have hgap := (gap_coprime (by omega : a≤d) (by omega : d≤n)).mp hcop
  have hao := odd_offset_of_eligible (by omega : a≤n) hn ((hB a ha (by omega)).mp hab).1
  have hdo := odd_offset_of_eligible (by omega : d≤n) hn hca
  apply (gap_coprime (by omega : a≤d) (by omega : d≤m)).mpr
  apply transfer_gap (by omega : d≤n) (by omega : d≤m) (by omega) _ hgap
  intro r hr hrd
  have hle := Nat.le_of_dvd (by omega : 0<d-a) hrd
  apply hres r hr (by omega)
  intro ht
  have := twice_dvd_gap ht.2.1 had (hao.trans hdo.symm) hrd
  have := ht.2.2.1
  omega

theorem terminal_anchor_transfer {n m q D d : Nat}
    (hDn : D<n) (hDm : D<m) (hd : 0<d) (hdD : d≤D)
    (hres : ∀ r, Atom r → r≤D → ¬ Terminal D q r → n%r=m%r)
    (hnd : ¬ Terminal D q d)
    (hc : Nat.Coprime (n-d) n) : Nat.Coprime (m-d) m := by
  have hgap := (gap_coprime (a:=0) (by omega : 0≤d) (by omega : d≤n)).mp hc
  simp only [Nat.sub_zero] at hgap
  apply (gap_coprime (a:=0) (by omega : 0≤d) (by omega : d≤m)).mpr
  apply transfer_gap (by omega : d≤n) (by omega : d≤m) (by omega) _ hgap
  intro r hr hrd
  have hle := Nat.le_of_dvd hd hrd
  apply hres r hr (by omega)
  intro ht
  exact hnd ((terminal_divisor_eq ht hd hdD hrd) ▸ ht)

/-- Simultaneous elimination: agreement on nonterminal prime
coordinates alone forces equality at every nonterminal offset. -/
theorem terminal_set_independent {n m q D : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0)
    (hsn : SmallPrimeAnchor n q) (hsm : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hres : ∀ r, Atom r → r≤D → ¬ Terminal D q r → n%r=m%r) :
    ∀ d, 0<d → d≤D → ¬ Terminal D q d → (B d ↔ C d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hdD hnd
    have hprev : ∀ a, 0<a → a<d → ¬ Terminal D q a → (B a ↔ C a) :=
      fun a ha had hna => ih a had ha (by omega) hna
    have hrev := fun r hr hle hne => (hres r hr hle hne).symm
    constructor
    · intro hb
      have hc := ((hB d hd (by omega)).mp hb).1
      exact terminal_set_transfer hn hm hsm hB hC hDn hDm hres hd hdD hprev
        (terminal_anchor_transfer hDn hDm hd hdD hres hnd hc) hb
    · intro hc
      have hb := ((hC d hd (by omega)).mp hc).1
      exact terminal_set_transfer hm hn hsn hC hB hDm hDn hrev hd hdD
        (fun a ha had hna => (hprev a ha had hna).symm)
        (terminal_anchor_transfer hDm hDn hd hdD hrev hnd hb) hc

/-- At a terminal prime, the only varying local coordinate is whether
its own residue is zero. In particular all nonzero residues are
interchangeable for the acceptance bit. -/
theorem terminal_set_bit_transfer {n m q D d : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0)
    (hsn : SmallPrimeAnchor n q) (hsm : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hres : ∀ r, Atom r → r≤D → ¬ Terminal D q r → n%r=m%r)
    (hd : Terminal D q d) (hdD : d≤D)
    (hmd : m%d≠0) (hb : B d) : C d := by
  have hd0 : 0<d := by have := hd.1.1; omega
  have hc : Nat.Coprime (m-d) d := by
    apply coprime_atom_of_not_dvd hd.1
    intro h
    have hh := dvd_gap_mod_eq (by omega : d≤m) h
    exact hmd (hh.symm.trans (Nat.mod_self d))
  have he := (gap_coprime (a:=0) (by omega : 0≤d) (by omega : d≤m)).mpr hc
  exact terminal_set_transfer hn hm hsm hB hC hDn hDm hres hd0 hdD
    (fun a ha had hna => terminal_set_independent hn hm hsn hsm hB hC hDn hDm hres
      a ha (by omega) hna) he hb

theorem terminal_zero_reject {n d : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hp : Atom d) (hdn : d<n) (h0 : n%d=0) :
    ¬ B d := by
  intro hb
  have hd : 0<d := by have := hp.1; omega
  have hc := ((hB d hd hdn).mp hb).1
  have hn : d∣n := Nat.dvd_iff_mod_eq_zero.mpr h0
  have hnd : d∣n-d := Nat.dvd_sub hn (Nat.dvd_refl d)
  have he := Nat.dvd_gcd hnd hn
  rw [hc.gcd_eq_one] at he
  have := Nat.eq_one_of_dvd_one he
  have := hp.1
  omega

/-- Exact simultaneous factorization of the terminal bits relative to
a reference endpoint m with nonzero residues at terminal primes.
The reference's bit is an eligibility-independent gate; the target n
multiplies it by the Boolean n mod d != 0. -/
theorem terminal_set_factorization {n m q D d : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0)
    (hsn : SmallPrimeAnchor n q) (hsm : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hres : ∀ r, Atom r → r≤D → ¬ Terminal D q r → n%r=m%r)
    (hd : Terminal D q d) (hdD : d≤D) (hmd : m%d≠0) :
    B d ↔ C d ∧ n%d≠0 := by
  constructor
  · intro hb
    refine ⟨terminal_set_bit_transfer hn hm hsn hsm hB hC hDn hDm hres hd hdD hmd hb,?_⟩
    intro h
    exact terminal_zero_reject hB hd.1 (by omega) h hb
  · intro ⟨hc,hnd⟩
    exact terminal_set_bit_transfer hm hn hsm hsn hC hB hDm hDn
      (fun r hr hle hne => (hres r hr hle hne).symm) hd hdD hnd hc

/-- Within a fixed nonterminal residue fibre, setting every terminal
prime residue to zero minimizes the selected set by inclusion. This
does not assert that the least endpoint in that fibre is small. -/
theorem terminal_zero_minimal {n m q D : Nat} {B C : Nat → Prop}
    (hn : n%2=0) (hm : m%2=0)
    (hsn : SmallPrimeAnchor n q) (hsm : SmallPrimeAnchor m q)
    (hB : Greedy n B) (hC : Greedy m C)
    (hDn : D<n) (hDm : D<m)
    (hres : ∀ r, Atom r → r≤D → ¬ Terminal D q r → n%r=m%r)
    (hz : ∀ d, Terminal D q d → d≤D → n%d=0) :
    ∀ d, 0<d → d≤D → B d → C d := by
  intro d hd hdD hb
  by_cases ht : Terminal D q d
  · exact False.elim (terminal_zero_reject hB ht.1 (by omega) (hz d ht hdD) hb)
  · exact (terminal_set_independent hn hm hsn hsm hB hC hDn hDm hres d hd hdD ht).mp hb

-- Kernel-evaluated controls, newest accepted offset first.
example : scan 14 11 = [9,5,3,1] := by decide
example : scan 2 100 = [1] := by decide
example : scan 1 10 = [] := by decide
example : scan 10 3 = scan 4 3 := by decide

/-- Kernel-evaluated positive lag and sharp terminal boundary pair. -/
theorem lag_boundary_controls :
    5 ∈ scan 14 11 ∧ 11 ∉ scan 14 11 ∧
    Nat.gcd (14-11) (14-5)=3 := by decide

set_option maxRecDepth 4096 in
theorem terminal_boundary_controls :
    scan 20 17 = [13,11,9,7,3,1] ∧
    scan 92840 17 = [17,13,9,7,3,1] := by decide

end Erdos460Causal

#print axioms Erdos460Causal.gap_coprime
#print axioms Erdos460Causal.coprime_prod
#print axioms Erdos460Causal.gap_product_iff
#print axioms Erdos460Causal.scan_bounds
#print axioms Erdos460Causal.scan_old
#print axioms Erdos460Causal.scan_prefix
#print axioms Erdos460Causal.scan_new
#print axioms Erdos460Causal.scan_greedy
#print axioms Erdos460Causal.greedy_unique

#print axioms Erdos460Causal.scan_nodup
#print axioms Erdos460Causal.not_diverges_iff
#print axioms Erdos460Causal.coprime_shift
#print axioms Erdos460Causal.scan_replay

#print axioms Erdos460Causal.coprime_shift_pow

#print axioms Erdos460Causal.accepted_gap_support
#print axioms Erdos460Causal.coprime_modulus_forces
#print axioms Erdos460Causal.gap_factor_dvd
#print axioms Erdos460Causal.mod_eq_implies_dvd_gap
#print axioms Erdos460Causal.accepted_residue_distinct
#print axioms Erdos460Causal.nodup_map_injective
#print axioms Erdos460Causal.certificate_count_le
#print axioms Erdos460Causal.certificate_survivor_count

#print axioms Erdos460Causal.certificate_length_bound

#print axioms Erdos460Causal.planned_bounds
#print axioms Erdos460Causal.realize_plan

#print axioms Erdos460Causal.atom_factor
#print axioms Erdos460Causal.dvd_gap_mod_eq
#print axioms Erdos460Causal.reject_iff_residue
#print axioms Erdos460Causal.realized_plan_constraints

#print axioms Erdos460Causal.atom_two
#print axioms Erdos460Causal.atom_three
#print axioms Erdos460Causal.atom_five
#print axioms Erdos460Causal.coprime_atom_of_not_dvd
#print axioms Erdos460Causal.conflict_plan_impossible

#print axioms Erdos460Causal.plan_residue_iff

#print axioms Erdos460Causal.odd_mark
#print axioms Erdos460Causal.odd_offset_of_eligible
#print axioms Erdos460Causal.twice_dvd_gap
#print axioms Erdos460Causal.collision_lag
#print axioms Erdos460Causal.lag_accept_iff

#print axioms Erdos460Causal.transfer_gap
#print axioms Erdos460Causal.terminal_prime_transfer
#print axioms Erdos460Causal.terminal_prime_independent

#print axioms Erdos460Causal.lag_boundary_controls
#print axioms Erdos460Causal.terminal_boundary_controls

#print axioms Erdos460Causal.terminal_divisor_eq
#print axioms Erdos460Causal.terminal_set_transfer
#print axioms Erdos460Causal.terminal_anchor_transfer
#print axioms Erdos460Causal.terminal_set_independent
#print axioms Erdos460Causal.terminal_set_bit_transfer
#print axioms Erdos460Causal.terminal_zero_reject
#print axioms Erdos460Causal.terminal_set_factorization

#print axioms Erdos460Causal.terminal_zero_minimal
