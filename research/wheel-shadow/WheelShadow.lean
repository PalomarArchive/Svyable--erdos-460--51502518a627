import AcquisitionFixedPoint

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.Acquisition

/-- A backward displacement by a multiple of an owned prime must already
have been blocked. The witness cannot divide the selected mark or the
multiplier. The anchor is allowed as a witness owner. -/
theorem backward_shadow {n b p t : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hpx : p ∣ n-b)
    (ht : 0 < t) (hstep : t*p < b) :
    ∃ q c, Prime q ∧ S c ∧ c < b-t*p ∧ q ∣ n-(b-t*p) ∧
      q ∣ (b-t*p)-c ∧ ¬ q ∣ n-b ∧ ¬ q ∣ t ∧ q ≤ b-t*p := by
  have hbn := ((hG b).mp hb).1
  have htp := Nat.mul_pos ht (by have := hp.1; omega : 0 < p)
  let a := b-t*p
  have ha : a < b := by dsimp [a]; omega
  have han : a < n := by omega
  have heq : n-a = n-b+t*p := by dsimp [a]; omega
  have hpa : p ∣ n-a := by
    rw [heq]
    exact Nat.dvd_add hpx (Nat.dvd_mul_left p t)
  have hnot : ¬ S a := fun hs =>
    Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hpx
      (greedy_pairwise hG hs hb (by omega))
  have hex : ∃ c, c < a ∧ S c ∧ ¬ Nat.Coprime (n-a) (n-c) := by
    classical
    by_cases he : ∃ c, c < a ∧ S c ∧ ¬ Nat.Coprime (n-a) (n-c)
    · exact he
    · exfalso
      apply hnot
      refine (hG a).mpr ⟨han, ?_⟩
      intro c hc hs
      by_cases hc' : Nat.Coprime (n-a) (n-c)
      · exact hc'
      · exact False.elim (he ⟨c,hc,hs,hc'⟩)
  obtain ⟨c,hca,hcs,hcop⟩ := hex
  obtain ⟨q,hq,hqg⟩ := prime_factor (by
    have hpos := Nat.gcd_pos_of_pos_left (n-c) (by omega : 0 < n-a)
    change Nat.gcd (n-a) (n-c) ≠ 1 at hcop
    omega : 1 < Nat.gcd (n-a) (n-c))
  have hqa := Nat.dvd_trans hqg (Nat.gcd_dvd_left (n-a) (n-c))
  have hqc := Nat.dvd_trans hqg (Nat.gcd_dvd_right (n-a) (n-c))
  have hqx : ¬ q ∣ n-b := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hq.1 hqc h
      (greedy_pairwise hG hcs hb (by omega))
  have hqt : ¬ q ∣ t := by
    intro hd
    have hmul := Nat.dvd_trans hd (Nat.dvd_mul_right t p)
    have hs := Nat.dvd_sub hqa hmul
    rw [heq, Nat.add_sub_cancel] at hs
    exact hqx hs
  have hgap := Nat.dvd_sub hqc hqa
  rw [show n-c-(n-a)=a-c by omega] at hgap
  have hle := Nat.le_of_dvd (by omega : 0 < a-c) hgap
  exact ⟨q,c,hq,hcs,hca,hqa,hgap,hqx,hqt,by omega⟩

/-- The wheel is allowed to be any positive multiple of the small primes;
no requirement on n or on anchor eligibility is made. -/
theorem wheel_shadow {n b p t Y : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hpx : p ∣ n-b)
    (ht : 0 < t) (hstep : t*p < b)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ t) :
    ∃ q c, Prime q ∧ S c ∧ c < b-t*p ∧ Y < q ∧
      q ∣ n-(b-t*p) ∧ q ∣ (b-t*p)-c ∧ ¬ q ∣ t ∧ q ≤ b-t*p := by
  obtain ⟨q,c,hq,hc,hca,hqa,hgap,_,hqt,hle⟩ :=
    backward_shadow hG hb hp hpx ht hstep
  have hY : Y < q := by
    by_cases hh : q ≤ Y
    · exact False.elim (hqt (hw q hq hh))
    · omega
  exact ⟨q,c,hq,hc,hca,hY,hqa,hgap,hqt,hle⟩

/-- An acquired prime cannot have a wheel-multiple predecessor in the
first Y offsets. This is a necessary condition at the actual endpoint. -/
theorem wheel_shadow_gap {n b p t Y : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hpx : p ∣ n-b)
    (ht : 0 < t) (hstep : t*p < b)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ t) : Y < b-t*p := by
  obtain ⟨q,_,_,_,_,hY,_,_,_,hle⟩ := wheel_shadow hG hb hp hpx ht hstep hw
  omega

/-- Prime cancellation on the wheel: after dividing out the stride t,
nearby labels cannot have a common witness larger than their distance. -/
theorem contracted_no_shared_prime {x t p r q Y : Nat}
    (hq : Prime q) (hqt : ¬ q ∣ t) (hY : Y < q)
    (hpr : p < r) (hwidth : r-p ≤ Y)
    (hqp : q ∣ x+t*p) (hqr : q ∣ x+t*r) : False := by
  have hcop : Nat.Coprime q t := by
    change Nat.gcd q t = 1
    rcases hq.2 _ (Nat.gcd_dvd_left q t) with h | h
    · exact h
    · exact False.elim (hqt (h ▸ Nat.gcd_dvd_right q t))
  have hd := Nat.dvd_sub hqr hqp
  rw [show x+t*r-(x+t*p)=t*(r-p) by
    rw [Nat.mul_sub_left_distrib]
    omega] at hd
  have hdiv := hcop.dvd_of_dvd_mul_left hd
  have hle := Nat.le_of_dvd (by omega : 0 < r-p) hdiv
  omega

/-- The width condition is on prime LABELS, not on physical row spacing.
The row separation t*(r-p) may be arbitrarily larger than Y. -/
theorem wheel_shadow_separation {n b p r t Y : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hr : Prime r)
    (hpx : p ∣ n-b) (hrx : r ∣ n-b) (ht : 0 < t)
    (hpr : p < r) (hstep : t*r < b) (hwidth : r-p ≤ Y)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ t) :
    ∃ q s c d, Prime q ∧ Prime s ∧ q ≠ s ∧ Y < q ∧ Y < s ∧
      S c ∧ S d ∧ c < b-t*p ∧ d < b-t*r ∧
      q ∣ n-(b-t*p) ∧ s ∣ n-(b-t*r) ∧ q ∣ n-c ∧ s ∣ n-d := by
  have htp := Nat.mul_lt_mul_of_pos_left hpr ht
  obtain ⟨q,c,hq,hc,hca,hqY,hqa,hqgap,hqt,_⟩ :=
    wheel_shadow hG hb hp hpx ht (by omega) hw
  obtain ⟨s,d,hs,hd,hda,hsY,hsa,hsgap,_,_⟩ :=
    wheel_shadow hG hb hr hrx ht hstep hw
  have hbn := ((hG b).mp hb).1
  have hqe : q ∣ n-b+t*p := by simpa only [show n-(b-t*p)=n-b+t*p by omega] using hqa
  have hse : s ∣ n-b+t*r := by simpa only [show n-(b-t*r)=n-b+t*r by omega] using hsa
  have hne : q ≠ s := by
    intro he
    subst s
    exact contracted_no_shared_prime hq hqt hqY hpr hwidth hqe hse
  have hqc := Nat.dvd_add hqa hqgap
  rw [show n-(b-t*p)+(b-t*p-c)=n-c by omega] at hqc
  have hsd := Nat.dvd_add hsa hsgap
  rw [show n-(b-t*r)+(b-t*r-d)=n-d by omega] at hsd
  exact ⟨q,s,c,d,hq,hs,hne,hqY,hsY,hc,hd,hca,hda,hqa,hsa,hqc,hsd⟩

/-- Remainder form: if pW is not beyond the selected offset, its
remainder must exceed the wheel cutoff. A zero remainder is excluded
by coprimality with the anchor, not by a positive-shadow hypothesis. -/
theorem wheel_remainder_exclusion {n b p W Y : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hpx : p ∣ n-b)
    (hW : 0 < W) (hbound : W*p ≤ b)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ W) : Y < b % (W*p) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hWp := Nat.mul_pos hW hp0
  let k := b / (W*p)
  have hk : 0 < k := Nat.div_pos hbound hWp
  have he := Nat.mod_add_div b (W*p)
  have hm : (W*k)*p = (W*p)*k := by
    rw [Nat.mul_assoc, Nat.mul_comm k p, ← Nat.mul_assoc]
  have hr : 0 < b % (W*p) := by
    by_cases hz : b % (W*p) = 0
    · have hpb : p ∣ b := by
        have hd := Nat.dvd_of_mod_eq_zero hz
        exact Nat.dvd_trans (Nat.dvd_mul_left p W) hd
      have hbn := ((hG b).mp hb).1
      have hn : p ∣ n := by
        have hh := Nat.dvd_add hpx hpb
        rw [show n-b+b=n by omega] at hh
        exact hh
      have hzero := greedy_zero hG (by omega : 0 < n)
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpx (by simpa using hn)
        (greedy_pairwise hG hb hzero (by omega)))
    · omega
  change b % (W*p) + (W*p)*k = b at he
  have ht : 0 < W*k := Nat.mul_pos hW hk
  have hstep : (W*k)*p < b := by omega
  have h := wheel_shadow_gap hG hb hp hpx ht hstep
    (fun q hq hqY => Nat.dvd_trans (hw q hq hqY) (Nat.dvd_mul_right W k))
  omega

/-- One delayed prime, rather than a cluster of co-acquired primes,
forces a complete injection of witness primes on any Y consecutive
positive wheel strides. This is still an assertion on one fixed n. -/
theorem wheel_stride_injection {n b p W Y K : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hpx : p ∣ n-b)
    (hW : 0 < W) (hstep : (W*p)*(K+Y) < b)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ W) :
    ∃ Q C : Fin Y → Nat,
      (∀ i, Prime (Q i) ∧ Y < Q i ∧ S (C i) ∧
        C i < b-(W*p)*(K+i.val+1) ∧
        Q i ∣ n-(b-(W*p)*(K+i.val+1)) ∧ Q i ∣ n-C i ∧
        ¬ Q i ∣ W*p) ∧
      (∀ i j, Q i = Q j → i = j) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hWp := Nat.mul_pos hW hp0
  have hbn := ((hG b).mp hb).1
  have hlocal : ∀ i : Fin Y, ∃ q c,
      Prime q ∧ Y < q ∧ S c ∧ c < b-(W*p)*(K+i.val+1) ∧
      q ∣ n-(b-(W*p)*(K+i.val+1)) ∧ q ∣ n-c ∧ ¬ q ∣ W*p := by
    intro i
    let k := K+i.val+1
    have hkle : k ≤ K+Y := by have := i.isLt; dsimp [k]; omega
    have hkp : 0 < k := by dsimp [k]; omega
    have hle := Nat.mul_le_mul_left (W*p) hkle
    have he : (W*k)*p = (W*p)*k := by
      rw [Nat.mul_assoc, Nat.mul_comm k p, ← Nat.mul_assoc]
    have ht := Nat.mul_pos hW hkp
    obtain ⟨q,c,hq,hc,hca,hqa,hgap,hqx,hqt,_⟩ :=
      backward_shadow hG hb hp hpx ht (by omega)
    rw [he] at hca hqa hgap
    have hY : Y < q := by
      by_cases hh : q ≤ Y
      · exact False.elim (hqt (Nat.dvd_trans (hw q hq hh) (Nat.dvd_mul_right W k)))
      · omega
    have hn := Nat.dvd_add hqa hgap
    rw [show n-(b-(W*p)*k)+(b-(W*p)*k-c)=n-c by omega] at hn
    have hnot : ¬ q ∣ W*p := by
      intro hd
      have hmul := Nat.dvd_trans hd (Nat.dvd_mul_right (W*p) k)
      have hs := Nat.dvd_sub hqa hmul
      rw [show n-(b-(W*p)*k)-(W*p)*k=n-b by omega] at hs
      exact hqx hs
    exact ⟨q,c,hq,hY,hc,hca,hqa,hn,hnot⟩
  classical
  let Q : Fin Y → Nat := fun i => Classical.choose (hlocal i)
  let C : Fin Y → Nat := fun i => Classical.choose (Classical.choose_spec (hlocal i))
  have hQC : ∀ i, Prime (Q i) ∧ Y < Q i ∧ S (C i) ∧
        C i < b-(W*p)*(K+i.val+1) ∧
        Q i ∣ n-(b-(W*p)*(K+i.val+1)) ∧ Q i ∣ n-C i ∧ ¬ Q i ∣ W*p :=
    fun i => Classical.choose_spec (Classical.choose_spec (hlocal i))
  refine ⟨Q,C,hQC,?_⟩
  have ordered : ∀ i j : Fin Y, i.val < j.val → Q i ≠ Q j := by
    intro i j hij he
    obtain ⟨hi,hiY,_,_,hid,_,hin⟩ := hQC i
    obtain ⟨_,_,_,_,hjd,_,_⟩ := hQC j
    rw [← he] at hjd
    have hi' : K+i.val+1 ≤ K+Y := by have := i.isLt; omega
    have hj' : K+j.val+1 ≤ K+Y := by have := j.isLt; omega
    have hmi := Nat.mul_le_mul_left (W*p) hi'
    have hmj := Nat.mul_le_mul_left (W*p) hj'
    rw [show n-(b-(W*p)*(K+i.val+1))=n-b+(W*p)*(K+i.val+1) by omega] at hid
    rw [show n-(b-(W*p)*(K+j.val+1))=n-b+(W*p)*(K+j.val+1) by omega] at hjd
    exact contracted_no_shared_prime hi hin hiY (by omega)
      (by have := j.isLt; omega) hid hjd
  intro i j he
  apply Fin.ext
  by_cases hlt : i.val < j.val
  · exact False.elim (ordered i j hlt he)
  · by_cases hgt : j.val < i.val
    · exact False.elim (ordered j i hgt he.symm)
    · omega

/-- Take the LAST Y wheel strides before the acquisition, not the first.
Even if b is arbitrarily large, all Y distinct witness primes were
claimed strictly before the fixed prefix W*p*Y at this same n. -/
theorem wheel_stride_prefix {n b p W Y : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hb : S b) (hp : Prime p) (hpx : p ∣ n-b)
    (hW : 0 < W) (hY : 0 < Y) (hbound : (W*p)*Y ≤ b)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ W) :
    ∃ Q C : Fin Y → Nat,
      (∀ i, Prime (Q i) ∧ Y < Q i ∧ S (C i) ∧
        C i < (W*p)*Y ∧ C i < b ∧ Q i < (W*p)*Y ∧ Q i ∣ n-C i ∧
        C i < b-(W*p)*(b/(W*p)-Y+i.val+1) ∧
        Q i ∣ n-(b-(W*p)*(b/(W*p)-Y+i.val+1))) ∧
      (∀ i j, Q i = Q j → i = j) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hWp := Nat.mul_pos hW hp0
  have hWp' : W*p ≤ b := by
    have h := Nat.mul_le_mul_left (W*p) (by omega : 1 ≤ Y)
    simp only [Nat.mul_one] at h
    omega
  let m := b/(W*p)
  have hm : Y ≤ m := (Nat.le_div_iff_mul_le hWp).mpr (by
    rw [Nat.mul_comm]; exact hbound)
  let K := m-Y
  have hKY : K+Y = m := by dsimp [K]; omega
  have he := Nat.mod_add_div b (W*p)
  change b%(W*p)+(W*p)*m = b at he
  have hr := wheel_remainder_exclusion hG hb hp hpx hW hWp' hw
  have hs : (W*p)*(K+Y) < b := by rw [hKY]; omega
  obtain ⟨Q,C,hQC,hinj⟩ := wheel_stride_injection hG hb hp hpx hW hs hw
  refine ⟨Q,C,?_,hinj⟩
  intro i
  obtain ⟨hq,hqY,hc,hca,hqa,hqc,_⟩ := hQC i
  have hlow : (W*p)*K ≤ (W*p)*(K+i.val+1) :=
    Nat.mul_le_mul_left (W*p) (by omega)
  have hlt := Nat.mod_lt b hWp
  have hmul : (W*p)*m = (W*p)*K+(W*p)*Y := by
    rw [← hKY, Nat.mul_add]
  have hmore : (W*p)*(K+1) ≤ (W*p)*(K+i.val+1) :=
    Nat.mul_le_mul_left (W*p) (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmore
  have hbn := ((hG b).mp hb).1
  have hg := Nat.dvd_sub hqc hqa
  rw [show n-C i-(n-(b-(W*p)*(K+i.val+1)))=b-(W*p)*(K+i.val+1)-C i by omega] at hg
  have hqle := Nat.le_of_dvd (by omega : 0 < b-(W*p)*(K+i.val+1)-C i) hg
  exact ⟨hq,hqY,hc,by omega,by omega,by omega,hqc,hca,hqa⟩

/-- An exact small-prime mask that prevents acquisition of 3 in the
entire prefix. This is a real arithmetic obstruction, not a fake ledger. -/
theorem mask_no_early_three {n M b : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hmod : n%3 = 2)
    (hmask : ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ n)
    (hb : S b) (hbM : b ≤ M) : ¬ 3 ∣ n-b := by
  intro h3
  have hbn := ((hG b).mp hb).1
  have hrem := Nat.dvd_iff_mod_eq_zero.mp h3
  have hbrem : b%3 = 2 := by omega
  obtain ⟨q,hq,hqb⟩ := prime_factor (by omega : 1 < b)
  have hqle := Nat.le_of_dvd (by omega : 0 < b) hqb
  have hqne : q ≠ 3 := by
    intro he
    subst q
    have h := Nat.dvd_iff_mod_eq_zero.mp hqb
    omega
  have hqn := hmask q hq (by omega) hqne
  have hzero := greedy_zero hG (by omega : 0 < n)
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 (Nat.dvd_sub hqn hqb)
    (by simpa using hqn) (greedy_pairwise hG hb hzero (by omega))

/-- Under that mask every actual earlier rejection witness in the
prefix is owned by zero. Distinct primes are not distinct paid owners. -/
theorem mask_witness_is_anchor {n M a q c : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hmod : n%3 = 2)
    (hmask : ∀ r, Prime r → r ≤ M → r ≠ 3 → r ∣ n)
    (han : a < n) (haM : a ≤ M) (hq : Prime q) (hc : S c) (hca : c < a)
    (hqa : q ∣ n-a) (hqc : q ∣ n-c) : c = 0 := by
  have hg := Nat.dvd_sub hqc hqa
  rw [show n-c-(n-a)=a-c by omega] at hg
  have hle := Nat.le_of_dvd (by omega : 0 < a-c) hg
  have hne : q ≠ 3 := by
    intro he
    subst q
    exact mask_no_early_three hG hmod hmask hc (by omega) hqc
  have hqn := hmask q hq (by omega) hne
  exact unique_owner hG hq hc (greedy_zero hG (by omega)) hqc (by simpa using hqn)

/-- The actual selected positive prefix is exactly the 3-smooth offsets.
The anchor and the endpoint exclusion are explicit. -/
theorem mask_prefix_smooth {n M a : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hmod : n%3 = 2)
    (hmask : ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ n)
    (ha : 0 < a) (han : a < n) (haM : a ≤ M) :
    S a ↔ ∀ q, Prime q → q ∣ a → q = 3 := by
  constructor
  · intro hs q hq hqa
    by_cases he : q = 3
    · exact he
    · have hqle := Nat.le_of_dvd ha hqa
      have hqn := hmask q hq (by omega) he
      have hzero := greedy_zero hG (by omega : 0 < n)
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hq.1 (Nat.dvd_sub hqn hqa)
        (by simpa using hqn) (greedy_pairwise hG hs hzero (by omega)))
  · intro hs
    refine (hG a).mpr ⟨han,?_⟩
    intro c hca hcs
    apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
    intro q hq hqa hqc
    have h0 := mask_witness_is_anchor hG hmod hmask han haM hq hcs hca hqa hqc
    have hqn : q ∣ n := by simpa [h0] using hqc
    have hgap := Nat.dvd_sub hqn hqa
    rw [show n-(n-a)=a by omega] at hgap
    have hq3 := hs q hq hgap
    subst q
    have h := Nat.dvd_iff_mod_eq_zero.mp hqn
    omega

/-- Explicit finite endpoint constructor: multiply only integers not
divisible by 3. No CRT existence oracle is necessary. -/
def threeFreeProduct : Nat → Nat
  | 0 => 1
  | m+1 => if (m+1)%3 = 0 then threeFreeProduct m else (m+1)*threeFreeProduct m

theorem threeFreeProduct_spec (M : Nat) :
    0 < threeFreeProduct M ∧ threeFreeProduct M % 3 ≠ 0 ∧
    ∀ d, d ≤ M → d%3 ≠ 0 → d ∣ threeFreeProduct M := by
  induction M with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    intro d hd hmod
    have : d=0 := by omega
    subst d
    exact False.elim (hmod (by decide))
  | succ M ih =>
    obtain ⟨hpos,hnz,hdiv⟩ := ih
    by_cases hm : (M+1)%3 = 0
    · simp only [threeFreeProduct, ite_eq_left hm]
      refine ⟨hpos,hnz,?_⟩
      intro d hd hmod
      have hlt : d ≤ M := by
        by_cases he : d=M+1
        · exact False.elim (hmod (he ▸ hm))
        · omega
      exact hdiv d hlt hmod
    · simp only [threeFreeProduct, ite_eq_right hm]
      refine ⟨Nat.mul_pos (by omega) hpos, ?_, ?_⟩
      · rw [Nat.mul_mod]
        have h1 : (M+1)%3 = 1 ∨ (M+1)%3 = 2 := by omega
        have h2 : threeFreeProduct M%3 = 1 ∨ threeFreeProduct M%3 = 2 := by omega
        rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp [h1,h2]
      · intro d hd hmod
        by_cases he : d=M+1
        · subst d
          exact Nat.dvd_mul_right _ _
        · exact Nat.dvd_trans (hdiv d (by omega) hmod) (Nat.dvd_mul_left _ _)

def lockedEndpoint (M : Nat) : Nat :=
  let D := threeFreeProduct M * (3*M+1)
  2*(D*D)

theorem locked_endpoint_spec (M : Nat) :
    M < lockedEndpoint M ∧ lockedEndpoint M%3 = 2 ∧
    ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ lockedEndpoint M := by
  obtain ⟨hp,hnz,hdiv⟩ := threeFreeProduct_spec M
  let D := threeFreeProduct M*(3*M+1)
  have hD : 3*M+1 ≤ D := by
    have h := Nat.mul_le_mul_right (3*M+1) (by omega : 1 ≤ threeFreeProduct M)
    simpa only [Nat.one_mul] using h
  have hDpos : 0 < D := by omega
  have hDrem : D%3 = 1 ∨ D%3 = 2 := by
    have hm : (3*M+1)%3 = 1 := by omega
    have hz : D%3 = threeFreeProduct M%3 := by
      dsimp [D]
      rw [Nat.mul_mod, hm, Nat.mul_one, Nat.mod_mod]
    omega
  change M < 2*(D*D) ∧ (2*(D*D))%3 = 2 ∧ _
  refine ⟨?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left D (by omega : 1 ≤ D)
    simp only [Nat.mul_one] at h
    omega
  · rw [Nat.mul_mod 2 (D*D) 3, Nat.mul_mod D D 3]
    rcases hDrem with h|h <;> rw [h] <;> decide
  · intro q hq hqM hne
    have hmod : q%3 ≠ 0 := by
      intro h
      rcases hq.2 3 (Nat.dvd_iff_mod_eq_zero.mpr h) with h|h
      · omega
      · exact hne h.symm
    have hqD : q ∣ D := Nat.dvd_trans (hdiv q hqM hmod) (Nat.dvd_mul_right _ _)
    exact Nat.dvd_trans (Nat.dvd_trans hqD (Nat.dvd_mul_right D D)) (Nat.dvd_mul_left _ 2)

/-- Every prime up to n is acquired somewhere in the complete scan. -/
theorem prime_has_owner {n p : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hp : Prime p) (hpn : p ≤ n) : ∃ b, S b ∧ p ∣ n-b := by
  classical
  by_cases he : ∃ b, S b ∧ p ∣ n-b
  · exact he
  · exfalso
    have hp0 : 0 < p := by have := hp.1; omega
    have hval : n-(n-p)=p := by omega
    have hs : S (n-p) := by
      refine (hG (n-p)).mpr ⟨by omega,?_⟩
      intro a ha hsa
      rw [hval]
      apply (coprime_iff_no_common_prime hp0).mpr
      intro q hq hqp hqa
      rcases hp.2 q hqp with h|h
      · have := hq.1; omega
      · subst q
        exact he ⟨a,hsa,hqa⟩
    exact he ⟨n-p,hs,by rw [hval]; exact Nat.dvd_refl p⟩

/-- Arbitrarily many distinct forced witness primes can be paid entirely
by the anchor, on an explicit actual endpoint. This defeats replacing
prime injection by positive reciprocal mass, without deciding #460. -/
theorem locked_anchor_sweep {W Y : Nat} (hW : 0 < W) (hY : 0 < Y)
    (hw : ∀ q, Prime q → q ≤ Y → q ∣ W) :
    let M := (W*3)*Y
    let n := lockedEndpoint M
    ∃ b, selected n b ∧ 3 ∣ n-b ∧ M < b ∧
      ∃ Q C : Fin Y → Nat,
        (∀ i, Prime (Q i) ∧ Y < Q i ∧ C i = 0 ∧ selected n (C i) ∧
          Q i ∣ n-C i ∧ C i < b-(W*3)*(b/(W*3)-Y+i.val+1) ∧
          Q i ∣ n-(b-(W*3)*(b/(W*3)-Y+i.val+1))) ∧
        (∀ i j, Q i = Q j → i = j) := by
  dsimp only
  let M := (W*3)*Y
  let n := lockedEndpoint M
  have hspec := locked_endpoint_spec M
  have hM : 3 ≤ M := by
    have h1 := Nat.mul_le_mul_right 3 (by omega : 1 ≤ W)
    have h2 := Nat.mul_le_mul_left (W*3) (by omega : 1 ≤ Y)
    simp only [Nat.one_mul,Nat.mul_one] at h1 h2
    dsimp [M]
    omega
  have h3 : Prime 3 := by
    refine ⟨by decide,?_⟩
    intro d hd
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    have hpos : 0 < d := by
      by_cases hz : d=0
      · subst d; simp at hd
      · omega
    by_cases h1 : d=1
    · exact Or.inl h1
    · by_cases h3 : d=3
      · exact Or.inr h3
      · have he : d=2 := by omega
        subst d
        exact False.elim ((by decide : ¬ 2 ∣ 3) hd)
  have hG := selected_greedy n
  obtain ⟨b,hb,hpb⟩ := prime_has_owner hG h3 (by omega : 3 ≤ n)
  have hlate : M < b := by
    by_cases hh : b ≤ M
    · exact False.elim (mask_no_early_three hG hspec.2.1 hspec.2.2 hb hh hpb)
    · omega
  obtain ⟨Q,C,hQC,hinj⟩ := wheel_stride_prefix hG hb h3 hpb hW hY (by omega : M ≤ b) hw
  refine ⟨b,hb,hpb,hlate,Q,C,?_,hinj⟩
  intro i
  obtain ⟨hq,hqY,hc,hcM,_,hqM,hqc,hca,hqa⟩ := hQC i
  have hne : Q i ≠ 3 := by
    intro he
    have h := mask_no_early_three hG hspec.2.1 hspec.2.2 hc (by omega)
    rw [he] at hqc
    exact h hqc
  have hqn := hspec.2.2 (Q i) hq (by omega) hne
  have hc0 := unique_owner hG hq hc (greedy_zero hG (by omega)) hqc (by simpa using hqn)
  exact ⟨hq,hqY,hc0,hc,hqc,hca,hqa⟩

/-- Independent finite scan of the strict anchored prefix. -/
def scan (n stop : Nat) : List Nat :=
  (List.range (min n stop)).foldl (fun A a =>
    if A.all (fun c => Nat.gcd (n-a) (n-c) == 1) then A ++ [a] else A) []

-- Smallest delayed example; anchor included and strict endpoint.
example : scan 8 8 = [0,1,3,5,7] := by decide
-- Unfiltered sharing: 5 and 7 co-owned at offset 9; both predecessor rows
-- are rejected by the anchor prime 2. It refutes unrestricted separation.
example : scan 44 10 = [0,1,3,5,7,9] := by decide
example : 5 ∣ 44-9 ∧ 7 ∣ 44-9 ∧ 2 ∣ 44-(9-5) ∧ 2 ∣ 44-(9-7) := by decide
-- Nonvacuity: label gap 2, physical gap 4, t=2, Y=2.
example : scan 1248 24 = [0,1,5,7,11,17,19,23] := by decide
example : 5 ∣ 1248-23 ∧ 7 ∣ 1248-23 ∧ 3 ∣ 1248-(23-2*7) ∧
    13 ∣ 1248-(23-2*5) := by decide
-- A single prime (7) acquired at 34, with two positive earlier owners.
-- W=2, Y=2, last two shadows 20 and 6, both strictly before 28.
example : scan 41 35 = [0,1,2,4,10,12,18,22,24,30,34] := by decide
example : 7 ∣ 41-34 ∧ 3 ∣ 41-20 ∧ 3 ∣ 41-2 ∧
    5 ∣ 41-6 ∧ 5 ∣ 41-1 := by decide
-- All distinct witness primes may belong to zero, at a real endpoint.
example : scan 45 39 = [0,1,2,4,8,14,16,22,26,28,32,38] := by decide
example : 7 ∣ 45-38 ∧ 3 ∣ 45-24 ∧ 3 ∣ 45 ∧ 5 ∣ 45-10 ∧ 5 ∣ 45 := by decide
example : scan (lockedEndpoint 12) 13 = [0,1,3,9] := by decide
example : scan 2 3 = [0,1] := by decide
example : scan 1 2 = [0] := by decide
example : scan 0 1 = [] := by decide

#print axioms backward_shadow
#print axioms wheel_shadow
#print axioms wheel_shadow_gap
#print axioms contracted_no_shared_prime
#print axioms wheel_shadow_separation
#print axioms wheel_remainder_exclusion
#print axioms wheel_stride_injection
#print axioms wheel_stride_prefix
#print axioms mask_no_early_three
#print axioms mask_witness_is_anchor
#print axioms mask_prefix_smooth
#print axioms threeFreeProduct_spec
#print axioms locked_endpoint_spec
#print axioms prime_has_owner
#print axioms locked_anchor_sweep

end Erdos460.Acquisition
