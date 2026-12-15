import AcquisitionFixedPoint

/-! Exact endpoint-to-mark transposition for the rough factor-rank budget.
All weights are nonnegative natural weights (including floor(S/d)).
The analytic estimate in RoughFactorRank.md is separate. -/
namespace Erdos460.Acquisition.FactorRank

open Erdos460.Acquisition

def psum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => psum f n + f n

theorem psum_congr {f g : Nat → Nat} (N : Nat)
    (h : ∀ i, i < N → f i = g i) : psum f N = psum g N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [psum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem psum_mono {f g : Nat → Nat} (N : Nat)
    (h : ∀ i, i < N → f i ≤ g i) : psum f N ≤ psum g N := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem psum_add (f g : Nat → Nat) (N : Nat) :
    psum (fun i => f i+g i) N = psum f N + psum g N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [psum,ih]; omega

theorem psum_zero (N : Nat) : psum (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [psum,ih]

theorem psum_le_of_le (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    psum f a ≤ psum f b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases ha : a=b+1
    · rw [ha]
      exact Nat.le_refl _
    · have hh := ih (by omega)
      simp only [psum]
      omega

theorem psum_shift (f : Nat → Nat) (N : Nat) :
    psum f (N+1) = f 0 + psum (fun i => f (i+1)) N := by
  induction N with
  | zero => simp [psum]
  | succ n ih =>
    rw [psum,ih,psum]
    omega

theorem psum_reverse (f : Nat → Nat) (N : Nat) :
    psum (fun i => f (N-1-i)) N = psum f N := by
  induction N generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [psum,psum_shift f n]
    have he : psum (fun i => f (n+1-1-i)) n =
        psum (fun i => f ((n-1-i)+1)) n := by
      apply psum_congr
      intro i hi
      congr 1
      omega
    have hh := ih (fun j => f (j+1))
    change psum (fun i => f ((n-1-i)+1)) n = psum (fun i => f (i+1)) n at hh
    rw [he,hh,show n+1-1-n=0 by omega]
    omega

/-- The full integer triangle: m and d are zero-indexed here. -/
theorem triangle (F : Nat → Nat → Nat) (N : Nat) :
    psum (fun t => psum (fun j => F (t-j) j) (t+1)) N =
    psum (fun i => psum (F i) (N-i)) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [psum,ih]
    change psum (fun i => psum (F i) (n-i)) n + psum (fun j => F (n-j) j) (n+1) =
      psum (fun i => psum (F i) (n+1-i)) n + psum (F n) (n+1-n)
    have he : psum (fun i => psum (F i) (n+1-i)) n =
        psum (fun i => psum (F i) (n-i) + F i (n-i)) n := by
      apply psum_congr
      intro i hi
      rw [show n+1-i = (n-i)+1 by omega, psum]
    rw [he]
    have hsplit := psum_add (fun i => psum (F i) (n-i)) (fun i => F i (n-i)) n
    have hdiag : psum (fun i => F i (n-i)) (n+1) =
        psum (fun j => F (n-j) j) (n+1) := by
      calc
        _ = psum (fun j => F (n+1-1-j) (n-(n+1-1-j))) (n+1) :=
          (psum_reverse (fun i => F i (n-i)) (n+1)).symm
        _ = _ := by
          apply psum_congr
          intro j hj
          rw [show n+1-1-j=n-j by omega,show n-(n-j)=j by omega]
    have hlast : psum (F n) (n+1-n) = F n 0 := by
      rw [show n+1-n=1 by omega]
      simp [psum]
    have hdiagLast : psum (fun i => F i (n-i)) (n+1) =
      psum (fun i => F i (n-i)) n + F n 0 := by
      rw [psum,Nat.sub_self]
    rw [← hdiag,hdiagLast,hlast,hsplit]
    omega

/-- Exact multiplicity-counted factor rank, including prime powers. -/
def LowRank (K m : Nat) : Prop :=
  ∃ ps : List Nat, ps.length ≤ K ∧ ps.prod = m ∧
    ∀ p ∈ ps, Prime p

def Rough (m d : Nat) : Prop :=
  ∀ p, Prime p → p ∣ m → d < p

noncomputable def rankHit (K : Nat) (w : Nat → Nat) (m d : Nat) : Nat :=
  open Classical in
  if LowRank K m ∧ Rough m d then w d else 0

noncomputable def rankEndpoint (K : Nat) (w : Nat → Nat) (n : Nat) : Nat :=
  psum (fun j => rankHit K w (n-(j+1)) (j+1)) (n-1)

theorem rank_mean_transpose (K : Nat) (w : Nat → Nat) (N : Nat) :
    psum (fun t => rankEndpoint K w (t+2)) N =
      psum (fun i => psum (fun j => rankHit K w (i+1) (j+1)) (N-i)) N := by
  have he : psum (fun t => rankEndpoint K w (t+2)) N =
      psum (fun t => psum (fun j => rankHit K w ((t-j)+1) (j+1)) (t+1)) N := by
    apply psum_congr
    intro t ht
    unfold rankEndpoint
    rw [show t+2-1=t+1 by omega]
    apply psum_congr
    intro j hj
    rw [show t+2-(j+1)=t-j+1 by omega]
  rw [he,triangle (fun i j => rankHit K w (i+1) (j+1)) N]

theorem minimal_of_witness (P : Nat → Prop) (a : Nat) (ha : P a) :
    ∃ b, b ≤ a ∧ P b ∧ ∀ c, c < b → ¬ P c := by
  classical
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ c, c < a ∧ P c
    · obtain ⟨c,hca,hc⟩ := h
      obtain ⟨b,hb,hpb,hmin⟩ := ih c hca hc
      exact ⟨b,by omega,hpb,hmin⟩
    · exact ⟨a,Nat.le_refl _,ha,fun c hc hp => h ⟨c,hc,hp⟩⟩

def LeastPrime (m p : Nat) : Prop :=
  Prime p ∧ p ∣ m ∧ ∀ q, Prime q → q ∣ m → p ≤ q

theorem leastPrime_exists {m : Nat} (hm : 1 < m) : ∃ p, LeastPrime m p := by
  obtain ⟨a,ha,hdiv⟩ := prime_factor hm
  obtain ⟨p,_,hp,hmin⟩ := minimal_of_witness
    (fun q => Prime q ∧ q ∣ m) a ⟨ha,hdiv⟩
  exact ⟨p,hp.1,hp.2,fun q hq hqd => by
    by_cases hh : p≤q
    · exact hh
    · exact False.elim (hmin q (by omega) ⟨hq,hqd⟩)⟩

theorem rough_iff_lt_least {m d p : Nat} (h : LeastPrime m p) :
    Rough m d ↔ d < p := by
  constructor
  · intro hh
    exact hh p h.1 h.2.1
  · intro hd q hq hqd
    have hh := h.2.2 q hq hqd
    omega

noncomputable def least (m : Nat) : Nat :=
  open Classical in
  if h : 1 < m then Classical.choose (leastPrime_exists h) else 1

theorem least_spec {m : Nat} (hm : 1 < m) : LeastPrime m (least m) := by
  classical
  unfold least
  split
  · exact Classical.choose_spec (leastPrime_exists hm)
  · omega

theorem psum_trunc (w : Nat → Nat) (N C : Nat) :
    psum (fun i => if i<C then w i else 0) N = psum w (min N C) := by
  induction N with
  | zero => simp [psum]
  | succ n ih =>
    rw [psum,ih]
    by_cases hn : n<C
    · rw [ite_eq_left hn,Nat.min_eq_left (by omega : n≤C),
        Nat.min_eq_left (by omega : n+1≤C),psum]
    · rw [ite_eq_right hn,Nat.min_eq_right (by omega : C≤n),
        Nat.min_eq_right (by omega : C≤n+1),Nat.add_zero]

/-- A mark of bounded factor rank contributes to all subsequent endpoints
only up to its least prime. The cutoff is exact, not a heuristic density. -/
theorem rank_mark_exact {m : Nat} (hm : 1<m)
    (K : Nat) (w : Nat → Nat) (N : Nat) :
    psum (fun j => rankHit K w m (j+1)) N =
      (open Classical in if LowRank K m then psum (fun j => w (j+1)) (min N (least m-1)) else 0) := by
  classical
  by_cases hr : LowRank K m
  · rw [ite_eq_left hr,← psum_trunc (fun j => w (j+1)) N (least m-1)]
    apply psum_congr
    intro j _
    unfold rankHit
    rw [rough_iff_lt_least (least_spec hm)]
    by_cases hj : j<least m-1
    · rw [ite_eq_left hj,ite_eq_left ⟨hr,by omega⟩]
    · rw [ite_eq_right hj,ite_eq_right (fun h => hj (by have := h.2; omega))]
  · rw [ite_eq_right hr,← psum_zero N]
    apply psum_congr
    intro j _
    unfold rankHit
    rw [ite_eq_right (fun hh => hr hh.1)]

/-- The unit is the only mark for which the least-prime cutoff is absent. -/
theorem rank_unit_exact (K : Nat) (w : Nat → Nat) (N : Nat) :
    psum (fun j => rankHit K w 1 (j+1)) N = psum (fun j => w (j+1)) N := by
  classical
  apply psum_congr
  intro j _
  unfold rankHit
  apply ite_eq_left
  refine ⟨⟨[],by simp,by simp,by simp⟩,?_⟩
  intro p hp hd
  rw [Nat.dvd_one] at hd
  have := hp.1
  omega

/-- All-integer endpoint sum bounded by the least-prime logarithmic
moment, represented here by exact arbitrary nonnegative finite weights.
The analytic evaluation is not included in this declaration. -/
noncomputable def rankBudget (K : Nat) (w : Nat → Nat) (m : Nat) : Nat :=
  open Classical in
  if LowRank K m then psum (fun j => w (j+1)) (least m-1) else 0

theorem rank_mean_budget (K : Nat) (w : Nat → Nat) (N : Nat) :
    psum (fun t => rankEndpoint K w (t+2)) N ≤
      psum (fun j => w (j+1)) N +
      psum (fun i => rankBudget K w (i+2)) (N-1) := by
  cases N with
  | zero => simp [psum]
  | succ n =>
    rw [rank_mean_transpose,psum_shift]
    simp only [Nat.zero_add,Nat.sub_zero,Nat.add_sub_cancel]
    rw [rank_unit_exact]
    apply Nat.add_le_add_left
    apply psum_mono
    intro i hi
    rw [rank_mark_exact (by omega : 1<i+1+1)]
    unfold rankBudget
    have he : i+1+1=i+2 := by omega
    rw [he]
    classical
    split
    · exact psum_le_of_le _ (Nat.min_le_right _ _)
    · exact Nat.le_refl _

theorem prime_mem_dvd_prod {ps : List Nat} {p : Nat} (hp : p ∈ ps) :
    p ∣ ps.prod := by
  induction ps with
  | nil => simp at hp
  | cons a as ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left _ _)

theorem rough_rank_height (ps : List Nat) (d : Nat)
    (hp : ∀ p ∈ ps, Prime p) (hr : Rough ps.prod d) :
    (d+1)^ps.length ≤ ps.prod := by
  have hall : ∀ p ∈ ps, d+1 ≤ p := fun p hm => by
    have hh := hr p (hp p hm) (prime_mem_dvd_prod hm)
    omega
  clear hp hr
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hhead := hall p (by simp)
    have htail := ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons,List.prod_cons,Nat.pow_succ]
    rw [Nat.mul_comm ((d+1)^ps.length) (d+1)]
    exact Nat.mul_le_mul hhead htail

/-- High-rank rough marks necessarily occur at subpower offsets.
No conclusion about their abundance is inferred from height alone. -/
theorem rough_high_rank_small_offset {n d k : Nat} (_hd : d<n)
    (ps : List Nat) (hlen : k ≤ ps.length) (hm : ps.prod=n-d)
    (hp : ∀ p ∈ ps, Prime p) (hr : Rough (n-d) d) :
    (d+1)^k ≤ n-d := by
  rw [← hm] at hr ⊢
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hlen)
    (rough_rank_height ps d hp hr)

theorem rough_is_fresh {n d : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d<n) (hr : Rough (n-d) d) : Fresh n tau d := by
  refine ⟨hd,?_⟩
  intro p hp hpd
  by_cases hh : d≤tau p
  · exact hh
  · exfalso
    have ht : tau p<d := by omega
    have ho := h.incidence p hp (by omega)
    have hgap := Nat.dvd_sub ho hpd
    rw [show n-tau p-(n-d)=d-tau p by omega] at hgap
    have hle := Nat.le_of_dvd (by omega) hgap
    have hrp := hr p hp hpd
    omega

#print axioms triangle
#print axioms rank_mean_transpose
#print axioms leastPrime_exists
#print axioms rank_mark_exact
#print axioms rank_mean_budget
#print axioms rough_rank_height
#print axioms rough_high_rank_small_offset
#print axioms rough_is_fresh

/-- Every positive mark has a finite prime factorization. Uniqueness
is not needed: failure of LowRank bounds the length of every one. -/
theorem factorization_exists (m : Nat) (hm : 0<m) :
    ∃ ps : List Nat, ps.prod=m ∧ ∀ p ∈ ps, Prime p := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m=1
    · exact ⟨[],by simp [he],by simp⟩
    · obtain ⟨p,hp,hdiv⟩ := prime_factor (by omega : 1<m)
      obtain ⟨k,hk⟩ := hdiv
      have hk0 : 0<k := by
        by_cases hz : k=0
        · rw [hz,Nat.mul_zero] at hk
          omega
        · omega
      have h2 : 2*k ≤ p*k := Nat.mul_le_mul_right k (by have := hp.1; omega)
      have hkm : k<m := by omega
      obtain ⟨ps,hprod,hps⟩ := ih k hkm hk0
      refine ⟨p::ps,by rw [List.prod_cons,hprod,← hk],?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hp
      · exact hps q hmem

theorem highRank_rough_height {n d K : Nat} (hd : d<n)
    (hK : ¬ LowRank K (n-d)) (hr : Rough (n-d) d) :
    (d+1)^(K+1) ≤ n-d := by
  obtain ⟨ps,hm,hp⟩ := factorization_exists (n-d) (by omega)
  have hlen : K+1 ≤ ps.length := by
    by_cases h : ps.length ≤ K
    · exact False.elim (hK ⟨ps,h,hm,hp⟩)
    · omega
  exact rough_high_rank_small_offset hd ps hlen hm hp hr

noncomputable def highRankHit (K : Nat) (w : Nat → Nat) (m d : Nat) : Nat :=
  open Classical in
  if ¬ LowRank K m ∧ Rough m d then w d else 0

noncomputable def highRankEndpoint (K : Nat) (w : Nat → Nat) (n : Nat) : Nat :=
  psum (fun j => highRankHit K w (n-(j+1)) (j+1)) (n-1)

noncomputable def properHit (n : Nat) (tau w : Nat → Nat) (d : Nat) : Nat :=
  open Classical in
  if Fresh n tau d ∧ ¬ Rough (n-d) d then w d else 0

noncomputable def properEndpoint (n : Nat) (tau w : Nat → Nat) : Nat :=
  psum (fun j => properHit n tau w (j+1)) (n-1)

noncomputable def selectedHit (n : Nat) (tau w : Nat → Nat) (d : Nat) : Nat :=
  open Classical in
  if Fresh n tau d then w d else 0

noncomputable def selectedEndpoint (n : Nat) (tau w : Nat → Nat) : Nat :=
  psum (fun j => selectedHit n tau w (j+1)) (n-1)

theorem hit_partition {n d : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d<n) (K : Nat) (w : Nat → Nat) :
    selectedHit n tau w d = rankHit K w (n-d) d +
      highRankHit K w (n-d) d + properHit n tau w d := by
  classical
  by_cases hr : Rough (n-d) d
  · have hf := rough_is_fresh h hd hr
    by_cases hK : LowRank K (n-d)
    · simp [selectedHit,rankHit,highRankHit,properHit,hr,hf,hK]
    · simp [selectedHit,rankHit,highRankHit,properHit,hr,hf,hK]
  · simp [selectedHit,rankHit,highRankHit,properHit,hr]

/-- Exact split of the actual greedy sum into fixed-rank rough,
higher-rank rough, and proper. All weights may be scaled reciprocals. -/
theorem selected_partition {n : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (K : Nat) (w : Nat → Nat) :
    selectedEndpoint n tau w =
      rankEndpoint K w n + highRankEndpoint K w n + properEndpoint n tau w := by
  unfold selectedEndpoint rankEndpoint highRankEndpoint properEndpoint
  have he : psum (fun j => selectedHit n tau w (j+1)) (n-1) =
    psum (fun j => rankHit K w (n-(j+1)) (j+1) +
      highRankHit K w (n-(j+1)) (j+1) + properHit n tau w (j+1)) (n-1) := by
    apply psum_congr
    intro j hj
    exact hit_partition h (by omega) K w
  rw [he]
  exact (psum_add _ _ _).trans (congrArg (fun a => a + _) (psum_add _ _ _))

/-- A uniform mean budget provides a bounded value beyond every cutoff.
No mean-to-pointwise promotion is made. -/
theorem bounded_subsequence_of_mean (f : Nat → Nat) (C : Nat)
    (h : ∀ N, psum f N ≤ C*N) (K : Nat) :
    ∃ j, K≤j ∧ f j ≤ 2*C := by
  classical
  by_cases he : ∃ j, K≤j ∧ f j ≤ 2*C
  · exact he
  · have hl : ∀ j, K≤j → 2*C+1 ≤ f j := by
      intro j hj
      by_cases hsmall : f j ≤ 2*C
      · exact False.elim (he ⟨j,hj,hsmall⟩)
      · omega
    have hcount : ∀ L, (2*C+1)*L ≤ psum f (K+L) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        have hj := hl (K+L) (by omega)
        rw [Nat.mul_succ,show K+(L+1)=K+L+1 by omega,psum]
        exact Nat.add_le_add ih hj
    have hh := Nat.le_trans (hcount (K+1)) (h (K+(K+1)))
    have h1 : (2*C+1)*(K+1) = C*K+C*K+K+2*C+1 := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    have h2 : C*(K+(K+1)) = C*K+C*K+C := by
      simp only [Nat.mul_add,Nat.mul_one]
      omega

    rw [h1,h2] at hh
    omega

#print axioms factorization_exists
#print axioms highRank_rough_height
#print axioms selected_partition
#print axioms bounded_subsequence_of_mean

end Erdos460.Acquisition.FactorRank
