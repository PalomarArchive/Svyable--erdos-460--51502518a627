import Finite

set_option warningAsError true

namespace Erdos460.BackwardCofactor

open Erdos460

/-- A rejected translate has an earlier conflicting translate, including the anchor. -/
theorem rejected_predecessor {n t : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (ht : t ∈ Finset.Ico 1 n) (hnot : t ∉ A) :
    ∃ y : ℕ, t < y ∧ y ≤ n ∧ (y = n ∨ y ∈ A) ∧ ¬ Nat.Coprime t y := by
  classical
  by_contra h
  apply hnot
  apply hG.2.2 t ht
  · intro _
    by_contra hc
    exact h ⟨n, (Finset.mem_Ico.mp ht).2, le_rfl, Or.inl rfl, hc⟩
  · intro y hy hty
    by_contra hc
    exact h ⟨y, hty, (Finset.mem_Ico.mp (hG.1.1 hy)).2.le, Or.inr hy, hc⟩

/-- The shadow of a later selected translate d*m at earlier translate d*(m+k).
The witness is a genuine earlier claim, not just a prime divisor. -/
structure ShadowWitness (n d m k q : ℕ) (A : Finset ℕ) : Prop where
  prime : q.Prime
  cofactor : q ∣ m+k
  bound : q ≤ n-d*(m+k)
  not_owner : ¬ q ∣ d*m
  not_multiplier : ¬ q ∣ k
  earlier : ∃ y : ℕ, d*(m+k) < y ∧ y ≤ n ∧ (y = n ∨ y ∈ A) ∧ q ∣ y

/-- Every positive earlier point on a selected translate's divisor grid
must be blocked by a prime outside the selected translate and multiplier. -/
theorem cofactor_shadow {n d m k : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hd : 2 ≤ d) (hk : 0 < k)
    (hx : d*m ∈ A) (ht : d*(m+k) < n) :
    ∃ q : ℕ, ShadowWitness n d m k q A := by
  have hdk : 0 < d*k := Nat.mul_pos (by omega) hk
  have hlt : d*m < d*(m+k) := by rw [Nat.mul_add]; omega
  have htI : d*(m+k) ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, ht⟩
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hpx : d.minFac ∣ d*m := dvd_mul_of_dvd_left (Nat.minFac_dvd d) m
  have hpt : d.minFac ∣ d*(m+k) := dvd_mul_of_dvd_left (Nat.minFac_dvd d) (m+k)
  have hnot : d*(m+k) ∉ A := by
    intro ha
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨d.minFac, hp, hpx, hpt⟩)
      (hG.1.2 hx ha (by omega))
  obtain ⟨y, hty, hyn, hy, hnc⟩ := rejected_predecessor hG htI hnot
  obtain ⟨q, hq, hqt, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hqbound : q ≤ n-d*(m+k) := by
    have hgap := Nat.dvd_sub hqy hqt
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hty) hgap
    omega
  have hqx : ¬ q ∣ d*m := by
    intro hqdm
    have hcop : Nat.Coprime (d*m) y := by
      rcases hy with rfl | hy
      · exact hG.2.1 (d*m) hx rfl
      · exact hG.1.2 hx hy (by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqdm,hqy⟩) hcop
  have hqd : ¬ q ∣ d := fun h => hqx (dvd_mul_of_dvd_left h m)
  have hqmk : q ∣ m+k := (hq.dvd_mul.mp hqt).resolve_left hqd
  have hqk : ¬ q ∣ k := by
    intro h
    have hsub : q ∣ m := by simpa using Nat.dvd_sub hqmk h
    exact hqx (dvd_mul_of_dvd_right hsub d)
  exact ⟨q, ⟨hq, hqmk, hqbound, hqx, hqk, ⟨y, hty, hyn, hy, hqy⟩⟩⟩

/-- M is any multiple of every prime up through Y; no primorial asymptotics. -/
def SmoothThrough (Y M : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ≤ Y → q ∣ M

theorem lifted_shadow {n d m M Y j : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hd : 2 ≤ d) (hM : 0 < M)
    (hs : SmoothThrough Y M) (hj : 0 < j)
    (hx : d*m ∈ A) (ht : d*(m+M*j) < n) :
    ∃ q : ℕ, Y < q ∧ ShadowWitness n d m (M*j) q A := by
  obtain ⟨q, hq⟩ := cofactor_shadow hG hd (Nat.mul_pos hM hj) hx ht
  refine ⟨q, ?_, hq⟩
  by_contra h
  exact hq.not_multiplier (dvd_mul_of_dvd_left (hs q hq.prime (by omega)) j)

/-- A lifted predecessor cannot lie in the interval of positive offsets [1,Y]. -/
theorem lifted_shadow_exclusion {n d m M Y j : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hd : 2 ≤ d) (hM : 0 < M)
    (hs : SmoothThrough Y M) (hj : 0 < j)
    (hx : d*m ∈ A) (ht : d*(m+M*j) < n) :
    Y < n-d*(m+M*j) := by
  obtain ⟨q, hY, hq⟩ := lifted_shadow hG hd hM hs hj hx ht
  exact lt_of_lt_of_le hY hq.bound

/-- Distinct grid indices within Y cannot have the same surviving blocker. -/
theorem lifted_shadow_no_collision {m M Y i j q : ℕ}
    (hp : q.Prime) (hY : Y < q) (hnot : ¬ q ∣ M*i)
    (hij : i < j) (hgap : j-i ≤ Y)
    (h1 : q ∣ m+M*i) (h2 : q ∣ m+M*j) : False := by
  have hnM : ¬ q ∣ M := fun h => hnot (dvd_mul_of_dvd_left h i)
  have he : m+M*j = m+M*i+M*(j-i) := by
    calc
      m+M*j = m+M*(i+(j-i)) := by rw [Nat.add_sub_of_le hij.le]
      _ = _ := by simp only [Nat.mul_add, Nat.add_assoc]
  have hdiv : q ∣ M*(j-i) := by
    have h := Nat.dvd_sub h2 h1
    rw [he] at h
    simpa using h
  have hqgap : q ∣ j-i := (hp.dvd_mul.mp hdiv).resolve_left hnM
  exact (not_le_of_gt hY) ((Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hqgap).trans hgap)

/-- All points of a lifted grid of index diameter at most Y require distinct
primes from genuinely earlier selected translates (or the anchor). -/
theorem lifted_grid_injection {n d m M Y : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hd : 2 ≤ d) (hM : 0 < M)
    (hs : SmoothThrough Y M) (hx : d*m ∈ A) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 0 < j ∧ d*(m+M*j) < n)
    (hdiam : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ Y) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑J : Set ℕ) ∧
      ∀ j ∈ J, Y < f j ∧ ShadowWitness n d m (M*j) (f j) A := by
  classical
  have hex : ∀ j ∈ J, ∃ q : ℕ, Y < q ∧ ShadowWitness n d m (M*j) q A :=
    fun j hj => lifted_shadow hG hd hM hs (hJ j hj).1 hx (hJ j hj).2
  let f (j : ℕ) : ℕ := if hj : j ∈ J then Classical.choose (hex j hj) else 0
  have hf : ∀ j ∈ J, Y < f j ∧ ShadowWitness n d m (M*j) (f j) A := by
    intro j hj
    simp only [f, dite_eq_left hj]
    exact Classical.choose_spec (hex j hj)
  refine ⟨f, ?_, hf⟩
  intro i hi j hj heq
  change i ∈ J at hi
  change j ∈ J at hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h2 : f i ∣ m+M*j := by rw [heq]; exact (hf j hj).2.cofactor
    exact lifted_shadow_no_collision (hf i hi).2.prime (hf i hi).1
      (hf i hi).2.not_multiplier hij (hdiam i hi j hj hij) (hf i hi).2.cofactor h2
  · have h2 : f j ∣ m+M*i := by rw [← heq]; exact (hf i hi).2.cofactor
    exact lifted_shadow_no_collision (hf j hj).2.prime (hf j hj).1
      (hf j hj).2.not_multiplier hji (hdiam j hj i hi hji) (hf j hj).2.cofactor h2

/-- Only primes actually owned strictly before the offset cutoff B are counted. -/
noncomputable def witnessPool (n B Y : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc Y B).filter fun q =>
    q.Prime ∧ ∃ y ∈ insert n A, n-y < B ∧ q ∣ y

theorem lifted_grid_capacity {n d m M Y B : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hd : 2 ≤ d) (hM : 0 < M)
    (hs : SmoothThrough Y M) (hx : d*m ∈ A) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 0 < j ∧ d*(m+M*j) < n)
    (hB : ∀ j ∈ J, n-d*(m+M*j) ≤ B)
    (hdiam : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ Y) :
    J.card ≤ (witnessPool n B Y A).card := by
  classical
  obtain ⟨f, hfinj, hf⟩ := lifted_grid_injection hG hd hM hs hx J hJ hdiam
  have hsub : J.image f ⊆ witnessPool n B Y A := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hY, hw⟩ := hf j hj
    obtain ⟨y, hty, hyn, hy, hqy⟩ := hw.earlier
    unfold witnessPool
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨hY, hw.bound.trans (hB j hj)⟩, hw.prime, y, ?_, ?_, hqy⟩
    · exact Finset.mem_insert.mpr hy
    · have := hB j hj
      have := (hJ j hj).2
      omega
  calc
    J.card = (J.image f).card := (Finset.card_image_of_injOn hfinj).symm
    _ ≤ (witnessPool n B Y A).card := Finset.card_le_card hsub


/-- A lifted predecessor point may come from any later selected owner and
any multiplier clearing the small primes. -/
def LiftedPoint (n Y a : ℕ) (A : Finset ℕ) : Prop :=
  ∃ d m M j : ℕ, 2 ≤ d ∧ 0 < M ∧ SmoothThrough Y M ∧ 0 < j ∧
    d*m ∈ A ∧ d*(m+M*j) < n ∧ a = n-d*(m+M*j)

/-- The witness of a lifted point is a prime >Y actually owned before it. -/
theorem lifted_point_blocker {n Y a : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hpoint : LiftedPoint n Y a A) :
    ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ≤ a ∧ q ∣ n-a ∧
      ∃ y ∈ insert n A, n-y < a ∧ q ∣ y := by
  obtain ⟨d,m,M,j,hd,hM,hs,hj,hx,ht,ha⟩ := hpoint
  obtain ⟨q,hY,hw⟩ := lifted_shadow hG hd hM hs hj hx ht
  obtain ⟨y,hty,hyn,hy,hqy⟩ := hw.earlier
  have he : n-a = d*(m+M*j) := by omega
  refine ⟨q,hw.prime,hY,?_,?_,y,Finset.mem_insert.mpr hy,?_,hqy⟩
  · rw [ha]
    exact hw.bound
  · rw [he]
    exact dvd_mul_of_dvd_right hw.cofactor d
  · omega

/-- Large witnesses cannot repeat across distinct nearby offsets, even
when those offsets arise from different owners or divisor grids. -/
theorem short_block_no_collision {n Y a b q : ℕ}
    (hY : Y < q) (hab : a < b) (hbn : b < n) (hgap : b-a ≤ Y)
    (hqa : q ∣ n-a) (hqb : q ∣ n-b) : False := by
  have he : n-a-(n-b) = b-a := by omega
  have hdiv : q ∣ b-a := by
    rw [← he]
    exact Nat.dvd_sub hqa hqb
  exact (not_le_of_gt hY) ((Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdiv).trans hgap)

/-- Cross-owner aggregate capacity: every distinct lifted predecessor
in an offset block of diameter Y consumes a different earlier prime. -/
theorem lifted_points_capacity {n Y B : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (T : Finset ℕ)
    (hT : ∀ a ∈ T, a < n ∧ a ≤ B ∧ LiftedPoint n Y a A)
    (hdiam : ∀ a ∈ T, ∀ b ∈ T, a < b → b-a ≤ Y) :
    T.card ≤ (witnessPool n B Y A).card := by
  classical
  have hex : ∀ a ∈ T, ∃ q : ℕ, q.Prime ∧ Y < q ∧ q ≤ a ∧ q ∣ n-a ∧
      ∃ y ∈ insert n A, n-y < a ∧ q ∣ y :=
    fun a ha => lifted_point_blocker hG (hT a ha).2.2
  let f (a : ℕ) : ℕ := if ha : a ∈ T then Classical.choose (hex a ha) else 0
  have hf : ∀ a ∈ T, (f a).Prime ∧ Y < f a ∧ f a ≤ a ∧ f a ∣ n-a ∧
      ∃ y ∈ insert n A, n-y < a ∧ f a ∣ y := by
    intro a ha
    simp only [f, dite_eq_left ha]
    exact Classical.choose_spec (hex a ha)
  have hinj : Set.InjOn f (↑T : Set ℕ) := by
    intro a ha b hb he
    change a ∈ T at ha
    change b ∈ T at hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hqb : f a ∣ n-b := by rw [he]; exact (hf b hb).2.2.2.1
      exact short_block_no_collision (hf a ha).2.1 hab (hT b hb).1
        (hdiam a ha b hb hab) (hf a ha).2.2.2.1 hqb
    · have hqa : f b ∣ n-a := by rw [← he]; exact (hf a ha).2.2.2.1
      exact short_block_no_collision (hf b hb).2.1 hba (hT a ha).1
        (hdiam b hb a ha hba) (hf b hb).2.2.2.1 hqa
  have hsub : T.image f ⊆ witnessPool n B Y A := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp,hY,hqa,_,y,hy,hylt,hyq⟩ := hf a ha
    unfold witnessPool
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hY,hqa.trans (hT a ha).2.1⟩,
      hp,y,hy,lt_of_lt_of_le hylt (hT a ha).2.1,hyq⟩
  calc
    T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (witnessPool n B Y A).card := Finset.card_le_card hsub

/-- Executable reference of the strict anchored scan, including the anchor. -/
def scan (n : ℕ) : List ℕ :=
  (List.range (n-1)).foldl
    (fun A i =>
      let a := i+1
      if A.all (fun b => Nat.gcd (n-a) (n-b) == 1) then A ++ [a] else A)
    [0]

theorem scan_boundary : scan 2 = [0,1] := by decide

theorem scan_falsifier : scan 20 = [0,1,3,7,9,11,13,19] := by decide

theorem scan_positive : scan 40 = [0,1,3,9,11,17,21,23,29,33,39] := by decide


/-- Concrete blockers check the actual scan, independently of abstract witnesses. -/
def blockingGcds (n a : ℕ) : List ℕ :=
  ((scan n).filter (fun c => c < a)).map (fun c => Nat.gcd (n-a) (n-c))

theorem scan_fake_control : scan 14 = [0,1,3,5,9,13] := by decide
theorem falsifier_gcds : blockingGcds 20 5 = [5,1,1] := by decide
theorem positive_grid_gcds : blockingGcds 40 19 = [1,3,1,1,1,1] ∧
    blockingGcds 40 5 = [5,1,1] := by decide

/-- The fake n=14 owner of 3 at offset 11 has no cofactor witness
for offset 5: m+k=3 and the proposed owner also equals 3. -/
theorem fake_shadow_impossible {A : Finset ℕ} :
    ¬ ∃ q : ℕ, ShadowWitness 14 3 1 2 q A := by
  rintro ⟨q,hq⟩
  exact hq.not_owner (by simpa using hq.cofactor)

#print axioms rejected_predecessor
#print axioms cofactor_shadow
#print axioms lifted_shadow
#print axioms lifted_shadow_exclusion
#print axioms lifted_shadow_no_collision
#print axioms lifted_grid_injection
#print axioms lifted_grid_capacity
#print axioms lifted_point_blocker
#print axioms short_block_no_collision
#print axioms lifted_points_capacity
#print axioms scan_fake_control
#print axioms falsifier_gcds
#print axioms positive_grid_gcds
#print axioms fake_shadow_impossible
#print axioms scan_boundary
#print axioms scan_falsifier
#print axioms scan_positive

end Erdos460.BackwardCofactor
