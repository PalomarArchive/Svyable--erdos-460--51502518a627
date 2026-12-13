import Lean

/-! A complete finite cyclic zero-cone certificate.
No probabilistic assumptions: a unit-step count with a zero forces
a triangular neighborhood of small values. The two-consecutive-root
integer moment defect therefore incurs a cubic, not quadratic, cost. -/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ConeWitness

def sumI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumI f n + f n

theorem sum_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    sumI f n = sumI g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumI, sumI, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_le (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumI f n ≤ sumI g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    simp only [sumI]
    omega

theorem sum_nonneg (f : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumI f n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h n (by omega)
    simp only [sumI]
    omega

theorem sum_append (f : Nat → Int) (a b : Nat) :
    sumI f (a+b) = sumI f a + sumI (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [sumI]
  | succ b ih =>
    rw [show a+(b+1) = (a+b)+1 by omega, sumI, sumI, ih]
    omega

theorem sum_prefix_le (f : Nat → Int) (n m : Nat) (hn : n ≤ m)
    (hf : ∀ i, 0 ≤ f i) : sumI f n ≤ sumI f m := by
  have he := sum_append f n (m-n)
  rw [show n+(m-n) = m by omega] at he
  have h := sum_nonneg (fun i => f (n+i)) (m-n) (fun i _ => hf _)
  omega

theorem sum_rotate (f : Nat → Int) (P a : Nat)
    (hper : ∀ i, f (i+P) = f i) :
    sumI (fun i => f (a+i)) P = sumI f P := by
  have h₁ := sum_append f a P
  have h₂ := sum_append f P a
  have he : sumI (fun i => f (P+i)) a = sumI f a := by
    apply sum_congr
    intro i _
    rw [Nat.add_comm P i, hper i]
  rw [Nat.add_comm P a, he] at h₂
  omega

def rootDefect (k x : Int) : Int := (x-k)*(x-k-1)

theorem root_nonneg (k x : Int) : 0 ≤ rootDefect k x := by
  unfold rootDefect
  by_cases h : x ≤ k
  · have hp := Int.mul_nonneg (show 0 ≤ k-x by omega)
      (show 0 ≤ k+1-x by omega)
    have he : (x-k)*(x-k-1) = (k-x)*(k+1-x) := by grind
    rw [he]
    exact hp
  · apply Int.mul_nonneg <;> omega

theorem root_cone_lower (k x r : Int) (hx : x ≤ r) (hr : r ≤ k) :
    rootDefect k r ≤ rootDefect k x := by
  have hp := Int.mul_nonneg (show 0 ≤ r-x by omega)
    (show 0 ≤ 2*k+1-x-r by omega)
  unfold rootDefect
  grind

def cubic (x : Int) : Int := x*(x-1)*(x+1)

theorem ramp_sum (n : Nat) :
    3 * sumI (fun i => (i : Int)*((i : Int)+1)) n = cubic (n : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [sumI]
    have hn : ((n+1 : Nat) : Int) = (n : Int)+1 := by omega
    rw [hn]
    unfold cubic at ih ⊢
    grind

theorem reverse_ramp_sum (k : Int) (n : Nat) :
    3 * sumI (fun i => (k-(i : Int))*(k-(i : Int)+1)) n =
      cubic (k+1) - cubic (k+1-(n : Int)) := by
  induction n with
  | zero => simp [sumI, cubic]
  | succ n ih =>
    simp only [sumI]
    have hn : ((n+1 : Nat) : Int) = (n : Int)+1 := by omega
    rw [hn]
    unfold cubic at ih ⊢
    grind

/-- Adjacent values differ by at most one. -/
def UnitStep (C : Nat → Int) : Prop :=
  ∀ i, C (i+1) ≤ C i+1 ∧ C i ≤ C (i+1)+1

theorem forward_bound (C : Nat → Int) (hs : UnitStep C) (a t : Nat) :
    C (a+t) ≤ C a + (t : Int) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := (hs (a+t)).1
    rw [show a+(t+1) = (a+t)+1 by omega]
    omega

theorem backward_bound (C : Nat → Int) (hs : UnitStep C) (a t : Nat) :
    C a ≤ C (a+t) + (t : Int) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := (hs (a+t)).2
    rw [show a+(t+1) = (a+t)+1 by omega]
    omega

/-- If a periodic unit-step integer sequence contains a zero, its
complete period pays the cubic cone cost. The period condition prevents
counting any position twice. No nonnegativity of C is needed. -/
theorem cycle_zero_cone (C : Nat → Int) (P k z : Nat)
    (hP : 2*k+1 ≤ P) (hper : ∀ i, C (i+P) = C i)
    (hs : UnitStep C) (hz : C z = 0) :
    (k : Int)*((k : Int)+1)*(2*(k : Int)+1) ≤
      3 * sumI (fun i => rootDefect (k : Int) (C i)) P := by
  let a := z+P-k
  have hac : a+k = z+P := by
    dsimp [a]
    omega
  have hzero : C (a+k) = 0 := by rw [hac, hper z, hz]
  let f := fun i : Nat => rootDefect (k : Int) (C (a+i))
  have hl : sumI (fun i => (i : Int)*((i : Int)+1)) k ≤ sumI f k := by
    apply sum_le
    intro i hi
    have h := backward_bound C hs (a+i) (k-i)
    rw [show a+i+(k-i) = a+k by omega, hzero] at h
    have hx : C (a+i) ≤ (k : Int)-(i : Int) := by omega
    have hh := root_cone_lower (k : Int) (C (a+i)) ((k : Int)-(i : Int)) hx (by omega)
    change (i : Int)*((i : Int)+1) ≤ rootDefect (k : Int) (C (a+i))
    unfold rootDefect at hh ⊢
    grind
  have hr : sumI (fun i => ((k : Int)-(i : Int))*((k : Int)-(i : Int)+1)) (k+1) ≤
      sumI (fun i => f (k+i)) (k+1) := by
    apply sum_le
    intro i hi
    have h := forward_bound C hs (a+k) i
    rw [hzero] at h
    have hx : C (a+(k+i)) ≤ (i : Int) := by
      rw [← Nat.add_assoc]
      omega
    have hh := root_cone_lower (k : Int) (C (a+(k+i))) (i : Int) hx (by omega)
    change ((k : Int)-(i : Int))*((k : Int)-(i : Int)+1) ≤
      rootDefect (k : Int) (C (a+(k+i)))
    unfold rootDefect at hh ⊢
    grind
  have hp := sum_prefix_le f (k+(k+1)) P (by omega)
    (fun i => root_nonneg (k : Int) (C (a+i)))
  rw [sum_append] at hp
  have hrot := sum_rotate (fun i => rootDefect (k : Int) (C i)) P a
    (fun i => by rw [hper i])
  change sumI f P = _ at hrot
  rw [hrot] at hp
  have hL := ramp_sum k
  have hR := reverse_ramp_sum (k : Int) (k+1)
  have hk : ((k+1 : Nat) : Int) = (k : Int)+1 := by omega
  rw [hk] at hR
  have hR' : 3 * sumI
      (fun i => ((k : Int)-(i : Int))*((k : Int)-(i : Int)+1)) (k+1) =
      cubic ((k : Int)+1) := by
    have he : (k : Int)+1-((k : Int)+1) = 0 := by omega
    rw [he] at hR
    simpa [cubic] using hR
  have hc : cubic (k : Int) + cubic ((k : Int)+1) =
      (k : Int)*((k : Int)+1)*(2*(k : Int)+1) := by
    unfold cubic
    grind
  rw [← hc]
  omega

theorem moments_identity (C : Nat → Int) (k : Int) (P : Nat) :
    sumI (fun i => rootDefect k (C i)) P =
      sumI (fun i => C i*C i) P - (2*k+1)*sumI C P +
        (P : Int)*k*(k+1) := by
  induction P with
  | zero => simp [sumI]
  | succ P ih =>
    simp only [sumI]
    have hp : ((P+1 : Nat) : Int) = (P : Int)+1 := by omega
    rw [hp]
    unfold rootDefect
    grind

/-- Complete finite integer moments exclude zero everywhere on the cycle. -/
theorem cyclic_moment_zero_free (C : Nat → Int) (P k : Nat)
    (hP : 2*k+1 ≤ P) (hper : ∀ i, C (i+P) = C i)
    (hs : UnitStep C)
    (hcert : 3*(sumI (fun i => C i*C i) P -
      (2*(k : Int)+1)*sumI C P + (P : Int)*(k : Int)*((k : Int)+1)) <
        (k : Int)*((k : Int)+1)*(2*(k : Int)+1)) :
    ∀ z, C z ≠ 0 := by
  intro z hz
  have h := cycle_zero_cone C P k z hP hper hs hz
  rw [moments_identity] at h
  omega

def bit (A : Nat → Bool) (n : Nat) : Int := if A n then 1 else 0

def window (A : Nat → Bool) : Nat → Nat → Int
  | 0, _ => 0
  | H+1, n => window A H n + bit A (n+H)

theorem bit_bounds (A : Nat → Bool) (n : Nat) : 0 ≤ bit A n ∧ bit A n ≤ 1 := by
  unfold bit
  split <;> decide

theorem window_shift (A : Nat → Bool) (H n : Nat) :
    window A H (n+1) + bit A n = window A H n + bit A (n+H) := by
  induction H with
  | zero => simp [window]
  | succ H ih =>
    simp only [window]
    rw [show n+1+H = n+(H+1) by omega]
    omega

theorem window_unit_step (A : Nat → Bool) (H : Nat) : UnitStep (window A H) := by
  intro n
  have he := window_shift A H n
  have h₁ := bit_bounds A n
  have h₂ := bit_bounds A (n+H)
  constructor <;> omega

theorem window_period (A : Nat → Bool) (P H : Nat)
    (hper : ∀ i, A (i+P) = A i) : ∀ i, window A H (i+P) = window A H i := by
  induction H with
  | zero => intro i; rfl
  | succ H ih =>
    intro i
    simp only [window, ih]
    rw [show i+P+H = i+H+P by omega]
    unfold bit
    rw [hper (i+H)]

/-- Main unconditional sliding-window moment theorem. -/
theorem sliding_moment_zero_free (A : Nat → Bool) (P H k : Nat)
    (hP : 2*k+1 ≤ P) (hper : ∀ i, A (i+P) = A i)
    (hcert : 3*(sumI (fun i => window A H i*window A H i) P -
      (2*(k : Int)+1)*sumI (window A H) P + (P : Int)*(k : Int)*((k : Int)+1)) <
        (k : Int)*((k : Int)+1)*(2*(k : Int)+1)) :
    ∀ z, window A H z ≠ 0 :=
  cyclic_moment_zero_free (window A H) P k hP
    (window_period A P H hper) (window_unit_step A H) hcert

def wheel30 (n : Nat) : Bool := n % 2 != 0 && n % 3 != 0 && n % 5 != 0

/-- New threshold 10, old threshold 6; actual moment defect 8. -/
theorem wheel30_moments :
    sumI (window wheel30 8) 30 = 64 ∧
      sumI (fun i => window wheel30 8 i*window wheel30 8 i) 30 = 148 := by
  decide +kernel

theorem wheel30_eight_zero_free : ∀ z, window wheel30 8 z ≠ 0 := by
  apply sliding_moment_zero_free wheel30 30 8 2
  · decide
  · intro i
    simp [wheel30, show (i+30)%2 = i%2 by omega,
      show (i+30)%3 = i%3 by omega, show (i+30)%5 = i%5 by omega]
  · decide +kernel

#print axioms root_cone_lower
#print axioms ramp_sum
#print axioms reverse_ramp_sum
#print axioms cycle_zero_cone
#print axioms moments_identity
#print axioms cyclic_moment_zero_free
#print axioms window_shift
#print axioms sliding_moment_zero_free
#print axioms wheel30_moments
#print axioms wheel30_eight_zero_free

end Erdos460.ConeWitness
