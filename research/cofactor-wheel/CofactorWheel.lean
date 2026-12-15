import AcquisitionFixedPoint
namespace Erdos460.Acquisition.CofactorWheel

def Eligible (n d : Nat) : Prop :=
  0<d ∧ d<n ∧ Nat.Coprime (n-d) n

/-- Every earlier eligible occurrence of p corresponds exactly to
a positive cofactor stride. This removes the unknown owner from the test. -/
theorem earlier_cofactor_iff {n d p c : Nat}
    (hd : Eligible n d) (hp : Prime p) (hm : n-d=p*c) :
    (∃ a, Eligible n a ∧ a<d ∧ p∣n-a) ↔
    ∃ j, 0<j ∧ j*p<d ∧ Nat.Coprime (c+j) n := by
  have hpn : Nat.Coprime p n := by
    apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
    intro q hq hqp hqn
    have hpd : p∣n-d := ⟨c,hm⟩
    exact Nat.not_coprime_of_dvd_of_dvd hq.1
      (Nat.dvd_trans hqp hpd) hqn hd.2.2
  constructor
  · rintro ⟨a,ha,had,hpa⟩
    have hpd : p∣n-d := ⟨c,hm⟩
    have hg := Nat.dvd_sub hpa hpd
    have hdn := hd.2.1
    rw [show n-a-(n-d)=d-a by omega] at hg
    obtain ⟨j,hj⟩ := hg
    have hpos : 0<j := by
      by_cases he : j=0
      · simp [he] at hj; omega
      · omega
    have he : n-a=p*(c+j) := by
      rw [Nat.mul_add]
      omega
    have hc := ha.2.2
    rw [he] at hc
    refine ⟨j,hpos,?_,hc.coprime_mul_left⟩
    rw [Nat.mul_comm j p]
    have := ha.1
    omega
  · rintro ⟨j,hj,hjd,hc⟩
    let a := d-j*p
    have ha : 0<a := by dsimp [a]; omega
    have had : a<d := by
      have hmul := Nat.mul_pos hj (by have := hp.1; omega : 0<p)
      dsimp [a]; omega
    have han : a<n := by have := hd.2.1; omega
    have he : n-a=p*(c+j) := by
      rw [Nat.mul_add,Nat.mul_comm p j]
      dsimp [a]
      have := hd.2.1
      omega
    refine ⟨a,⟨ha,han,?_⟩,had,⟨c+j,he⟩⟩
    rw [he]
    exact hpn.mul_left hc

theorem wheel_first_hit {n d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : Eligible n d)
    (hw : ∀ p c, Prime p → n-d=p*c →
      ∀ j, 0<j → j*p<d → ¬Nat.Coprime (c+j) n) :
    Fresh n tau d := by
  let hs := ledger_to_schedule h
  let hg := schedule_to_greedy hs
  apply (hg d).mpr
  refine ⟨hd.2.1,?_⟩
  intro a had ha
  by_cases hz : a=0
  · simpa [hz] using hd.2.2
  · apply (coprime_iff_no_common_prime (by have := hd.2.1; omega : 0<n-d)).mpr
    intro p hp hpd hpa
    have ha0 : 0<a := by omega
    have han := ((hg a).mp ha).1
    have hca : Nat.Coprime (n-a) n := by
      simpa using ((hg a).mp ha).2 0 ha0 (greedy_zero hg (by omega))
    obtain ⟨c,hc⟩ := hpd
    obtain ⟨j,hj,hjd,hcop⟩ := (earlier_cofactor_iff hd hp hc).mp
      ⟨a,⟨ha0,han,hca⟩,had,hpa⟩
    exact hw p c hp hc j hj hjd hcop

/-- A cofactor congruent to 1 modulo a wheel kills all strides
1,...,H-1, not just parity or the first two strides. -/
theorem wheel_stride_block {n W H c j : Nat}
    (hW : W∣n) (hdiv : ∀ r, 1≤r → r≤H → r∣W)
    (hc : ∃ t, c=1+W*t) (hj : 0<j) (hjH : j<H) :
    ¬Nat.Coprime (c+j) n := by
  obtain ⟨t,ht⟩ := hc
  have hjW := hdiv (j+1) (by omega) (by omega)
  have hmul : j+1∣W*t := Nat.dvd_trans hjW (show W∣W*t from ⟨t,rfl⟩)
  have hcj : j+1∣c+j := by
    rw [ht,show 1+W*t+j=(j+1)+W*t by omega]
    exact Nat.dvd_add (Nat.dvd_refl _) hmul
  exact Nat.not_coprime_of_dvd_of_dvd (by omega) hcj (Nat.dvd_trans hjW hW)

/-- Unbounded parameter H is permitted; the only expensive requirement
is the actual cofactor congruence for primes not already rough. -/
theorem wheel_amplified_forced {n d W H : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : Eligible n d) (hW : W∣n)
    (hdiv : ∀ r, 1≤r → r≤H → r∣W)
    (hcof : ∀ p c, Prime p → n-d=p*c → p<d →
      d≤H*p ∧ ∃ t, c=1+W*t) :
    Fresh n tau d := by
  apply wheel_first_hit h hd
  intro p c hp hpc j hj hjd
  have hp0 := hp.1
  have hpd : p<d := by
    have hh := Nat.mul_le_mul_right p (show 1≤j by omega)
    simp at hh
    omega
  obtain ⟨hbound,hc⟩ := hcof p c hp hpc hpd
  have hjH : j<H := by
    by_cases he : j<H
    · exact he
    · have hh := Nat.mul_le_mul_right p (show H≤j by omega)
      omega
  exact wheel_stride_block hW hdiv hc hj hjH

def wheel : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*wheel k

theorem wheel_pos (k : Nat) : 0<wheel k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [wheel]
    exact Nat.mul_pos (by omega) ih

theorem dvd_wheel {r k : Nat} (hr : 1≤r) (hk : r≤k) : r∣wheel k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wheel]
    by_cases he : r=k+1
    · subst r
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem prime_above (B : Nat) : ∃ p, Prime p ∧ B<p := by
  obtain ⟨p,hp,hpd⟩ := prime_factor (show 1<wheel B+1 by have := wheel_pos B; omega)
  refine ⟨p,hp,?_⟩
  by_cases he : B<p
  · exact he
  · have h := dvd_wheel (show 1≤p by have := hp.1; omega) (show p≤B by omega)
    have hh := Nat.dvd_sub hpd h
    rw [show wheel B+1-wheel B=1 by omega,Nat.dvd_one] at hh
    have := hp.1
    omega

private theorem different_primes_coprime {p q : Nat}
    (hp : Prime p) (hq : Prime q) (hne : p≠q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega : 0<p)).mpr
  intro r hr hrp hrq
  rcases hp.2 r hrp with he|he
  · have := hr.1
    omega
  · rcases hq.2 r hrq with he'|he'
    · have := hr.1
      omega
    · exact hne (he.symm.trans he')

/-- No fixed-factor roughness threshold captures all wheel-forced
marks. The construction uses only factorials and elementary primes,
not Dirichlet or an assumed prime in an arithmetic progression. -/
theorem unbounded_amplification (K N : Nat) :
    ∃ n d p, N≤n ∧ (∀ r, 1≤r → r≤K+2 → r∣n) ∧
      Eligible n d ∧ Prime p ∧ p∣n-d ∧ p<n-d ∧ K*p<d ∧
      (∀ tau, Ledger n tau → Fresh n tau d) := by
  let H := K+2
  let W := wheel H
  have hW : 0<W := wheel_pos H
  obtain ⟨p,hp,hbig⟩ := prime_above (W+N+H)
  have hpW : W<p := by omega
  have hp0 : 0<p := by have := hp.1; omega
  let s := W-(H*p)%W
  have hs : 0<s ∧ s≤W := by
    have hm := Nat.mod_lt (H*p) hW
    dsimp [s]
    omega
  let d := (K+1)*p+s
  have hd0 : 0<d := by dsimp [d]; omega
  have hdp : p≤d := by
    have hh := Nat.mul_le_mul_right p (show 1≤K+1 by omega)
    simp at hh
    dsimp [d]; omega
  have hdlt : d<H*p := by
    have he : H*p=(K+1)*p+p := by
      dsimp [H]
      simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul]
      omega
    dsimp [d]
    omega
  have hK : K*p<d := by
    have he : (K+1)*p=K*p+p := by rw [Nat.add_mul]; simp
    dsimp [d]
    omega
  let c := 1+W*wheel d
  let n := p*c+d
  have hc0 : 0<c := by dsimp [c]; omega
  have hmark : n-d=p*c := by dsimp [n]; omega
  have hdn : d<n := by
    have := Nat.mul_pos hp0 hc0
    dsimp [n]; omega
  have hN : N≤n := by dsimp [n]; omega
  have hHp : W∣H*p+s := by
    have hm := Nat.mod_add_div (H*p) W
    have hr := Nat.mod_lt (H*p) hW
    refine ⟨(H*p)/W+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    dsimp [s]
    omega
  have hnW : W∣n := by
    have he : n = (H*p+s)+W*(p*wheel d) := by
      change p*(1+W*wheel d)+d = (H*p+s)+W*(p*wheel d)
      rw [Nat.mul_add,Nat.mul_one]
      have hh : p*(W*wheel d) = W*(p*wheel d) := by
        rw [←Nat.mul_assoc,Nat.mul_comm p W,Nat.mul_assoc]
      rw [hh]
      have hD : d=(K+1)*p+s := rfl
      have hH : H*p=(K+1)*p+p := by
        dsimp [H]
        simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul]
        omega
      omega
    rw [he]
    exact Nat.dvd_add hHp (Nat.dvd_mul_right _ _)
  have hsmall {q : Nat} (hq : Prime q) (hqd : q≤d) : ¬q∣c := by
    intro h
    have hw := dvd_wheel (show 1≤q by have := hq.1; omega) hqd
    have hwd : q∣W*wheel d := Nat.dvd_trans hw (Nat.dvd_mul_left _ _)
    have hh := Nat.dvd_sub h hwd
    have he : c-W*wheel d=1 := by dsimp [c]; omega
    rw [he,Nat.dvd_one] at hh
    have := hq.1
    omega
  have hpnot : ¬p∣d := by
    intro h
    have hp' : p∣(K+1)*p := Nat.dvd_mul_left _ _
    have hh := Nat.dvd_sub h hp'
    have he : d-(K+1)*p=s := by dsimp [d]; omega
    rw [he] at hh
    have := Nat.le_of_dvd hs.1 hh
    omega
  have hel : Eligible n d := by
    refine ⟨hd0,hdn,?_⟩
    apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
    intro q hq hqm hqn
    have hqd := Nat.dvd_sub hqn hqm
    rw [show n-(n-d)=d by omega] at hqd
    have hqle := Nat.le_of_dvd hd0 hqd
    by_cases he : q=p
    · exact hpnot (he ▸ hqd)
    · have hqc := (different_primes_coprime hq hp he).dvd_of_dvd_mul_left
        (show q∣p*c from hmark ▸ hqm)
      exact hsmall hq hqle hqc
  have hproper : p<n-d := by
    have hc1 : 1<c := by
      have hh := Nat.mul_pos hW (wheel_pos d)
      dsimp [c]; omega
    rw [hmark]
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hc1 hp0
  refine ⟨n,d,p,hN,fun r hr hrl => Nat.dvd_trans (dvd_wheel hr hrl) hnW,
    hel,hp,⟨c,hmark⟩,hproper,hK,?_⟩
  intro tau ht
  apply wheel_amplified_forced ht hel hnW (fun r hr hrl => dvd_wheel hr hrl)
  intro q z hq hz hlt
  have hqp : q=p := by
    by_cases he : q=p
    · exact he
    · have hqd : q∣p*c := by rw [←hmark,hz]; exact Nat.dvd_mul_right _ _
      exact False.elim (hsmall hq (by omega)
        ((different_primes_coprime hq hp he).dvd_of_dvd_mul_left hqd))
  subst q
  have hcz : z=c := by
    have hh : p*z=p*c := hz.symm.trans hmark
    exact Nat.eq_of_mul_eq_mul_left hp0 hh
  subst z
  exact ⟨by omega,wheel d,rfl⟩

/-- Wheel-compatible small factors must lie in one residue class.
This is a necessary sieve constraint on amplified candidates. -/
theorem cofactor_residue_sync {W p q c z : Nat}
    (hc : ∃ t, c=1+W*t) (hz : ∃ t, z=1+W*t)
    (he : p*c=q*z) : p%W=q%W := by
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hz
  have hmod (a b : Nat) : (a*(1+W*b))%W=a%W := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm a W,Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left a W (a*b)
  exact (hmod p u).symm.trans ((congrArg (fun a => a%W) he).trans (hmod q v))

theorem cofactor_unique_below_wheel {W p q c z : Nat}
    (hp : p<W) (hq : q<W)
    (hc : ∃ t, c=1+W*t) (hz : ∃ t, z=1+W*t)
    (he : p*c=q*z) : p=q := by
  have hh := cofactor_residue_sync hc hz he
  rwa [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] at hh

#print axioms cofactor_residue_sync
#print axioms cofactor_unique_below_wheel
#print axioms unbounded_amplification
#print axioms earlier_cofactor_iff
#print axioms wheel_first_hit
#print axioms wheel_stride_block
#print axioms wheel_amplified_forced
end Erdos460.Acquisition.CofactorWheel

