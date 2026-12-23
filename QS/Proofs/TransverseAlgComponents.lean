module

public import QS.Proofs.TransverseAlgTilt
import QS.Proofs.TransverseInvCorrect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Independent tilt is impossible when both components are algebraic. Use the real Taylor lift
only after extracting the squared speed. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {z : Jet F} {J : F}

theorem euler_zero (h : Flow z) (hk : z.D z.K ≠ 0) {a : F}
    (ha : z.euler a = 0) : z.D a = 0 :=
  (div_eq_zero_iff.mp ha).resolve_right fun e => hk (by rw [h.dK,e,mul_zero])

theorem quadratic_r (h : Flow z) (hk : z.D z.K ≠ 0)
    {a b c : F} (ha : z.D a = 0) (hb : z.D b = 0) (hc : z.D c = 0)
    (q : a*z.r^2+b*z.r+c = 0) : a = 0 := by
  have nr : z.D z.r ≠ 0 := by
    intro e
    have l := congrArg z.D h.unit
    rw [h.der.mul,h.der.one,e,mul_zero,add_zero] at l
    exact (mul_ne_zero hk (right_ne_zero_of_mul_eq_one h.unit)) l
  have t := congrArg z.D q
  simp only [h.der.add,h.der.mul,h.der.sq,ha,hb,hc,h.der.zero] at t
  have eq : 2*a*z.r+b = 0 := (mul_eq_zero.mp (show (2*a*z.r+b)*z.D z.r = 0 by
    linear_combination t)).resolve_right nr
  have u := congrArg z.D eq
  simp only [h.der.mul,h.der.add,h.der.ofNat,ha,hb,h.der.zero] at u
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (show 2*a*z.D z.r = 0 by
    linear_combination u)).resolve_right nr)).resolve_left two_ne_zero

set_option maxHeartbeats 700000 in -- specialize Q and group all terms by X and r
theorem fixed_components (h : Correct z) (hk : z.D z.K ≠ 0)
    (hp : z.p ∈ coeff z J) (ht : z.T ∈ coeff z J)
    (hx : Transcendental (coeff z J) z.X)
    (dp : z.D z.p = 0) (dt : z.D z.T = 0)
    (he : (algebraMap ℝ F z.c.e - 2)*z.K/12 = 0) : False := by
  let A := coeff z J
  let i := algebraMap ℝ F z.c.I
  let j := algebraMap ℝ F z.c.j
  let e := algebraMap ℝ F z.c.e
  let P := algebraMap ℝ F z.c.P
  let a := -6*z.K*z.p + 4*i^2*z.p + 4*j*z.T - 4*z.p*z.G
  let b := 4*i^2*z.T - 8*i*z.G - e - 4*j*z.p - 12*z.T*z.G + 2
  let c := 4*i - 2*P + 4*e*z.T - 12*z.T
  have q : z.X*a + (8*z.G*z.r^2+b*z.r+c) = 0 := by
    have t := h.Q
    unfold Jet.Q at t
    simp only [dp,dt,h.der.zero] at t
    unfold a b c i j e P Jet.G
    linear_combination 3*t + 12*z.X^2*he
  have hG : z.G ∈ A := A.add_mem (pow_mem hp _) (pow_mem ht _)
  have hK : z.K ∈ A := coeffK
  have hr : z.r ∈ A := coeffr h.toFlow
  have hi : i ∈ A := A.algebraMap_mem _
  have hj : j ∈ A := A.algebraMap_mem _
  have he' : e ∈ A := A.algebraMap_mem _
  have hP : P ∈ A := A.algebraMap_mem _
  have h₁ : a ∈ A := by
    unfold a
    repeat' first | assumption | apply A.add_mem | apply A.sub_mem | apply A.mul_mem |
      apply A.neg_mem | apply pow_mem | apply ofNat_mem
  have h₀ : 8*z.G*z.r^2+b*z.r+c ∈ A := by
    unfold b c
    repeat' first | assumption | apply A.add_mem | apply A.sub_mem | apply A.mul_mem |
      apply A.neg_mem | apply pow_mem | apply ofNat_mem
  have qa := ((Head.tilt.mul (Head.const (σ := A.toSubalgebra.val) h₁)).rightZero (Head.const (σ := A.toSubalgebra.val) h₀).up).vanishes hx q
  rw [one_mul] at qa
  change a = 0 at qa
  rw [qa,mul_zero,zero_add] at q
  have dg : z.D z.G = 0 := by simp only [Jet.G,h.der.add,h.der.sq,dp,dt]; ring
  have z₀ := quadratic_r h.toFlow hk (a := 8*z.G) (b := b) (c := c)
    (by rw [h.der.mul,h.der.ofNat,dg]; ring)
    (by simp only [b,i,j,e,h.der.add,h.der.sub,h.der.mul,h.der.sq,h.der.ofNat,h.der.const,dp,dt,dg]; ring)
    (by simp only [c,i,P,e,h.der.add,h.der.sub,h.der.mul,h.der.ofNat,h.der.const,dt]; ring) q
  exact mul_ne_zero (by norm_num) h.spin z₀

variable [CharZero LField]

theorem real_speed {w : Jet (PowerSeries ℝ)} (hw : Germ w)
    (he : square (complexJet w).euler (complexJet w).p (complexJet w).T = 0) :
    (complexJet w).euler (complexJet w).p = 0 ∧ (complexJet w).euler (complexJet w).T = 0 := by
  have m := maps_complex hw.diff
  by_cases hx : (complexJet w).p - (complexJet w).X = 0
  · simp [Jet.euler,hx]
  have q : ((complexJet w).D (complexJet w).p)^2 + ((complexJet w).D (complexJet w).T)^2 = 0 := by
    simp only [square,Jet.euler,div_pow,← add_div] at he
    exact (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hx)
  rw [← m.p,← m.T,← m.D,← m.D] at q
  have p := not_not.mp (mt QS.TaylorField.realToLaurent_sq_add_sq_ne_zero (not_not.mpr q))
  simp only [Jet.euler,← m.p,← m.T,← m.D,← m.X,p.1,p.2,map_zero,zero_div,and_self]

theorem of_components {w : Jet (PowerSeries ℝ)} (hw : Germ w)
    (hk : (complexJet w).D (complexJet w).K ≠ 0) {J : LField} (hj : J^2 = -1)
    (hp : IsAlgebraic ((complexJet w).base J) (complexJet w).p)
    (ht : IsAlgebraic ((complexJet w).base J) (complexJet w).T) :
    IsAlgebraic ((complexJet w).base J) (complexJet w).X := by
  by_contra hx
  have h := hw.correct
  have a := top h hk hj (mem.mpr hp) (mem.mpr ht) (free hx)
  obtain ⟨eg,_,es⟩ := a.project h.euler h.spin
  obtain ⟨ep,et⟩ := real_speed hw es
  have p := euler_zero h.toFlow hk ep
  have t := euler_zero h.toFlow hk et
  refine fixed_components h hk (mem.mpr hp) (mem.mpr ht) (free hx) p t ?_
  simp only [Jet.G,h.euler.add,h.euler.sq,ep,et,mul_zero,add_zero] at eg
  exact (mul_eq_zero.mp eg.symm).resolve_left two_ne_zero

end Tilt

end

end QS.RankTransverse.V
