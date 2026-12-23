module

public import QS.Proofs.AngularHOneLocal
public import QS.Proofs.AngularHOneVBand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Signed H1 coefficients of `TransverseKernelRigidity` and the radial equation. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open Projective AngularHOne

noncomputable section

namespace Signed

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def frame : QS.AngularHOne.Frame u.R :=
  ⟨u.chart.x,u.chart.t,u.chart.a,u.chart.b,u.chart.s,u.chart.y,u.chart.c,u.chart.l⟩

def params : Profile :=
  ⟨2-(z.c.e:ℂ),u.j,u.j*(z.c.I:ℂ),(z.c.I:ℂ)^2-u.j*(z.c.j:ℂ)⟩

def J : u.R := algebraMap ℂ _ u.j
def I : u.R := u.data z.c.I
def B : u.R := u.data z.c.j
def P : u.R := u.data z.c.P

theorem J_sq : u.J^2 = -1 := by
  apply Subtype.ext
  exact u.square
theorem I_val : u.I.val = algebraMap ℝ LField z.c.I := u.data_val _
theorem B_val : u.B.val = algebraMap ℝ LField z.c.j := u.data_val _
theorem P_val : u.P.val = algebraMap ℝ LField z.c.P := u.data_val _
theorem r_val (h : Correct z) : u.frame.l.val = z.r :=
  mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
    ((mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).trans h.unit.symm)
theorem x_val : u.frame.x.val = c z*z.X := xc z
theorem t_val : (-u.J*u.frame.t).val = c z*z.T := by
  change -u.i*u.t = _
  rw [u.tc,(u.recover _).1]
theorem a_val : u.frame.a.val = c z*Projective.radial z := ac z
theorem b_val : (u.J*u.frame.b).val = c z*angular z := by
  change u.i*u.b = _
  rw [u.bc,(u.recover _).2]
theorem s_val : (u.J*u.frame.s).val = c z^2*second z := by
  change u.i*u.s = _
  rw [u.sc,(u.recover _).2]
theorem H_val (h : Path z) : (u.frame.H (u.D h)).val = c z^2*radial₂ z := u.Hval h
theorem N_val : (u.J*u.frame.N).val = c z^2*angular₂ z := by
  change u.i*u.chart.N.val = _
  rw [u.Nval,(u.recover _).2]

theorem strict (h : Path z) {n : ℕ} {v : LField} (e : Strict z (n+1) 0 v) :
    u.Bound n 0 v := by
  induction e with
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | term hv _ hj ht => exact (hv.bound u h.toCorrect (u.dalpha h)).mono (by omega) hj

theorem band (h : Path z) {v : LField} (e : Normal.Band z v) : u.Bound 2 1 v := by
  induction e with
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | term hv hi hj => exact (hv.bound u h.toCorrect (u.dalpha h)).mono hi hj

theorem move (h : Path z) :
    u.frame.proj (u.D h u.frame.x) =
    u.frame.proj ((u.frame.x-u.frame.L)*u.frame.x-2*u.frame.z u.params) := by
  let p := u.frame
  have he : u.D h p.x = (p.x-p.L)*p.x-2*p.z u.params*p.t-p.c*p.c*p.l^2 := by
    apply Subtype.ext
    change δ z (x z) = (x z-u.L)*x z-2*(u.i*(l z*c z))*u.t-c z*c z*l z^2
    rw [u.dx h]
    ring
  exact p.move (u.D h) u.params he

theorem axes (h : Path z) : u.frame.Flow (u.D h) := by
  let p := u.frame
  refine ⟨?_,Subtype.ext (u.dt h),Subtype.ext (u.db h),Subtype.ext (u.dy h),
    Subtype.ext (u.dc h),Subtype.ext (u.dl h)⟩
  exact p.velocity (u.D h) u.params (u.move h)

def qTail (z : Jet LField) :=
  let i := algebraMap ℝ LField z.c.I
  let j := algebraMap ℝ LField z.c.j
  (-j)*z.p*z.r+(i^2*z.r-Tilt.d z)*z.T+Tilt.d z*z.r/4+i-algebraMap ℝ LField z.c.P/2-z.T

theorem q_tail_mem (h : Path z) : u.Bound 1 0 (qTail z) := by
  have i := Bound.real u z.c.I
  have j := Bound.real u z.c.j
  have r := Bound.base (u.rm h.toCorrect)
  have d : u.Bound 0 0 (Tilt.d z) := (Bound.num u 2).sub (Bound.real u z.c.e)
  have a := (j.minus.mul (Bound.p u)).mul r
  have b := a.add ((((i.pow 2).mul r).sub d).mul (Bound.t u))
  have g := b.add (((d.mul r).frac 4).mono (by decide) (by decide))
  exact ((g.add (i.mono (by decide) (by decide))).sub
    (((Bound.real u z.c.P).frac 2).mono (by decide) (by decide))).sub (Bound.t u)

theorem radial (h : Path z) : u.frame.Compare (u.frame.radial (u.D h) u.params)
    (4*u.J*u.frame.l*(u.frame.b-3*u.frame.t))
    (-4*u.frame.x*(u.I^2-u.J*u.frame.t*u.B)) := by
  let m := u.q_tail_mem h
  let a := 4*(-2*u.frame.l^2+2*u.I*u.frame.l)
  let b := -4*u.frame.l*(⟨_,m.mem0⟩ : u.R)
  refine ⟨a,b,Subtype.ext ?_⟩
  have eq : (u.frame.radial (u.D h) u.params).val = c z^2*qRaw z := by
    change 8*δ z (Signed.a z) + QS.ParticularAlg.Fast.Branch.Signed.qForm
      (x z) u.t (Signed.a z) u.b (y z) (algebraMap ℂ LField (2-(z.c.e:ℂ))) = _
    rw [map_sub,map_ofNat,← QS.PressurePlace.mapR]
    exact u.q_eq h
  rw [eq]
  change _ = c z*(4*u.i*u.frame.l.val*(u.b-3*u.t)) +
    l z*y z*(-4*u.frame.x.val*(u.I.val^2-u.i*u.t*u.B.val)) +
    c z*c z*(4*(-2*u.frame.l.val^2+2*u.I.val*u.frame.l.val))+
    c z*y z*(-4*l z*(c z^1*qTail z))
  have he : qRaw z = 4*radialFirst z - 4*(l z*y z)*qLow z := by
    rw [qRaw,radialIdentity h.toCorrect,← ginv h.toCorrect]
    have hk : z.G⁻¹*z.K = y z := by rw [y,div_eq_inv_mul]
    simp only [qK,qLow,radialSecond]
    linear_combination (2*z.D z.p-6*z.X*z.p+Tilt.d z*z.X^2)*(-hk)
  rw [he,u.x_val,u.I_val,u.B_val,u.tc,u.bc,u.r_val h.toCorrect]
  have hr : l z = z.r := u.r_val h.toCorrect
  rw [hr]
  simp only [qLow,qTail,radialFirst]
  ring_nf
  rw [u.square]
  linear_combination -4*c z*z.X*algebraMap ℝ LField z.c.I^2*z.r*y z*u.cp

end Signed
end
end QS.RankTransverse.V.Fast.Angle
