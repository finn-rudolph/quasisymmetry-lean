module

public import QS.Proofs.TransverseCenterWeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Principal parts of Q and C for `TransverseKernelRigidity` at c = ℓ = 0. Keep the
terms divisible by K before applying the two weight bounds. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

open Projective

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def Negligible (n k : ℕ) (v : LField) := u.Small (c z^n*l z^k*v)

theorem ginv (h : Correct z) : z.G⁻¹ = l z * y z := by
  rw [l,y,← mul_div_assoc,inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one h.unit),one_div]

/-- A remainder of lower bidegree after removing a multiple of G. -/
theorem leading (h : Correct z) {n : ℕ} {v w : LField}
    (tail : u.Negligible n 1 (z.G*(v-w))) (other : u.Negligible n 0 w) :
    u.Small (c z^n*v) := by
  unfold Negligible at *
  rw [pow_one] at tail
  rw [pow_zero,mul_one] at other
  have H := tail.scale (show y z ∈ u.R from u.chart.y.2)
  rw [show y z*(c z^n*l z*(z.G*(v-w))) = c z^n*v-c z^n*w by
    rw [show y z*(c z^n*l z*(z.G*(v-w))) = (l z*y z)*(z.G*(c z^n*(v-w))) by ring,
      ← ginv h,inv_mul_cancel_left₀ h.spin,mul_sub]] at H
  simpa only [sub_add_cancel] using H.add other

def qK (z : Jet LField) := 2*z.D z.p-6*z.X*z.p+Tilt.d z*z.X^2
def qRaw (z : Jet LField) := 4*radialError z + y z*qK z

def qLow (z : Jet LField) :=
  let i := algebraMap ℝ LField z.c.I
  let j := algebraMap ℝ LField z.c.j
  z.X*z.p*i^2+j*z.X*z.T-j*z.p*z.r+(i^2*z.r-Tilt.d z)*z.T+
    Tilt.d z*z.r/4+i-algebraMap ℝ LField z.c.P/2-z.T

theorem q_low (h : Correct z) : u.Bound 2 0 (qLow z) := by
  have i := Bound.real u z.c.I
  have j := Bound.real u z.c.j
  have r := Bound.base (u.rm h)
  have d : u.Bound 0 0 (Tilt.d z) := (Bound.num u 2).sub (Bound.real u z.c.e)
  have X := Bound.tilt u
  have p := Bound.p u
  have T := Bound.t u
  have a := (X.mul p).mul (i.pow 2)
  have b := a.add ((j.mul X).mul T)
  have e := b.sub (((j.mul p).mul r).mono (by decide) (by decide))
  have g := e.add (((((i.pow 2).mul r).sub d).mul T).mono (by decide) (by decide))
  have k := g.add (((d.mul r).frac 4).mono (by decide) (by decide))
  have l := k.add (i.mono (by decide) (by decide))
  exact (l.sub (((Bound.real u z.c.P).frac 2).mono (by decide) (by decide))).sub
    (T.mono (by decide) (by decide))

theorem q_first (h : Correct z) : u.Bound 1 0 (radialFirst z) := by
  have r := Bound.base (u.rm h)
  have t := (r.mul (Bound.beta u)).add (((Bound.num u 3).mul r).mul (Bound.t u))
  have a := t.sub (((Bound.num u 2).mul (r.pow 2)).mono (by decide) (by decide))
  exact a.add ((((Bound.num u 2).mul (Bound.real u z.c.I)).mul r).mono (by decide) (by decide))

theorem q (h : Correct z) : u.Small (c z^2*qRaw z) := by
  apply u.leading h (w := 4*radialFirst z)
  · have eq : z.G*(qRaw z-4*radialFirst z) = -(4*qLow z) := by
      rw [qRaw,radialIdentity h,y,
        show z.G*(4*(radialFirst z-z.G⁻¹*radialSecond z)+z.K/z.G*qK z-4*radialFirst z) =
          z.K*qK z-4*radialSecond z by field_simp [h.spin]; ring]
      simp only [qK,qLow,radialSecond]
      ring
    rw [eq]
    exact ((Bound.num u 4).mul (u.q_low h)).minus.drop (by decide) (by decide) (by decide)
  exact ((Bound.num u 4).mul (u.q_first h)).drop (by decide) (by decide) (by decide)

def sRaw (z : Jet LField) := sTop z - y z*sK z
end
end QS.RankTransverse.V.Fast.Angle.Signed
