module

public import QS.Proofs.TransverseCenterJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The auxiliary pole term is regular by the corrected pressure
equation. No assumption on its multiplier is required. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def W (z : Jet LField) := z.K*M.pi z*(x z)^3*c z*y z

theorem pi_mem : M.pi z ∈ u.R :=
  sub_mem (mul_mem (mul_mem (ofNat_mem _ _) (u.scalar _)) (u.scalar _))
    (mul_mem (ofNat_mem _ _) (u.scalar _))

theorem dpi (h : Path z) : δ z (M.pi z) = 0 := by
  rw [act h,M.pi,h.der.sub,h.der.mul,h.der.mul,h.der.mul,
    h.der.const,h.der.const,h.der.const,h.der.ofNat,h.der.ofNat]
  ring

def correction {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A) (D : Derivation ℂ A A)
    (e k r : A) :=
  let t := w.t
  let f := M.shift e w.x 1 (-(t^2)) w.rate (t*(w.b-w.a*t)) (w.H D-t*w.N)
  let v := w.x^2*(9*e^2-15*e-36*k+12)+w.x*(18*e-24)+72*r*w.c^2
  f + v*(w.y*(1-t^2))

theorem correction_axis {A : Type} [CommRing A] [Algebra ℂ A] (w : Chart A)
    (D : Derivation ℂ A A) (e k r : A) : w.AxisIdeal (correction w D e k r) := by
  apply Chart.axis_iff.mpr
  simp [correction,M.shift,w.px,w.pc]

def shift (h : Path z) := correction u.chart (u.D h)
  (u.data z.c.e) (u.data (z.c.higher 2 2)) (u.data (z.c.higher 4 0))

theorem kscale (h : Path z) : z.K*c z^2 = y z*(1-u.t^2) := by
  rw [u.norm h.toCorrect,l,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit),one_mul]

theorem shift_val (h : Path z) :
    (u.shift h).val = c z^4*M.cross z +
      (z.K*c z^4*M.two z z.X z.p 1 - 36*y z*(1-u.t^2)) := by
  change (u.offset h).val + ((x z)^2*(9*(u.data z.c.e).val^2-15*(u.data z.c.e).val-
    36*(u.data (z.c.higher 2 2)).val+12) + x z*(18*(u.data z.c.e).val-24)+
    72*(u.data (z.c.higher 4 0)).val*c z^2)*(y z*(1-u.t^2)) = _
  have e : c z^2*M.two z z.X z.p 1 = M.two z (x z) 1 (c z) := by
    rw [xc,show c z^2*M.two z z.X z.p 1 = M.two z (c z*z.X) (c z*z.p) (c z) by
      unfold M.two; ring,u.cp]
  rw [u.offset_val h,u.data_val,u.data_val,u.data_val,
    show z.K*c z^4*M.two z z.X z.p 1 = z.K*c z^2*(c z^2*M.two z z.X z.p 1) by ring,
    e,u.kscale h,M.two]
  ring

theorem remainder (h : Path z) :
    (u.chart.remainder (u.D h)).val =
      c z^4*M.six z + y z*(36*y z*(1-u.t^2)+c z^4*M.four z) := by
  rw [Chart.remainder,Subalgebra.coe_add,Subalgebra.coe_mul,u.six_val h,u.four_val h]; rfl

theorem bands (h : Path z) :
    u.Small (W z+(u.chart.remainder (u.D h)).val+(u.shift h).val*y z) := by
  have low := u.lower h (M.lower h.toCorrect)
  have small := (M.five_low z).small u h.toCorrect (u.dalpha h)
  rw [pow_zero,mul_one] at small
  have cancel : z.G*z.r*y z = 1 := by
    rw [y,show z.G*z.r*(z.K/z.G) = z.K*z.r*(z.G/z.G) by ring,h.unit,div_self h.spin,one_mul]
  rw [h.M,mul_zero] at low
  obtain ⟨a,b,hsmall⟩ := small.add (low.mul (show y z ∈ u.R from u.chart.y.2))
  refine ⟨-a,-b,?_⟩
  rw [W,u.remainder h,u.shift_val h,xc]
  simp only [Subalgebra.coe_neg]
  linear_combination -(c z^4*(M.six z+M.five z))*cancel - hsmall

theorem pole (h : Path z) : u.Null (W z + (u.chart.remainder (u.D h)).val) := by
  have k : u.Null (u.shift h).val := ⟨_,rfl,correction_axis _ _ _ _ _⟩
  simpa only [add_sub_cancel_right] using
    (Null.small (u.bands h)).sub (k.mul (show y z ∈ u.R from u.chart.y.2))

theorem dW (h : Path z) : δ z (W z) =
    (4-2*a z-4*u.L-x z)*W z +
    x z^2*(3*M.pi z*c z^2*y z*(2*(-u.i*u.t)-l z*c z)) := by
  have hk : δ z z.K = 2*z.K*(1-x z) := by
    rw [act h,h.dK,div_eq_mul_inv,x,div_eq_mul_inv]
    have hn := mul_inv_cancel₀ u.pn
    linear_combination 2*z.K*hn
  have hl : z.K*l z = 1 := mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
  have cube : δ z (x z^3) = 3*x z^2*δ z (x z) := by
    rw [pow_succ,pow_two]
    simp only [(δ z).leibniz,smul_eq_mul]; ring
  rw [W,(δ z).leibniz,(δ z).leibniz,(δ z).leibniz,(δ z).leibniz,
    cube,hk,dpi h,u.dx h,u.dc h,u.dy h]
  simp only [smul_eq_mul]
  linear_combination (3*x z^2*M.pi z*c z^2*y z*(2*(-u.i*u.t)-l z*c z))*hl

theorem third (h : Path z) : u.chart.Third (u.D h) := by
  have r := u.pole h
  have mem : W z ∈ u.R := by
    simpa only [add_sub_cancel_right] using sub_mem r.mem (u.chart.remainder (u.D h)).2
  let v : u.R := ⟨_,mem⟩
  apply (u.rules h).third v (Null.proj r)
  apply Null.proj
  change u.Null (δ z (W z) - (4-2*a z-4*u.L)*W z)
  have m : 3*M.pi z*c z^2*y z*(2*(-u.i*u.t)-l z*c z) ∈ u.R := by
    have hi : u.i ∈ u.R := u.R.algebraMap_mem _
    exact mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ _) u.pi_mem) (pow_mem u.cm 2))
      u.chart.y.2) (sub_mem (mul_mem (ofNat_mem _ _) (mul_mem (neg_mem hi) u.chart.t.2))
      (mul_mem u.lm u.cm))
  have X : u.Null (x z) := ⟨_,rfl,Chart.AxisIdeal.x u.chart⟩
  convert ((X.pow (by decide : 0 < 2)).mul m).sub (X.mul mem) using 1
  rw [u.dW h]; ring

end
end QS.RankTransverse.V.Fast.Angle.Signed
