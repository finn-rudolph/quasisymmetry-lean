module

public import QS.Proofs.TransverseGradingCurve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normalize the square root to have constant term one. The resulting
Z has K Z² = −4 and Δ Z = Z. The angular coordinate is Z T. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch

noncomputable section

namespace Site

variable {F : Type} [Field F] [Algebra ℝ F] [Algebra ℂ F]
  {B : Subalgebra ℂ F} {z : Jet F} (w : Site z B)

def η : B := algebraMap ℂ B (w.χ w.r)⁻¹ * w.r
def Z : B := w.η*w.C
def XX : B := w.η*w.X
def speed : B := w.η-w.XX
def U : B := -(w.η*w.T)

theorem at_zero {a : B} (h : Van w.m 1 a.val) : w.χ a = 0 := by
  exact (show a ∈ w.m by simpa only [pow_one] using h.ideal)

theorem norm : (-4:ℂ)*w.χ w.r^2 = 1 := by
  have e : (w.Y-4)*(1+w.T^2)*w.r^2 = 1 := by
    apply Subtype.ext
    change (y z-4)*(1+(-t z)^2)*w.r.val^2 = 1
    rw [neg_sq,w.r_norm]
  have f := congrArg w.χ e
  rw [map_mul,map_mul,map_add,map_sub,map_ofNat,map_one,map_pow,map_pow,
    w.at_zero (a := w.Y) w.vy,w.at_zero (a := w.T) w.vt.neg,zero_sub,
    zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero,mul_one] at f
  exact f

theorem unit : w.χ w.η = 1 := by
  have hn := right_ne_zero_of_mul_eq_one w.norm
  rw [η,map_mul,w.χ.commutes]
  exact inv_mul_cancel₀ (fun e => hn (by rw [e]; norm_num))

theorem centers : w.χ w.XX = 0 ∧ w.χ w.speed = 1 ∧ w.χ w.U = 0 := by
  simp only [speed,XX,U,map_sub,map_neg,map_mul,w.unit,w.at_zero (a := w.X) w.vx,
    w.at_zero (a := w.T) w.vt.neg,one_mul,sub_zero,neg_zero,and_self]

theorem X_val : w.Z.val*z.X = w.XX.val := by
  change w.η.val*z.p⁻¹*z.X = w.η.val*(z.X/z.p)
  rw [div_eq_mul_inv,mul_assoc,mul_comm z.p⁻¹]

theorem p_val : w.Z.val*z.p = (w.XX+w.speed).val := by
  rw [speed,add_sub_cancel]
  change w.η.val*z.p⁻¹*z.p = w.η.val
  rw [mul_assoc,inv_mul_cancel₀ w.pn,mul_one]

theorem T_val : w.Z.val*z.T = w.U.val := by
  change w.η.val*z.p⁻¹*z.T = -(w.η.val* -(z.T/z.p))
  rw [mul_neg,neg_neg,div_eq_mul_inv,mul_assoc,mul_comm z.p⁻¹]

variable [CharZero F] (h : Correct z)
include h

theorem square : z.K*w.Z.val^2 = -4 := by
  have e : (w.χ w.r)⁻¹^2 = -4 := by
    rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_left w.norm).symm
  change z.K*(algebraMap ℂ F (w.χ w.r)⁻¹ * w.r.val * z.p⁻¹)^2 = -4
  rw [mul_pow,mul_pow,← map_pow,e,map_neg,map_ofNat,inv_pow]
  calc
    _ = -4*(z.K*w.r.val^2)*(z.p^2)⁻¹ := by ring
    _ = _ := by rw [w.r_square h,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ w.pn),mul_one]

theorem nz : w.Z.val ≠ 0 := by
  have e : z.K*w.Z.val^2 ≠ 0 := by rw [w.square h]; norm_num
  exact fun eq => e (by rw [eq]; norm_num)

theorem eigen (changeK : z.D z.K ≠ 0) : w.D h w.Z = w.Z := by
  have d := congrArg z.D (w.square h)
  rw [h.der.mul,h.der.sq,h.dK,h.der.neg,h.der.ofNat,neg_zero] at d
  rw [h.dK] at changeK
  apply Subtype.ext
  change -z.D w.Z.val/(z.p-z.X) = w.Z.val
  rw [div_eq_iff (right_ne_zero_of_mul changeK)]
  apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul changeK) (w.nz h))
  linear_combination -d

end Site

namespace Curve

variable [CharZero LField] {z : Jet LField} {B : Subalgebra ℂ LField}
  {w : Site z B} {h : Path z} (q : Curve w h) (hs : Two B)

theorem killed : (q.sectionMap hs).φ w.Z = 0 := by
  have e : (q.sectionMap hs).φ w.C = 0 := by
    apply PowerSeries.ext
    intro i
    rw [map_zero]
    exact (q.read w.C i).trans (by rw [q.kill,HahnSeries.coeff_zero])
  rw [Site.Z,map_mul,e,mul_zero]

omit [CharZero LField] in
private theorem lead {n : ℕ} (a b : PowerSeries ℂ)
    (low : ∀ i < n, PowerSeries.coeff i b = 0) :
    PowerSeries.coeff n (a*b) = PowerSeries.coeff 0 a * PowerSeries.coeff n b := by
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n) (by simp)]
  rintro ⟨i,j⟩ hij ne
  simp only [Finset.HasAntidiagonal.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hij ne
  change i+j = n at hij
  change PowerSeries.coeff i a * PowerSeries.coeff j b = 0
  rw [low j (by omega),mul_zero]

theorem angular :
    PowerSeries.coeff (q.sectionMap hs).n ((q.sectionMap hs).φ w.U) ≠ 0 := by
  let f := psOf q.φ q.regular
  have low (i : ℕ) (hi : i < q.n.toNat) : PowerSeries.coeff i (f w.T) = 0 :=
    (q.read _ _).trans (q.low _ (by omega))
  change PowerSeries.coeff q.n.toNat (f w.U) ≠ 0
  erw [Site.U,map_neg f,map_mul,map_neg,lead _ _ low]
  unfold f
  rw [q.read,q.read,Nat.cast_zero,q.center,w.unit,q.order,one_mul]
  exact neg_ne_zero.mpr q.move

end Curve
end
end QS.RankTransverse.V.Fast.Grading
