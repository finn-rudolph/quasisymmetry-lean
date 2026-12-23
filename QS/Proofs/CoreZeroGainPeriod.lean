module

public import QS.Proofs.CoreZeroPoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Period estimates for the two real coefficients of the transverse jet.
The period measure is unnormalized. In the skew estimate *both* coefficients
of the scalar equation are allowed to vanish. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set MeasureTheory
noncomputable section

abbrev time := Icc (0 : ℝ) period
abbrev Wave := ℝ → ℝ

def total (f : Wave) := ∫ t in (0 : ℝ)..period, f t
def length (f : Wave) := Real.sqrt (energy f)

structure Loop (f g : Wave) : Prop where
  cont : ContinuousOn g time
  vel : ∀ t ∈ time, HasDerivAt f (g t) t
  close : f period = f 0

variable {f g h : Wave}

theorem int (c : ContinuousOn f time) : IntervalIntegrable f volume 0 period :=
  c.intervalIntegrable_of_Icc period_pos.le

theorem per : 1 ≤ period := by unfold period; linarith [Real.two_le_pi]

theorem pos (f : Wave) : 0 ≤ length f := Real.sqrt_nonneg _

theorem square (f : Wave) : length f ^ 2 = energy f :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg_of_forall period_pos.le fun _ => sq_nonneg _)

theorem total_sub (cf : ContinuousOn f time) (cg : ContinuousOn g time) :
    total (fun t => f t - g t) = total f - total g :=
  intervalIntegral.integral_sub (int cf) (int cg)

theorem total_scale (a : ℝ) (f : Wave) : total (fun t => a * f t) = a * total f :=
  intervalIntegral.integral_const_mul _ _

theorem total_const (a : ℝ) : total (fun _ => a) = period * a := by
  simp only [total, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem total_mono (cf : ContinuousOn f time) (cg : ContinuousOn g time)
    (e : ∀ t ∈ time, f t ≤ g t) : total f ≤ total g :=
  intervalIntegral.integral_mono_on period_pos.le (int cf) (int cg) e

theorem abs_total_le (f : Wave) : |total f| ≤ total (fun x => |f x|) := by
  simpa only [total,Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) period_pos.le

theorem total_sq (cf : ContinuousOn f time) : total f ^ 2 ≤ period * length f ^ 2 := by
  let m := total f / period
  have hc : ContinuousOn (fun t => 2*m*f t) time := continuousOn_const.mul cf
  have h := total_mono (hc.sub (continuousOn_const (c := m^2))) (cf.pow 2)
    (fun t _ => show 2*m*f t - m^2 ≤ f t^2 by nlinarith [sq_nonneg (f t-m)])
  erw [total_sub hc continuousOn_const,total_scale,total_const] at h
  change 2*m*total f - period*m^2 ≤ energy f at h
  rw [square]
  have p := period_pos
  unfold m at h
  field_simp at h
  linarith

theorem abs_length (f : Wave) : length (fun t => |f t|) = length f := by
  simp only [length,energy,sq_abs]

theorem scale (a : ℝ) (f : Wave) : length (fun t => a * f t) = |a| * length f := by
  simp only [length,energy,mul_pow,intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

theorem mono (cf : ContinuousOn f time) (cg : ContinuousOn g time)
    (e : ∀ t ∈ time, |f t| ≤ g t) : length f ≤ length g := by
  apply Real.sqrt_le_sqrt
  exact total_mono (cf.pow 2) (cg.pow 2) fun t ht =>
    (sq_abs (f t)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (e t ht) 2)

theorem add_bound (cf : ContinuousOn f time) (cg : ContinuousOn g time) :
    length (fun t => f t + g t) ≤ 2 * (length f + length g) := by
  have c : ContinuousOn (fun t => f t + g t) time := cf.add cg
  have a : ContinuousOn (fun t => 2 * f t^2) time := continuousOn_const.mul (cf.pow 2)
  have b : ContinuousOn (fun t => 2 * g t^2) time := continuousOn_const.mul (cg.pow 2)
  have m := total_mono (c.pow 2) (a.add b) (fun t _ =>
    show (f t+g t)^2 ≤ 2*f t^2 + 2*g t^2 by nlinarith [sq_nonneg (f t-g t)])
  change _ ≤ ∫ t in (0 : ℝ)..period, 2*f t^2+2*g t^2 at m
  rw [intervalIntegral.integral_add (int a) (int b),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at m
  have pf := pos f
  have pg := pos g
  apply le_of_sq_le_sq _ (by positivity)
  rw [square]
  change energy _ ≤ 2*energy f+2*energy g at m
  rw [← square f,← square g] at m
  nlinarith [mul_nonneg pf pg]

namespace Loop

variable (p : Loop f g)

theorem base (p : Loop f g) : ContinuousOn f time :=
  fun t ht => (p.vel t ht).continuousAt.continuousWithinAt

theorem zero (p : Loop f g) : total g = 0 := by
  unfold total
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) _ (int p.cont),p.close,sub_self]
  rw [uIcc_of_le period_pos.le]; exact p.vel

theorem cross (p : Loop f g) : total (fun t => f t * g t) = 0 := by
  have h : Loop (fun t => f t*f t) (fun t => 2*(f t*g t)) := by
    refine ⟨continuousOn_const.mul (p.base.mul p.cont),?_,by rw [p.close]⟩
    intro t ht
    convert (p.vel t ht).mul (p.vel t ht) using 1
    ring
  have e := h.zero
  rw [total_scale] at e
  linarith

/-- Orthogonality controls the derivative even if the coefficient of the
undifferentiated term has no bound relative to the other coefficient. -/
theorem skew (p : Loop f g) (a b : ℝ) :
    |a| * length g ≤ length (fun t => a*g t + b*f t) := by
  let r := fun t => a*g t+b*f t
  have cr : ContinuousOn r time :=
    (continuousOn_const.mul p.cont).add (continuousOn_const.mul p.base)
  have ca : ContinuousOn (fun t => a^2*g t^2) time := continuousOn_const.mul (p.cont.pow 2)
  have cb : ContinuousOn (fun t => 2*a*b*(f t*g t)) time :=
    continuousOn_const.mul (p.base.mul p.cont)
  have e := total_mono (ca.add cb) (cr.pow 2) (fun t _ => show
    a^2*g t^2+2*a*b*(f t*g t) ≤ r t^2 by unfold r; nlinarith [sq_nonneg (b*f t)])
  change (∫ t in (0 : ℝ)..period, a^2*g t^2+2*a*b*(f t*g t)) ≤ energy r at e
  rw [intervalIntegral.integral_add (int ca) (int cb),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  change a^2*energy g+2*a*b*total (fun t => f t*g t) ≤ energy r at e
  rw [p.cross,mul_zero,add_zero] at e
  apply le_of_sq_le_sq _ (pos _)
  rwa [mul_pow,sq_abs,square,square]

theorem diff (p : Loop f g) {x y : ℝ} (hx : x ∈ time) (hy : y ∈ time) (le : x ≤ y) :
    |f y - f x| ≤ total (fun t => |g t|) := by
  have sub : Icc x y ⊆ time := Icc_subset_Icc hx.1 hy.2
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := g) (a := x) (b := y)
    (by rw [uIcc_of_le le]; exact fun t ht => p.vel t (sub ht))
    ((p.cont.mono sub).intervalIntegrable_of_Icc le)
  rw [← e,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm le).trans ?_
  simp only [Real.norm_eq_abs]
  exact intervalIntegral.integral_mono_interval hx.1 le hy.2
    (Filter.Eventually.of_forall fun t => abs_nonneg _) (int p.cont.abs)

theorem centered (p : Loop f g) (x : ℝ) (hx : x ∈ time) :
    |period*f x - total f| ≤ period * total (fun t => |g t|) := by
  rw [← total_const,← total_sub continuousOn_const p.base]
  apply (abs_total_le _).trans
  rw [← total_const]
  apply total_mono (continuousOn_const.sub p.base).abs continuousOn_const
  intro y hy
  rcases le_total y x with h|h
  · exact p.diff hy hx h
  · rw [Pi.sub_apply,abs_sub_comm]; exact p.diff hx hy h

theorem poincare (p : Loop f g) : length f ≤ |total f| + 2 * period * length g := by
  let a := total (fun t => |g t|)
  have u := total_sq p.cont.abs
  rw [abs_length] at u
  have v := total_mono (p.base.pow 2) (continuousOn_const
    (c := (2 * (total f)^2 + 2 * period^2 * a^2) / period^2)) (fun t ht => by
      have b := p.centered t ht
      have e := sq_le_sq.mpr (b.trans (le_abs_self _))
      change f t ^ 2 ≤ _
      apply (le_div_iff₀ (pow_pos period_pos 2)).mpr
      change (period*f t - total f)^2 ≤ (period*a)^2 at e
      nlinarith [sq_nonneg (period*f t-2*total f)])
  change energy f ≤ _ at v
  rw [total_const] at v
  have pp := period_pos
  have p2 : 2 ≤ period := by unfold period; linarith [Real.two_le_pi]
  field_simp at v
  have y : a^2 ≤ period * length g ^ 2 := u
  have z := mul_le_mul_of_nonneg_left y (sq_nonneg period)
  have ng := pos g
  apply le_of_sq_le_sq _ (by positivity)
  rw [square]
  have b : energy f ≤ total f ^ 2 + 2 * period ^ 2 * length g ^ 2 := by
    apply (mul_le_mul_iff_right₀ pp).mp
    nlinarith only [v,z,mul_le_mul_of_nonneg_right p2 (sq_nonneg (total f))]
  nlinarith only [b,sq_abs (total f),sq_nonneg (period*length g),
    mul_nonneg (mul_nonneg (abs_nonneg (total f)) pp.le) ng]

end Loop
end
end QS.CoreZero.Orbit
