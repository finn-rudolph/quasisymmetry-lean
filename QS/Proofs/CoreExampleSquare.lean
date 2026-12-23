module

public import QS.Proofs.CoreExampleSigned
public import QS.Proofs.CoreExampleRelabel
public import QS.Proofs.RotationExampleCore
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The witness of `CoreActionExtension` (`statements/CoreActionExtension.md`, Witness): the varying
filling of `AngularRigidity` relabeled by `s²` on `(0, 1/16)`.

* `isRelabel_sq`: squaring `(0, 1/4) → (0, 1/16)`, inverse `√`, with `g' t = 1/(2√t)`.
* `filling_sq`: the relabeled filling.
* `regular_sq_reversed`: rotation by `-v`, `K = -e_z × x`, `Ψ = s + C`, `A = -1`, `a = 1/(2√t)`.
* `extended_sq`: rotation by `v`, `Ψ = -s - C`, `A = 1`, `a = -1/(2√t)`, on the solid.
* `coreData_sq`: the core data at `F₀ = A₀ = 1`, `Ψ₀ = -C`. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

noncomputable section

/-- The relabeled interval. -/
def Isq : Set ℝ := Set.Ioo 0 (1 / 16)

/-- The speed profile of the reversed action in the label `s²`. -/
def sqSpeed (t : ℝ) : ℝ := 1 / (2 * √t)

theorem isRelabel_sq :
    IsRelabel I Isq (fun t => t ^ 2) (fun t => √t) (fun t => 2 * t) sqSpeed where
  maps_to := fun t ht => by
    obtain ⟨h0, h1⟩ := ht
    constructor <;> nlinarith
  inv_mem := fun t ht => by
    obtain ⟨h0, h1⟩ := ht
    refine ⟨Real.sqrt_pos.2 h0, ?_⟩
    rw [show (1 / 4 : ℝ) = √(1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt h0.le h1
  left_inv := fun t ht => Real.sqrt_sq ht.1.le
  right_inv := fun t ht => Real.sq_sqrt ht.1.le
  mono := fun a ha b hb hab => by
    have := ha.1
    show a ^ 2 < b ^ 2
    nlinarith
  f_smooth := (contDiff_id.pow 2).contDiffOn
  g_smooth := fun t ht => (Real.contDiffAt_sqrt ht.1.ne').contDiffWithinAt
  f_deriv := fun t _ => by simpa using hasDerivAt_pow 2 t
  g_deriv := fun t ht => Real.hasDerivAt_sqrt ht.1.ne'
  deriv_mul := fun t ht => by
    have h0 := ht.1
    simp only [sqSpeed]
    rw [Real.sqrt_sq h0.le]
    field_simp

theorem contDiffOn_sqSpeed : ContDiffOn ℝ ∞ sqSpeed Isq := by
  intro t ht
  have h0 : (0 : ℝ) < t := ht.1
  have hs : ContDiffAt ℝ ∞ (fun t : ℝ => √t) t := Real.contDiffAt_sqrt h0.ne'
  have : ContDiffAt ℝ ∞ (fun t : ℝ => 1 / (2 * √t)) t :=
    contDiffAt_const.div (contDiffAt_const.mul hs)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 h0).ne')
  exact this.contDiffWithinAt

theorem s_differentiableAt (x : E3) : DifferentiableAt ℝ s x :=
  (contDiff_s 1).contDiffAt.differentiableAt one_ne_zero

theorem s_mem_I {x : E3} (hx : x ∈ U \ Γ) : s x ∈ I :=
  image_s ▸ Set.mem_image_of_mem s hx

/-- The varying filling in the label `s²`. -/
theorem filling_sq (p₀ : ℝ) :
    IsAngularFilling U Γ varying (pressure p₀) (fun x => s x ^ 2) Isq :=
  filling_relabel (isAngularFilling_varying p₀) isRelabel_sq isOpen_Ioo Set.ordConnected_Ioo

/-- The reversed rotation with `Ψ = s + C` in the label `s²`. -/
theorem regular_sq_reversed (C : ℝ) :
    IsRegularAngularAction (U \ Γ) varying (fun x => s x ^ 2) Isq
      (fun v => rotatePoint 0 north (-v)) (-(cross north)) (fun x => s x + C) (fun _ => -1)
      sqSpeed := by
  have h := regularAction_signed regular_varying isOpen_UΓ (σ := -1) (Or.inr rfl) C
  have e1 : (fun v => rotatePoint 0 north (-1 * v)) = fun v => rotatePoint 0 north (-v) := by
    funext v; rw [neg_one_mul]
  have e2 : (fun x => (-1 : ℝ) • cross north x) = -(cross north) := by
    funext x; rw [neg_one_smul]; rfl
  have e3 : (fun x => -1 * (-s) x + C) = fun x => s x + C := by
    funext x; simp
  rw [e1, e2, e3] at h
  exact regularAction_relabel h isRelabel_sq (fun x _ => s_differentiableAt x)
    (fun _ hx => s_mem_I hx) contDiffOn_const contDiffOn_sqSpeed
    (fun _ _ => by norm_num) (fun t _ => by simp [sqSpeed])

/-- The rotation with `Ψ = -s - C` in the label `s²`, on the whole solid. -/
theorem extended_sq (C : ℝ) :
    IsExtendedAngularAction U Γ varying (fun x => s x ^ 2) Isq (rotatePoint 0 north)
      (cross north) (fun x => -s x - C) (fun _ => 1) (-sqSpeed) := by
  have h := extendedAction_signed extended_varying isOpen_U isClosed_Γ (σ := 1) (Or.inl rfl) (-C)
  have e1 : (fun v => rotatePoint 0 north (1 * v)) = rotatePoint 0 north := by
    funext v; rw [one_mul]
  have e2 : (fun x => (1 : ℝ) • cross north x) = cross north := by
    funext x; rw [one_smul]
  have e3 : (fun x => 1 * (-s) x + -C) = fun x => -s x - C := by
    funext x; simp [sub_eq_add_neg]
  rw [e1, e2, e3] at h
  exact extendedAction_relabel h isRelabel_sq (fun x _ => s_differentiableAt x)
    (fun _ hx => s_mem_I hx) contDiffOn_const contDiffOn_sqSpeed.neg
    (fun _ _ => by norm_num) (fun t _ => by simp [sqSpeed])

theorem sqSpeed_unbounded (M : ℝ) : ∃ t ∈ Isq, M < sqSpeed t := by
  set m := |M| + 2 with hm
  have hm2 : 2 ≤ m := by rw [hm]; linarith [abs_nonneg M]
  have hm0 : 0 < m := by linarith
  refine ⟨1 / (16 * m ^ 2), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · have hsq : √(1 / (16 * m ^ 2)) = 1 / (4 * m) := by
      rw [show 1 / (16 * m ^ 2) = (1 / (4 * m)) ^ 2 by field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    simp only [sqSpeed, hsq]
    rw [show 1 / (2 * (1 / (4 * m))) = 2 * m by field_simp; ring]
    linarith [le_abs_self M]

/-- The core data of the `CoreActionExtension` example. -/
theorem coreData_sq (p₀ C : ℝ) :
    HasCoreData U Γ varying (pressure p₀) (fun x => s x ^ 2) Isq
      (rotatePoint 0 north) (cross north) (fun x => -s x - C) (fun _ => 1) (-sqSpeed) 1 1 (-C) :=
  hasCoreData_rot (extended_sq C) (isEquilibrium_varying p₀) (fun x _ v => varying_rot v x)
    (fun _ hx => varying_on_Γ hx) p₀ (fun x hx => by simp [pressure, (s_eq_zero_iff x).2 hx])
    (fun _ hx => fderiv_eq_zero_of_gradient (gradient_pressure_on_Γ p₀ hx))
    (fun x hx => by simp [(s_eq_zero_iff x).2 hx])
    (fun x hx => by rw [fderiv_sub_const]; exact fderiv_neg_s_on_Γ hx)

end

end QS.CoreExample
