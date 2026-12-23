module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Euclidean vector algebra and first-order calculus on `E3`. Starting from `cross`, `curl` and
`divergence` in `QS/Defs/Space.lean`, we derive the component formulas, triple products, curl as
the antisymmetric part of a derivative, divergence product rules, `div (X × Y)`, `curl ∇f = 0`
and `div curl X = 0`.

`QS/Lib/FrenetCross.lean` supplies `cross_swap`, `inner_cross_self_left` and
`inner_cross_self_right`. The identity for `(a × b) × c` here is `cross_cross_eq_left`. For
`u × (v × w)` see `cross_cross_eq` in the same imported module. -/

public section

namespace QS

open scoped ContDiff

/-! ### Components -/

theorem E3.ext3 {v w : E3} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i <;> assumption

theorem cross_apply_zero (v w : E3) : cross v w 0 = v 1 * w 2 - v 2 * w 1 := by
  simp [cross, cross_apply]

theorem cross_apply_one (v w : E3) : cross v w 1 = v 2 * w 0 - v 0 * w 2 := by
  simp [cross, cross_apply]

theorem cross_apply_two (v w : E3) : cross v w 2 = v 0 * w 1 - v 1 * w 0 := by
  simp [cross, cross_apply]

theorem inner_eq_sum3 (v w : E3) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm_sq_eq_sum3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem curl_apply_zero (X : E3 → E3) (x : E3) :
    curl X x 0 = partialDeriv X x 1 2 - partialDeriv X x 2 1 := by simp [curl]

theorem curl_apply_one (X : E3 → E3) (x : E3) :
    curl X x 1 = partialDeriv X x 2 0 - partialDeriv X x 0 2 := by simp [curl]

theorem curl_apply_two (X : E3 → E3) (x : E3) :
    curl X x 2 = partialDeriv X x 0 1 - partialDeriv X x 1 0 := by simp [curl]

theorem divergence_eq_sum3 (X : E3 → E3) (x : E3) :
    divergence X x = partialDeriv X x 0 0 + partialDeriv X x 1 1 + partialDeriv X x 2 2 := by
  simp [divergence, Fin.sum_univ_three]

/-- A vector as the combination of the standard basis. -/
theorem E3.eq_sum_single (v : E3) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
  apply E3.ext3 <;> simp

/-- A linear map into `ℝ` on `E3` through its values on the basis. -/
theorem E3.linear_apply_eq {L : E3 →L[ℝ] ℝ} (v : E3) :
    L v = v 0 * L (EuclideanSpace.single 0 1) + v 1 * L (EuclideanSpace.single 1 1) +
      v 2 * L (EuclideanSpace.single 2 1) := by
  conv_lhs => rw [E3.eq_sum_single v]
  simp [map_add, map_smul]

/-- A component of a linear endomorphism of `E3` through the basis. -/
theorem E3.endo_apply_eq (D : E3 →L[ℝ] E3) (v : E3) (i : Fin 3) :
    D v i = v 0 * D (EuclideanSpace.single 0 1) i + v 1 * D (EuclideanSpace.single 1 1) i +
      v 2 * D (EuclideanSpace.single 2 1) i := by
  conv_lhs => rw [E3.eq_sum_single v]
  simp [map_add, map_smul]

/-! ### Vector algebra -/

/-- The left triple product `(a × b) × c = ⟨a, c⟩ b - ⟨b, c⟩ a`. -/
theorem cross_cross_eq_left (a b c : E3) :
    cross (cross a b) c = inner ℝ a c • b - inner ℝ b c • a := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem inner_cross_eq (a b c : E3) : inner ℝ (cross a b) c = inner ℝ a (cross b c) := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

theorem cross_smul_left (c : ℝ) (a b : E3) : cross (c • a) b = c • cross a b := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply,
      smul_eq_mul] <;> ring

theorem cross_smul_right (c : ℝ) (a b : E3) : cross a (c • b) = c • cross a b := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.smul_apply,
      smul_eq_mul] <;> ring

theorem cross_zero_right (a : E3) : cross a 0 = 0 := by
  apply E3.ext3 <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two]

theorem cross_add_left (a b c : E3) : cross (a + b) c = cross a c + cross b c := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.add_apply] <;> ring

theorem cross_sub_left (a b c : E3) : cross (a - b) c = cross a c - cross b c := by
  apply E3.ext3 <;>
    simp only [cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.sub_apply] <;> ring

/-- `F (J × K) = (J·B)(B × K) + (B·K)(J × B) - ((J × B)·K) B` with `F = |B|²`. -/
theorem norm_sq_smul_cross_eq (J B K : E3) :
    ‖B‖ ^ 2 • cross J K = inner ℝ J B • cross B K + inner ℝ B K • cross J B -
      inner ℝ (cross J B) K • B := by
  apply E3.ext3 <;>
    simp only [norm_sq_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two,
      inner_eq_sum3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cross_zero_left (a : E3) : cross 0 a = 0 := by
  apply E3.ext3 <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two]

/-- If `v` is orthogonal to `B` and `K`, it is parallel to `B × K`. -/
theorem smul_of_inner_eq_zero {v B K : E3} (hB : inner ℝ v B = 0) (hK : inner ℝ v K = 0) :
    ‖cross B K‖ ^ 2 • v = inner ℝ v (cross B K) • cross B K := by
  have hvn : cross v (cross B K) = 0 := by
    rw [cross_swap, cross_cross_eq_left, real_inner_comm v B, real_inner_comm v K, hB, hK]; simp
  have h := cross_cross_eq_left v (cross B K) (cross B K)
  rw [hvn, cross_zero_left, real_inner_self_eq_norm_sq] at h
  rw [sub_eq_zero.1 h.symm]

/-- The curl as the antisymmetric part of the derivative. -/
theorem inner_fderiv_sub_inner_fderiv (X : E3 → E3) (x v w : E3) :
    inner ℝ (fderiv ℝ X x v) w - inner ℝ (fderiv ℝ X x w) v = inner ℝ (cross (curl X x) v) w := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two, curl_apply_zero,
    curl_apply_one, curl_apply_two, partialDeriv]
  rw [E3.endo_apply_eq _ v 0, E3.endo_apply_eq _ v 1, E3.endo_apply_eq _ v 2,
    E3.endo_apply_eq _ w 0, E3.endo_apply_eq _ w 1, E3.endo_apply_eq _ w 2]
  ring

/-! ### Derivatives of components -/

/-- The derivative of a component of a differentiable map into `E3`. -/
theorem fderiv_component {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {X : H → E3}
    {x : H} (hX : DifferentiableAt ℝ X x) (i : Fin 3) (v : H) :
    fderiv ℝ (fun y => X y i) x v = fderiv ℝ X x v i := by
  have := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (X x) i).comp x hX.hasFDerivAt
  rw [show (fun y => X y i) = (fun f : E3 => f i) ∘ X from rfl, this.fderiv]
  rfl

theorem differentiableAt_component {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X : H → E3} {x : H} (hX : DifferentiableAt ℝ X x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => X y i) x :=
  differentiableAt_euclidean.1 hX i

theorem partialDeriv_eq_fderiv_component {X : E3 → E3} {x : E3} (hX : DifferentiableAt ℝ X x)
    (j i : Fin 3) :
    partialDeriv X x j i = fderiv ℝ (fun y => X y i) x (EuclideanSpace.single j 1) := by
  rw [fderiv_component hX]; rfl

/-- The derivative of `y ↦ G y v i` for an operator-valued `G`. -/
theorem fderiv_clm_component {G : E3 → E3 →L[ℝ] E3} {x : E3} (hG : DifferentiableAt ℝ G x)
    (v : E3) (i : Fin 3) (w : E3) :
    fderiv ℝ (fun y => G y v i) x w = fderiv ℝ G x w v i := by
  let Λ : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp (ContinuousLinearMap.apply ℝ E3 v)
  have h : HasFDerivAt (fun y => Λ (G y)) (Λ.comp (fderiv ℝ G x)) x :=
    Λ.hasFDerivAt.comp x hG.hasFDerivAt
  rw [show (fun y => G y v i) = fun y => Λ (G y) from rfl, h.fderiv]
  rfl

theorem differentiableAt_clm_component {G : E3 → E3 →L[ℝ] E3} {x : E3}
    (hG : DifferentiableAt ℝ G x) (v : E3) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => G y v i) x := by
  let Λ : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp (ContinuousLinearMap.apply ℝ E3 v)
  exact (Λ.hasFDerivAt.comp x hG.hasFDerivAt).differentiableAt

/-! ### Regularity -/

theorem contDiffOn_partialDeriv {X : E3 → E3} {V : Set E3}
    (hX : ContDiffOn ℝ ∞ X V) (hV : IsOpen V) (j i : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => partialDeriv X y j i) V := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ X) V := hX.fderiv_of_isOpen hV (by simp)
  let Λ : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.single j 1))
  exact Λ.contDiff.comp_contDiffOn hD

theorem contDiffOn_curl {X : E3 → E3} {V : Set E3} (hX : ContDiffOn ℝ ∞ X V) (hV : IsOpen V) :
    ContDiffOn ℝ ∞ (curl X) V := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa [curl] using (contDiffOn_partialDeriv hX hV 1 2).sub (contDiffOn_partialDeriv hX hV 2 1)
  · simpa [curl] using (contDiffOn_partialDeriv hX hV 2 0).sub (contDiffOn_partialDeriv hX hV 0 2)
  · simpa [curl] using (contDiffOn_partialDeriv hX hV 0 1).sub (contDiffOn_partialDeriv hX hV 1 0)

theorem contDiffOn_gradient {f : E3 → ℝ} {V : Set E3} (hf : ContDiffOn ℝ ∞ f V) (hV : IsOpen V) :
    ContDiffOn ℝ ∞ (gradient f) V := by
  let D : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) V := hf.fderiv_of_isOpen hV (by simp)
  exact D.contDiff.comp_contDiffOn hD

theorem contDiffOn_cross {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {X Y : H → E3}
    {V : Set H} {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X V) (hY : ContDiffOn ℝ n Y V) :
    ContDiffOn ℝ n (fun y => cross (X y) (Y y)) V := by
  rw [contDiffOn_euclidean]
  have h := contDiffOn_euclidean.1 hX
  have k := contDiffOn_euclidean.1 hY
  intro i
  fin_cases i
  · simpa [cross_apply_zero] using ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · simpa [cross_apply_one] using ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  · simpa [cross_apply_two] using ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

/-! ### Gradient -/

theorem fderiv_eq_inner_gradient (f : E3 → ℝ) (x w : E3) :
    fderiv ℝ f x w = inner ℝ (gradient f x) w := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]

theorem gradient_apply (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [fderiv_eq_inner_gradient, EuclideanSpace.inner_single_right]; simp

/-! ### Divergence and curl -/

theorem divergence_congr {X Y : E3 → E3} {x : E3} (h : X =ᶠ[nhds x] Y) :
    divergence X x = divergence Y x := by
  simp [divergence, partialDeriv, h.fderiv_eq]

theorem divergence_add {X Y : E3 → E3} {x : E3} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) :
    divergence (fun y => X y + Y y) x = divergence X x + divergence Y x := by
  simp only [divergence, partialDeriv]
  rw [fderiv_fun_add hX hY]
  simp [Finset.sum_add_distrib]

theorem divergence_smul {f : E3 → ℝ} {X : E3 → E3} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hX : DifferentiableAt ℝ X x) :
    divergence (fun y => f y • X y) x = fderiv ℝ f x (X x) + f x * divergence X x := by
  simp only [divergence_eq_sum3, partialDeriv]
  rw [fderiv_fun_smul hf hX, E3.linear_apply_eq (L := fderiv ℝ f x) (X x)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem divergence_cross {X Y : E3 → E3} {x : E3} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) :
    divergence (fun y => cross (X y) (Y y)) x =
      inner ℝ (Y x) (curl X x) - inner ℝ (X x) (curl Y x) := by
  have dX := differentiableAt_component hX
  have dY := differentiableAt_component hY
  have c0 : (fun y => cross (X y) (Y y) 0) = fun y => X y 1 * Y y 2 - X y 2 * Y y 1 := by
    funext y; exact cross_apply_zero _ _
  have c1 : (fun y => cross (X y) (Y y) 1) = fun y => X y 2 * Y y 0 - X y 0 * Y y 2 := by
    funext y; exact cross_apply_one _ _
  have c2 : (fun y => cross (X y) (Y y) 2) = fun y => X y 0 * Y y 1 - X y 1 * Y y 0 := by
    funext y; exact cross_apply_two _ _
  have hC : DifferentiableAt ℝ (fun y => cross (X y) (Y y)) x := by
    rw [differentiableAt_euclidean]
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [c0]
      exact ((dX 1).mul (dY 2)).sub ((dX 2).mul (dY 1))
    · simp only [Fin.mk_one, Fin.isValue]; rw [c1]
      exact ((dX 2).mul (dY 0)).sub ((dX 0).mul (dY 2))
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [c2]
      exact ((dX 0).mul (dY 1)).sub ((dX 1).mul (dY 0))
  rw [divergence_eq_sum3, partialDeriv_eq_fderiv_component hC, partialDeriv_eq_fderiv_component hC,
    partialDeriv_eq_fderiv_component hC, c0, c1, c2]
  simp only [inner_eq_sum3, curl_apply_zero, curl_apply_one, curl_apply_two,
    partialDeriv_eq_fderiv_component hX, partialDeriv_eq_fderiv_component hY]
  have m : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => X y a * Y y b) x :=
    fun a b => (dX a).mul (dY b)
  rw [fderiv_fun_sub (m 1 2) (m 2 1), fderiv_fun_sub (m 2 0) (m 0 2), fderiv_fun_sub (m 0 1) (m 1 0),
    fderiv_fun_mul (dX 1) (dY 2), fderiv_fun_mul (dX 2) (dY 1), fderiv_fun_mul (dX 2) (dY 0),
    fderiv_fun_mul (dX 0) (dY 2), fderiv_fun_mul (dX 0) (dY 1), fderiv_fun_mul (dX 1) (dY 0)]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- The derivative of `y ↦ fderiv X y v i` through the second derivative. -/
theorem fderiv_fderiv_component {X : E3 → E3} {x : E3} (hdD : DifferentiableAt ℝ (fderiv ℝ X) x)
    (v : E3) (i : Fin 3) (w : E3) :
    fderiv ℝ (fun y => fderiv ℝ X y v i) x w = fderiv ℝ (fderiv ℝ X) x w v i :=
  fderiv_clm_component hdD v i w

private theorem minSmoothness_two_le : minSmoothness ℝ 2 ≤ 2 := by
  simp [minSmoothness_of_isRCLikeNormedField]

/-- `curl ∇f = 0` for a `C²` scalar. -/
theorem curl_gradient_eq_zero {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    curl (gradient f) x = 0 := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hdD : DifferentiableAt ℝ (fderiv ℝ f) x := hD.differentiableAt (by norm_num)
  have hsymm := hf.isSymmSndFDerivAt minSmoothness_two_le
  let T : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : gradient f = fun y => T (fderiv ℝ f y) := rfl
  have hgd : DifferentiableAt ℝ (gradient f) x := by
    rw [hg]; exact T.differentiableAt.comp x hdD
  have key : ∀ j i : Fin 3, partialDeriv (gradient f) x j i =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    intro j i
    rw [partialDeriv_eq_fderiv_component hgd]
    have : (fun y => gradient f y i) = fun y => fderiv ℝ f y (EuclideanSpace.single i 1) := by
      funext y; exact gradient_apply f y i
    rw [this]
    let Λ : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    have h : HasFDerivAt (fun y => Λ (fderiv ℝ f y)) (Λ.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      Λ.hasFDerivAt.comp x hdD.hasFDerivAt
    rw [show (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) =
      fun y => Λ (fderiv ℝ f y) from rfl, h.fderiv]
    rfl
  apply E3.ext3
  · rw [curl_apply_zero, key, key, hsymm]; simp
  · rw [curl_apply_one, key, key, hsymm]; simp
  · rw [curl_apply_two, key, key, hsymm]; simp

/-- `div curl X = 0` for a `C²` field. -/
theorem divergence_curl_eq_zero {X : E3 → E3} {x : E3} (hX : ContDiffAt ℝ 2 X x) :
    divergence (curl X) x = 0 := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ X) x := hX.fderiv_right (by norm_num)
  have hdD : DifferentiableAt ℝ (fderiv ℝ X) x := hD.differentiableAt (by norm_num)
  have hsymm := hX.isSymmSndFDerivAt minSmoothness_two_le
  set e0 : E3 := EuclideanSpace.single 0 1
  set e1 : E3 := EuclideanSpace.single 1 1
  set e2 : E3 := EuclideanSpace.single 2 1
  have h0 : (fun y => curl X y 0) = fun y => fderiv ℝ X y e1 2 - fderiv ℝ X y e2 1 := by
    funext y; rw [curl_apply_zero]; rfl
  have h1 : (fun y => curl X y 1) = fun y => fderiv ℝ X y e2 0 - fderiv ℝ X y e0 2 := by
    funext y; rw [curl_apply_one]; rfl
  have h2 : (fun y => curl X y 2) = fun y => fderiv ℝ X y e0 1 - fderiv ℝ X y e1 0 := by
    funext y; rw [curl_apply_two]; rfl
  have d := differentiableAt_clm_component hdD
  have hCd : DifferentiableAt ℝ (curl X) x := by
    rw [differentiableAt_euclidean]
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [h0]; exact (d _ _).sub (d _ _)
    · simp only [Fin.mk_one, Fin.isValue]; rw [h1]; exact (d _ _).sub (d _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue]; rw [h2]; exact (d _ _).sub (d _ _)
  rw [divergence_eq_sum3, partialDeriv_eq_fderiv_component hCd,
    partialDeriv_eq_fderiv_component hCd, partialDeriv_eq_fderiv_component hCd, h0, h1, h2,
    fderiv_fun_sub (d _ _) (d _ _), fderiv_fun_sub (d _ _) (d _ _),
    fderiv_fun_sub (d _ _) (d _ _)]
  simp only [sub_apply, fderiv_fderiv_component hdD]
  rw [hsymm e1 e0, hsymm e2 e0, hsymm e2 e1]
  ring

end QS
