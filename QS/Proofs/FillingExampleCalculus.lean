module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Coordinate calculus on `E3` for the explicit fillings.

Scalar functions on `E3` get explicit derivatives `lin3 a b c`; the curl, divergence and
gradient of fields written as `!₂[f₀, f₁, f₂]` are then read off from the coefficients. -/

@[expose] public section

namespace QS.FillingExample

open ContinuousLinearMap

noncomputable section

/-! ### Components in `E3` -/

theorem ext3 {v w : E3} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  ext i; fin_cases i <;> assumption

theorem vec3_apply0 (a b c : ℝ) : (!₂[a, b, c] : E3) 0 = a := by simp
theorem vec3_apply1 (a b c : ℝ) : (!₂[a, b, c] : E3) 1 = b := by simp
theorem vec3_apply2 (a b c : ℝ) : (!₂[a, b, c] : E3) 2 = c := by simp

theorem fin3_apply0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
theorem fin3_apply1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
theorem fin3_apply2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

theorem cross_apply0 (v w : E3) : cross v w 0 = v 1 * w 2 - v 2 * w 1 := by
  simp [cross, cross_apply]
theorem cross_apply1 (v w : E3) : cross v w 1 = v 2 * w 0 - v 0 * w 2 := by
  simp [cross, cross_apply]
theorem cross_apply2 (v w : E3) : cross v w 2 = v 0 * w 1 - v 1 * w 0 := by
  simp [cross, cross_apply]

theorem inner_eq3 (v w : E3) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm_sq_eq3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem norm_eq3 (v : E3) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [← norm_sq_eq3, Real.sqrt_sq (norm_nonneg _)]

theorem vec3_eq_zero_iff (a b c : ℝ) : (!₂[a, b, c] : E3) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E3 => v 0) h
    have h1 := congrArg (fun v : E3 => v 1) h
    have h2 := congrArg (fun v : E3 => v 2) h
    simp at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i; fin_cases i <;> simp

/-! ### Linear forms with explicit coefficients -/

/-- The linear form `v ↦ a v₀ + b v₁ + c v₂`. -/
def lin3 (a b c : ℝ) : E3 →L[ℝ] ℝ :=
  a • EuclideanSpace.proj 0 + b • EuclideanSpace.proj 1 + c • EuclideanSpace.proj 2

theorem lin3_apply (a b c : ℝ) (v : E3) : lin3 a b c v = a * v 0 + b * v 1 + c * v 2 := by
  simp [lin3]

theorem lin3_ext {L : E3 →L[ℝ] ℝ} {a b c : ℝ} (h : ∀ v : E3, L v = a * v 0 + b * v 1 + c * v 2) :
    L = lin3 a b c :=
  ContinuousLinearMap.ext fun v => by rw [h, lin3_apply]

variable {f g : E3 → ℝ} {x : E3} {a b c a' b' c' : ℝ}

theorem hasFDerivAt_coord0 (x : E3) : HasFDerivAt (fun y : E3 => y 0) (lin3 1 0 0) x := by
  have := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (0 : Fin 3)
  convert this using 1
  exact (lin3_ext fun v => by simp).symm

theorem hasFDerivAt_coord1 (x : E3) : HasFDerivAt (fun y : E3 => y 1) (lin3 0 1 0) x := by
  have := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (1 : Fin 3)
  convert this using 1
  exact (lin3_ext fun v => by simp).symm

theorem hasFDerivAt_coord2 (x : E3) : HasFDerivAt (fun y : E3 => y 2) (lin3 0 0 1) x := by
  have := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x (2 : Fin 3)
  convert this using 1
  exact (lin3_ext fun v => by simp).symm

theorem hasFDerivAt_lin3_const (k : ℝ) (x : E3) : HasFDerivAt (fun _ : E3 => k) (lin3 0 0 0) x := by
  convert hasFDerivAt_const k x using 1
  exact (lin3_ext fun v => by simp).symm

theorem d3_congr (hf : HasFDerivAt f (lin3 a b c) x) (ha : a = a') (hb : b = b')
    (hc : c = c') : HasFDerivAt f (lin3 a' b' c') x := by
  subst ha hb hc; exact hf

theorem d3_add (hf : HasFDerivAt f (lin3 a b c) x)
    (hg : HasFDerivAt g (lin3 a' b' c') x) :
    HasFDerivAt (fun y => f y + g y) (lin3 (a + a') (b + b') (c + c')) x :=
  (hf.add hg).congr_fderiv (lin3_ext fun v => by simp [lin3_apply]; ring)

theorem d3_sub (hf : HasFDerivAt f (lin3 a b c) x)
    (hg : HasFDerivAt g (lin3 a' b' c') x) :
    HasFDerivAt (fun y => f y - g y) (lin3 (a - a') (b - b') (c - c')) x :=
  (hf.sub hg).congr_fderiv (lin3_ext fun v => by simp [lin3_apply]; ring)

theorem d3_neg (hf : HasFDerivAt f (lin3 a b c) x) :
    HasFDerivAt (fun y => -f y) (lin3 (-a) (-b) (-c)) x :=
  hf.neg.congr_fderiv (lin3_ext fun v => by simp [lin3_apply]; ring)

theorem d3_mul (hf : HasFDerivAt f (lin3 a b c) x)
    (hg : HasFDerivAt g (lin3 a' b' c') x) :
    HasFDerivAt (fun y => f y * g y)
      (lin3 (f x * a' + g x * a) (f x * b' + g x * b) (f x * c' + g x * c)) x :=
  (hf.fun_mul hg).congr_fderiv (lin3_ext fun v => by simp [lin3_apply]; ring)

theorem d3_comp {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' (f x))
    (hf : HasFDerivAt f (lin3 a b c) x) :
    HasFDerivAt (fun y => h (f y)) (lin3 (h' * a) (h' * b) (h' * c)) x :=
  (hh.comp_hasFDerivAt x hf).congr_fderiv (lin3_ext fun v => by simp [lin3_apply]; ring)

theorem d3_inv (hf : HasFDerivAt f (lin3 a b c) x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y => (f y)⁻¹)
      (lin3 (-a / f x ^ 2) (-b / f x ^ 2) (-c / f x ^ 2)) x :=
  d3_congr (d3_comp (hasDerivAt_inv hx) hf) (by ring) (by ring) (by ring)

theorem d3_div (hf : HasFDerivAt f (lin3 a b c) x)
    (hg : HasFDerivAt g (lin3 a' b' c') x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      (lin3 ((a * g x - f x * a') / g x ^ 2) ((b * g x - f x * b') / g x ^ 2)
        ((c * g x - f x * c') / g x ^ 2)) x := by
  have := d3_mul hf (d3_inv hg hx)
  simp only [← div_eq_mul_inv] at this
  exact d3_congr this (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)

theorem d3_sq (hf : HasFDerivAt f (lin3 a b c) x) :
    HasFDerivAt (fun y => f y ^ 2) (lin3 (2 * f x * a) (2 * f x * b) (2 * f x * c)) x := by
  have := d3_mul hf hf
  simp only [← sq] at this
  exact d3_congr this (by ring) (by ring) (by ring)

/-! ### Vector fields `!₂[f₀, f₁, f₂]` -/

/-- A component of the derivative of a differentiable map into `E3`. -/
theorem fderiv_apply_coord {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {F : H → E3}
    {u : H} (hF : DifferentiableAt ℝ F u) (v : H) (i : Fin 3) :
    fderiv ℝ F u v i = fderiv ℝ (fun y => F y i) u v := by
  have := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (F u) i).comp u hF.hasFDerivAt
  rw [show (fun y => F y i) = (fun f : E3 => f i) ∘ F from rfl, this.fderiv]
  rfl

theorem differentiableAt_vec3 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f0 f1 f2 : H → ℝ} {u : H} (h0 : DifferentiableAt ℝ f0 u) (h1 : DifferentiableAt ℝ f1 u)
    (h2 : DifferentiableAt ℝ f2 u) :
    DifferentiableAt ℝ (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) u := by
  rw [differentiableAt_piLp]
  intro i; fin_cases i <;> simpa

variable {f0 f1 f2 : E3 → ℝ} {a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℝ}

theorem partialDeriv_vec3 (h0 : HasFDerivAt f0 (lin3 a0 b0 c0) x)
    (h1 : HasFDerivAt f1 (lin3 a1 b1 c1) x) (h2 : HasFDerivAt f2 (lin3 a2 b2 c2) x) (j i : Fin 3) :
    partialDeriv (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) x j i =
      lin3 (![a0, a1, a2] i) (![b0, b1, b2] i) (![c0, c1, c2] i) (EuclideanSpace.single j 1) := by
  unfold partialDeriv
  rw [fderiv_apply_coord (differentiableAt_vec3 h0.differentiableAt h1.differentiableAt
    h2.differentiableAt)]
  have key : HasFDerivAt (fun y => (!₂[f0 y, f1 y, f2 y] : E3) i)
      (lin3 (![a0, a1, a2] i) (![b0, b1, b2] i) (![c0, c1, c2] i)) x := by
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  rw [key.fderiv]

theorem curl_vec3 (h0 : HasFDerivAt f0 (lin3 a0 b0 c0) x)
    (h1 : HasFDerivAt f1 (lin3 a1 b1 c1) x) (h2 : HasFDerivAt f2 (lin3 a2 b2 c2) x) :
    curl (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) x = !₂[b2 - c1, c0 - a2, a1 - b0] := by
  unfold curl
  simp only [partialDeriv_vec3 h0 h1 h2, lin3_apply]
  simp

theorem divergence_vec3 (h0 : HasFDerivAt f0 (lin3 a0 b0 c0) x)
    (h1 : HasFDerivAt f1 (lin3 a1 b1 c1) x) (h2 : HasFDerivAt f2 (lin3 a2 b2 c2) x) :
    divergence (fun y => (!₂[f0 y, f1 y, f2 y] : E3)) x = a0 + b1 + c2 := by
  unfold divergence
  simp only [Fin.sum_univ_three, partialDeriv_vec3 h0 h1 h2, lin3_apply]
  simp

theorem gradient_of_lin3 (hf : HasFDerivAt f (lin3 a b c) x) : gradient f x = !₂[a, b, c] := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hf using 1
  refine lin3_ext fun v => ?_
  simp [inner_eq3]

/-! ### Curves in `E3` -/

theorem hasDerivAt_vec3 {p0 p1 p2 : ℝ → ℝ} {d0 d1 d2 t : ℝ} (h0 : HasDerivAt p0 d0 t)
    (h1 : HasDerivAt p1 d1 t) (h2 : HasDerivAt p2 d2 t) :
    HasDerivAt (fun t => (!₂[p0 t, p1 t, p2 t] : E3)) !₂[d0, d1, d2] t := by
  have hpi : HasDerivAt (fun t => ![p0 t, p1 t, p2 t]) ![d0, d1, d2] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i <;> simpa
  have := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (![p0 t, p1 t, p2 t])).comp_hasDerivAt t hpi
  exact this

/-- The derivative in the first coordinate of a map on `ℝ × ℝ`. -/
theorem fderiv_prod_fst {F : ℝ × ℝ → E3} {u : ℝ × ℝ} (hF : DifferentiableAt ℝ F u) :
    fderiv ℝ F u (1, 0) = deriv (fun θ => F (θ, u.2)) u.1 := by
  have h : HasDerivAt (fun θ : ℝ => (θ, u.2)) (1, 0) u.1 :=
    (hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2)
  exact ((hF.hasFDerivAt.comp_hasDerivAt u.1 h).deriv).symm

/-- The derivative in the second coordinate of a map on `ℝ × ℝ`. -/
theorem fderiv_prod_snd {F : ℝ × ℝ → E3} {u : ℝ × ℝ} (hF : DifferentiableAt ℝ F u) :
    fderiv ℝ F u (0, 1) = deriv (fun φ => F (u.1, φ)) u.2 := by
  have h : HasDerivAt (fun φ : ℝ => (u.1, φ)) (0, 1) u.2 :=
    (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
  exact ((hF.hasFDerivAt.comp_hasDerivAt u.2 h).deriv).symm

end

end QS.FillingExample
