module

public import QS.Proofs.RankTransverseSpec
import QS.Proofs.RankTransverseData
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The last elementary step of the moving case. With `W₀ = KX`, `r₀ = KX² + 1/K`, `Z₀ = KXp + T`
the tilt law gives `DW₀ = 2Z₀ − r₀` and `W₀² = r₀K − 1`. If `r₀` and `Z₀` are constant on an
arc, then `r₀ > 0` and `(DK)² = 4(2Z₀ − r₀)²(r₀K − 1)/r₀²`, an affine law.

`movingLaw_of_invariants` and `constantState_of_invariants` derive the weak forms
`MovingLaw`, `ConstantState` from the stronger forms `MovingInvariants`,
`ConstantInvariants` (`RankTransverseSpec`). -/

public section

namespace QS.RankTransverse

open Set RankOne

variable {d : Data}

/-- The tilt law of V: `DX = X² + 2T/K − 1/K²`. -/
theorem deriv_X (hV : d.c.InV) (hreg : d.RegularOn univ) {J : Set ℝ} (hric : d.RiccatiOn J)
    {l : ℝ} (hl : l ∈ J) :
    HasDerivAt d.X (d.X l ^ 2 + 2 * d.T l / d.K l - 1 / d.K l ^ 2) l := by
  obtain ⟨hh, hb, -⟩ := hV
  have hs := ((s_contDiff hreg).differentiable (by simp) l).hasDerivAt
  have hK0 : d.K l ≠ 0 := (K_pos hreg l).ne'
  have hX : d.X = fun l => -d.c.b * d.s l := rfl
  rw [hX]
  convert hs.const_mul (-d.c.b) using 1
  have hr := hric l hl
  have hT : d.T l = d.τ l - d.c.I + d.c.b / d.K l := rfl
  rw [hr, hT]
  beta_reduce
  rw [hh, hb]
  field_simp
  ring

/-- `DK = 2K(p − X)`, the definition of the component `p`. -/
theorem deriv_K_eq (hreg : d.RegularOn univ) (l : ℝ) :
    deriv d.K l = 2 * d.K l * (d.pD l - d.X l) := by
  have hk0 : d.k l ≠ 0 := (hreg.positive l trivial).ne'
  rw [(hasDerivAt_K hreg l).deriv]
  have hp : d.pD l = deriv d.k l / d.k l + d.X l := rfl
  have hKk : d.K l = d.k l ^ 2 := rfl
  rw [hp, hKk]
  field_simp
  ring

/-- Constant `r₀ = KX² + 1/K` and `Z₀ = KXp + T` on an arc give the affine law
`(DK)² = 4(2Z₀ − r₀)²(r₀K − 1)/r₀²`. -/
theorem invariant_law (hV : d.c.InV) (hreg : d.RegularOn univ) {c e : ℝ}
    (hric : d.RiccatiOn (Ioo c e)) {r₀ Z₀ : ℝ}
    (hr : ∀ l ∈ Ioo c e, d.K l * d.X l ^ 2 + 1 / d.K l = r₀)
    (hZ : ∀ l ∈ Ioo c e, d.K l * d.X l * d.pD l + d.T l = Z₀) :
    ∃ F : ℝ → ℝ, CubicLaw F ∧ ∀ l ∈ Ioo c e, deriv d.K l ^ 2 = F (d.K l) := by
  refine ⟨fun x => 4 * (2 * Z₀ - r₀) ^ 2 / r₀ * x + -(4 * (2 * Z₀ - r₀) ^ 2 / r₀ ^ 2),
    Or.inl ⟨_, _, fun x => rfl⟩, fun l hl => ?_⟩
  have hK0 : 0 < d.K l := K_pos hreg l
  have hr0 : 0 < r₀ := by
    rw [← hr l hl]
    have : 0 < 1 / d.K l := by positivity
    nlinarith [sq_nonneg (d.X l)]
  -- W₀ = KX has derivative 2Z₀ − r₀
  have hW : HasDerivAt (fun l => d.K l * d.X l) (2 * Z₀ - r₀) l := by
    have h := (hasDerivAt_K hreg l).mul (deriv_X hV hreg hric hl)
    convert h using 1
    rw [← (hasDerivAt_K hreg l).deriv, deriv_K_eq hreg l, ← hr l hl, ← hZ l hl]
    field_simp
    ring
  -- W₀² = r₀ K − 1 near l, differentiated
  have heq : (fun l => (d.K l * d.X l) ^ 2) =ᶠ[nhds l] fun l => r₀ * d.K l - 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hl] with x hx
    have hKx : d.K x ≠ 0 := (K_pos hreg x).ne'
    rw [← hr x hx]
    field_simp
    ring
  have h0 : HasDerivAt (fun l => (d.K l * d.X l) ^ 2)
      (2 * (d.K l * d.X l) * (2 * Z₀ - r₀)) l := by
    have := hW.pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at this
    exact this
  have h1 := h0.deriv
  rw [heq.deriv_eq] at h1
  have h2 : HasDerivAt (fun x => r₀ * d.K x - 1) (r₀ * (2 * d.k l * deriv d.k l)) l :=
    ((hasDerivAt_K hreg l).const_mul r₀).sub_const 1
  rw [h2.deriv] at h1
  -- h1 : r₀ * DK = 2 W₀ (2Z₀ − r₀)
  have hDK : deriv d.K l = 2 * (d.K l * d.X l) * (2 * Z₀ - r₀) / r₀ := by
    rw [(hasDerivAt_K hreg l).deriv]
    field_simp
    linarith
  rw [hDK]
  have hsq : (d.K l * d.X l) ^ 2 = r₀ * d.K l - 1 := by
    rw [← hr l hl]
    field_simp
    ring
  field_simp
  linear_combination (4 * (2 * Z₀ - r₀) ^ 2) * hsq

theorem movingLaw_of_invariants (h : MovingInvariants) : MovingLaw := by
  intro d a b hab hV hreg hric hrows hG hK
  obtain ⟨c, e, hce, hsub, hinv⟩ := h d a b hab hV hreg hric hrows hG hK
  refine ⟨c, e, hce, hsub, ?_⟩
  rcases hinv with ⟨r₀, Z₀, hrZ⟩ | ⟨r, α, β, hlaw⟩
  · exact invariant_law hV hreg (fun l hl => hric l (hsub hl)) (fun l hl => (hrZ l hl).1)
      (fun l hl => (hrZ l hl).2)
  · exact ⟨fun x => (x - r) ^ 2 * (α * x + β), Or.inr ⟨r, α, β, fun x => rfl⟩, hlaw⟩

theorem constantState_of_invariants (h : ConstantInvariants) : ConstantState := by
  intro d a b hab hV hreg hric hrows hG hk
  obtain ⟨c, e, hce, hsub, T₀, hT⟩ := h d a b hab hV hreg hric hrows hG hk
  obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo c e := ⟨(c + e) / 2, by constructor <;> linarith⟩
  refine ⟨y, hsub hy, ?_⟩
  have hkd : DifferentiableOn ℝ d.k (Ioo a b) :=
    ((k_contDiff hreg).differentiable (by simp)).differentiableOn
  have hkc : ∀ l ∈ Ioo c e, d.k l = d.k y := fun l hl =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hkd
      (fun l hl => hk l hl) (hsub hl) (hsub hy)
  have heq : d.τ =ᶠ[nhds y] fun _ => T₀ + d.c.I - d.c.b / d.k y ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with l hl
    have h1 : d.T l = d.τ l - d.c.I + d.c.b / d.K l := rfl
    have h2 : d.K l = d.k y ^ 2 := by rw [K_eq]; simp only [hkc l hl]
    rw [hT l hl, h2] at h1
    linarith
  rw [heq.deriv_eq, deriv_const]

end QS.RankTransverse
