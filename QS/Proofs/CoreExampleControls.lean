module

public import QS.Proofs.CoreExampleRankOneFill
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The two rank-one controls as axisymmetric primitives (`QS.CoreExample.Axi`):
`vertAxi.psi = verticalPrimitive`, `radAxi.psi = radialPrimitive`. Both satisfy Grad–Shafranov
`4 t Ψ_tt + Ψ_zz = t` (so `p = p₀ - Ψ`), vanish to first order on `Γ`, and have the axial
Hessians `v ↦ v₂ e_z` and `v ↦ (v·x) x` of rank one. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

noncomputable section

/-- The coefficients of `Ψ_v`. -/
def vertAxi : Axi where
  c0 t := (t - 1) ^ 4
  c1 t := t / 2 - 24 * t * (t - 1) ^ 2
  c2 t := 48 * t ^ 2 - 32 * t
  c3 t := -64 / 5 * t
  d0 t := 4 * (t - 1) ^ 3
  d1 t := 1 / 2 - 24 * ((t - 1) ^ 2 + 2 * t * (t - 1))
  d2 t := 96 * t - 32
  d3 _ := -64 / 5
  e0 t := 12 * (t - 1) ^ 2
  e1 t := -24 * (6 * t - 4)
  e2 _ := 96
  e3 _ := 0

/-- The coefficients of `Ψ_r`. -/
def radAxi : Axi where
  c0 t := (t - 1) ^ 2 / 8 + 3 / 2 * ((t ^ 2 / 2 + t) * log t - 5 * t ^ 2 / 4 + t + 1 / 4)
  c1 t := -3 * (t * log t - t + 1)
  c2 _ := 1
  c3 _ := 0
  d0 t := (t - 1) / 4 + 3 / 2 * ((t + 1) * log t + 2 - 2 * t)
  d1 t := -3 * log t
  d2 _ := 0
  d3 _ := 0
  e0 t := 1 / 4 + 3 / 2 * (log t + t⁻¹ - 1)
  e1 t := -3 * t⁻¹
  e2 _ := 0
  e3 _ := 0

theorem vertAxi_psi : vertAxi.psi = verticalPrimitive := by
  funext x
  simp only [Axi.psi, vertAxi, verticalPrimitive]
  ring

theorem radAxi_psi : radAxi.psi = radialPrimitive := by
  funext x
  simp only [Axi.psi, radAxi, radialPrimitive]
  ring

/-! ### Derivatives -/

theorem hasDerivAt_poly_id (t : ℝ) : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t

theorem vertAxi_good : vertAxi.Good where
  c_deriv t _ := by
    have hi := hasDerivAt_id' t
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((hi.sub_const 1).pow 4).congr_deriv (by norm_num [vertAxi] <;> ring)
    · exact ((hi.div_const 2).sub ((hi.const_mul 24).mul ((hi.sub_const 1).pow 2))).congr_deriv
        (by norm_num [vertAxi] <;> ring)
    · exact (((hi.pow 2).const_mul 48).sub (hi.const_mul 32)).congr_deriv (by norm_num [vertAxi] <;> ring)
    · exact (hi.const_mul (-64 / 5)).congr_deriv (by simp [vertAxi])
  d_deriv t _ := by
    have hi := hasDerivAt_id' t
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (((hi.sub_const 1).pow 3).const_mul 4).congr_deriv (by norm_num [vertAxi] <;> ring)
    · exact ((((hi.sub_const 1).pow 2).add ((hi.const_mul 2).mul (hi.sub_const 1))).const_mul
        24 |>.const_sub (1 / 2)).congr_deriv (by norm_num [vertAxi] <;> ring)
    · exact ((hi.const_mul 96).sub_const 32).congr_deriv (by simp [vertAxi])
    · exact (hasDerivAt_const t (-64 / 5 : ℝ)).congr_deriv (by simp [vertAxi])
  c_smooth := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [vertAxi]; exact ContDiff.contDiffOn (by fun_prop))
  d_smooth := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [vertAxi]; exact ContDiff.contDiffOn (by fun_prop))

theorem vertAxi_gs : vertAxi.GS where
  gs0 t _ := by simp only [vertAxi]; ring
  gs1 t _ := by simp only [vertAxi]; ring
  gs2 t _ := by simp only [vertAxi]; ring
  gs3 _ _ := rfl

theorem contDiffOn_log_Ioi : ContDiffOn ℝ ∞ log (Set.Ioi 0) :=
  Real.contDiffOn_log.mono fun _ hx => ne_of_gt hx

theorem radAxi_good : radAxi.Good where
  c_deriv t ht := by
    have hi := hasDerivAt_id' t
    have hl := Real.hasDerivAt_log ht.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((((hi.sub_const 1).pow 2).div_const 8).add
        (((((((hi.pow 2).div_const 2).add hi).mul hl).sub ((hi.pow 2).const_mul 5 |>.div_const 4)).add
          hi |>.add_const (1 / 4)).const_mul (3 / 2))).congr_deriv ?_
      norm_num [radAxi]
      field_simp
      ring
    · refine (((hi.mul hl).sub hi |>.add_const 1).const_mul (-3)).congr_deriv ?_
      norm_num [radAxi]
      field_simp
      ring
    · exact (hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp [radAxi])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [radAxi])
  d_deriv t ht := by
    have hi := hasDerivAt_id' t
    have hl := Real.hasDerivAt_log ht.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (((hi.sub_const 1).div_const 4).add
        ((((hi.add_const 1).mul hl).add_const 2 |>.sub (hi.const_mul 2)).const_mul
          (3 / 2))).congr_deriv ?_
      norm_num [radAxi]
      field_simp
      ring
    · exact (hl.const_mul (-3)).congr_deriv (by simp [radAxi])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [radAxi])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [radAxi])
  c_smooth := by
    have hl := contDiffOn_log_Ioi
    have hi : ContDiffOn ℝ ∞ (fun t : ℝ => t) (Set.Ioi 0) := contDiffOn_id
    refine ⟨?_, ?_, contDiffOn_const, contDiffOn_const⟩
    · simp only [radAxi]
      exact (((hi.sub contDiffOn_const).pow 2).div_const 8).add
        (contDiffOn_const.mul ((((((hi.pow 2).div_const 2).add hi).mul hl).sub
          (contDiffOn_const.mul (hi.pow 2) |>.div_const 4)).add hi |>.add contDiffOn_const))
    · simp only [radAxi]
      exact contDiffOn_const.mul (((hi.mul hl).sub hi).add contDiffOn_const)
  d_smooth := by
    have hl := contDiffOn_log_Ioi
    have hi : ContDiffOn ℝ ∞ (fun t : ℝ => t) (Set.Ioi 0) := contDiffOn_id
    refine ⟨?_, ?_, contDiffOn_const, contDiffOn_const⟩
    · simp only [radAxi]
      exact ((hi.sub contDiffOn_const).div_const 4).add (contDiffOn_const.mul
        ((((hi.add contDiffOn_const).mul hl).add contDiffOn_const).sub (contDiffOn_const.mul hi)))
    · simp only [radAxi]
      exact contDiffOn_const.mul hl

theorem radAxi_gs : radAxi.GS where
  gs0 t ht := by
    simp only [radAxi]
    field_simp
    ring
  gs1 t ht := by
    simp only [radAxi]
    field_simp
    ring
  gs2 t _ := by simp only [radAxi]; ring
  gs3 _ _ := rfl

/-! ### The axial Hessians -/

theorem vertical_hessian {x : E3} (hx : x ∈ Γ) :
    primitiveRank verticalPrimitive x = 1 ∧
      ∀ v : E3, primitiveHessian verticalPrimitive x v = inner ℝ v north • north := by
  have hH : ∀ v : E3, primitiveHessian verticalPrimitive x v = inner ℝ v north • north := by
    intro v
    rw [← vertAxi_psi, Axi.primitiveHessian_axis vertAxi_good (by simp [vertAxi]) hx, inner_eq3]
    apply ext3 <;> simp [vertAxi, north]
  refine ⟨finrank_range_line (n := north) (by simp [north]) (fun v => ⟨inner ℝ v north, hH v⟩)
    ⟨north, ?_⟩, hH⟩
  rw [hH, real_inner_self_eq_norm_sq, norm_sq_eq3]
  simp [north]

theorem radial_hessian {x : E3} (hx : x ∈ Γ) :
    primitiveRank radialPrimitive x = 1 ∧
      ∀ v : E3, primitiveHessian radialPrimitive x v = inner ℝ v (id x) • id x := by
  have hq : x 0 ^ 2 + x 1 ^ 2 = 1 := hx.1
  have hz : x 2 = 0 := hx.2
  have hH : ∀ v : E3, primitiveHessian radialPrimitive x v = inner ℝ v x • x := by
    intro v
    rw [← radAxi_psi, Axi.primitiveHessian_axis radAxi_good (by simp [radAxi]) hx, inner_eq3]
    apply ext3 <;> simp [radAxi, hz] <;> ring
  refine ⟨finrank_range_line (n := x) (ne_zero_of_mem_Γ hx) (fun v => ⟨inner ℝ v x, hH v⟩)
    ⟨x, ?_⟩, hH⟩
  rw [hH, real_inner_self_eq_norm_sq, norm_sq_eq3, hz, hq]
  simp

/-! ### Signatures, for `PrimitiveRanks` and the controls of the rank-one branch -/

/-- A projection Hessian `v ↦ (v·n) n` of rank one, with `n ⊥ K`, has signature `(1, 1)`. -/
theorem hasPrimitiveSignature_of_projection {Ψ : E3 → ℝ} {n : E3 → E3}
    (hn : ∀ x ∈ Γ, primitiveRank Ψ x = 1 ∧
      ∀ v : E3, primitiveHessian Ψ x v = inner ℝ v (n x) • n x)
    (hK : ∀ x ∈ Γ, inner ℝ (cross north x) (n x) = 0) :
    HasPrimitiveSignature Γ (cross north) Ψ 1 1 where
  cases := Or.inr (Or.inl rfl)
  sign := Or.inl rfl
  rank := fun x hx => (hn x hx).1
  symmetric := fun x hx u v => by
    rw [(hn x hx).2, (hn x hx).2, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (n x) u, real_inner_comm (n x) v, mul_comm]
  tangent := fun x hx => by rw [(hn x hx).2, hK x hx, zero_smul]
  semidefinite := fun x hx v => by
    rw [(hn x hx).2, real_inner_smul_right, real_inner_comm (n x) v, one_mul]
    exact mul_self_nonneg _
  definite := fun h => absurd h (by norm_num)

theorem hasPrimitiveSignature_vertical :
    HasPrimitiveSignature Γ (cross north) verticalPrimitive 1 1 :=
  hasPrimitiveSignature_of_projection (n := fun _ => north) (fun _ hx => vertical_hessian hx)
    fun x _ => by rw [cross_north_apply, inner_eq3]; simp [north]

theorem hasPrimitiveSignature_radial :
    HasPrimitiveSignature Γ (cross north) radialPrimitive 1 1 :=
  hasPrimitiveSignature_of_projection (n := id) (fun _ hx => radial_hessian hx)
    fun x _ => by rw [cross_north_apply, inner_eq3]; simp; ring

end

end QS.CoreExample
