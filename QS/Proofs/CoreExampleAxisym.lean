module

public import QS.Defs.RankExamples
public import QS.Proofs.RotationExampleFillings
public import QS.Proofs.CoreExampleRanks
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import QS.Lib.FrenetCross

/-! Axisymmetric primitives even in `z`, with coefficients in `t = R²`, and their
rank-one fields `B = (K × ∇Ψ + K)/t` (`QS.FillingExample.rankOneField`).

For `Ψ = c₀(t) + c₁(t) z² + c₂(t) z⁴ + c₃(t) z⁶` (`Axi.psi`) on `t > 0`:

* `gradient_psi`: `∇Ψ = (2 x₀ P, 2 x₁ P, Z)` with `P = Ψ_t`, `Z = Ψ_z`;
* `rankOneField_eq`: `B = ((x₀ Z - x₁)/t, (x₁ Z + x₀)/t, -2P)`;
* `pairing_field`, `cross_field_K`, `decomposition_field`, `tangent_field`, `field_rot`: the
  algebra of `RegularAngularAction` with `A = a = 1`;
* `divergence_field`; under the Grad–Shafranov identity `4 t Ψ_tt + Ψ_zz = t` (`Axi.GS`),
  `curl_field`: `curl B = K`, and `balance_field`: `curl B × B = -∇Ψ`, so `p = p₀ - Ψ`;
* `primitiveHessian_axis`: on the unit circle, if `Ψ_t = 0` there,
  `H v = (4 Ψ_tt (v·x̂) x̂, 2 c₁ v₂ e_z)`. -/

@[expose] public section

namespace QS.CoreExample

open FillingExample RotationExample
open scoped ContDiff

noncomputable section

/-- Coefficients `c`, their first derivatives `d` and second derivatives `e`. -/
structure Axi where
  c0 : ℝ → ℝ
  c1 : ℝ → ℝ
  c2 : ℝ → ℝ
  c3 : ℝ → ℝ
  d0 : ℝ → ℝ
  d1 : ℝ → ℝ
  d2 : ℝ → ℝ
  d3 : ℝ → ℝ
  e0 : ℝ → ℝ
  e1 : ℝ → ℝ
  e2 : ℝ → ℝ
  e3 : ℝ → ℝ

namespace Axi

variable (A : Axi)

/-- The primitive. -/
def psi (x : E3) : ℝ :=
  A.c0 (q x) + A.c1 (q x) * x 2 ^ 2 + A.c2 (q x) * x 2 ^ 4 + A.c3 (q x) * x 2 ^ 6

/-- `Ψ_t`. -/
def P (x : E3) : ℝ :=
  A.d0 (q x) + A.d1 (q x) * x 2 ^ 2 + A.d2 (q x) * x 2 ^ 4 + A.d3 (q x) * x 2 ^ 6

/-- `Ψ_z`. -/
def Z (x : E3) : ℝ :=
  2 * A.c1 (q x) * x 2 + 4 * A.c2 (q x) * x 2 ^ 3 + 6 * A.c3 (q x) * x 2 ^ 5

/-- `Ψ_tt`. -/
def Pt (x : E3) : ℝ :=
  A.e0 (q x) + A.e1 (q x) * x 2 ^ 2 + A.e2 (q x) * x 2 ^ 4 + A.e3 (q x) * x 2 ^ 6

/-- `Ψ_tz`. -/
def Pz (x : E3) : ℝ :=
  2 * A.d1 (q x) * x 2 + 4 * A.d2 (q x) * x 2 ^ 3 + 6 * A.d3 (q x) * x 2 ^ 5

/-- `Ψ_zz`. -/
def Zz (x : E3) : ℝ :=
  2 * A.c1 (q x) + 12 * A.c2 (q x) * x 2 ^ 2 + 30 * A.c3 (q x) * x 2 ^ 4

/-- The explicit rank-one field. -/
def field (x : E3) : E3 :=
  !₂[(x 0 * A.Z x - x 1) / q x, (x 1 * A.Z x + x 0) / q x, -2 * A.P x]

/-- Derivatives and smoothness of the coefficients on `t > 0`. -/
structure Good : Prop where
  c_deriv : ∀ t : ℝ, 0 < t → HasDerivAt A.c0 (A.d0 t) t ∧ HasDerivAt A.c1 (A.d1 t) t ∧
    HasDerivAt A.c2 (A.d2 t) t ∧ HasDerivAt A.c3 (A.d3 t) t
  d_deriv : ∀ t : ℝ, 0 < t → HasDerivAt A.d0 (A.e0 t) t ∧ HasDerivAt A.d1 (A.e1 t) t ∧
    HasDerivAt A.d2 (A.e2 t) t ∧ HasDerivAt A.d3 (A.e3 t) t
  c_smooth : ContDiffOn ℝ ∞ A.c0 (Set.Ioi 0) ∧ ContDiffOn ℝ ∞ A.c1 (Set.Ioi 0) ∧
    ContDiffOn ℝ ∞ A.c2 (Set.Ioi 0) ∧ ContDiffOn ℝ ∞ A.c3 (Set.Ioi 0)
  d_smooth : ContDiffOn ℝ ∞ A.d0 (Set.Ioi 0) ∧ ContDiffOn ℝ ∞ A.d1 (Set.Ioi 0) ∧
    ContDiffOn ℝ ∞ A.d2 (Set.Ioi 0) ∧ ContDiffOn ℝ ∞ A.d3 (Set.Ioi 0)

/-- The Grad–Shafranov identity `4 t Ψ_tt + Ψ_zz = t`, coefficient by coefficient. -/
structure GS : Prop where
  gs0 : ∀ t : ℝ, 0 < t → 4 * t * A.e0 t + 2 * A.c1 t = t
  gs1 : ∀ t : ℝ, 0 < t → 4 * t * A.e1 t + 12 * A.c2 t = 0
  gs2 : ∀ t : ℝ, 0 < t → 4 * t * A.e2 t + 30 * A.c3 t = 0
  gs3 : ∀ t : ℝ, 0 < t → A.e3 t = 0

end Axi

/-! ### First derivatives -/

theorem d3_cq {c d : ℝ → ℝ} {x : E3} (hc : HasDerivAt c (d (q x)) (q x)) :
    HasFDerivAt (fun y => c (q y)) (lin3 (2 * x 0 * d (q x)) (2 * x 1 * d (q x)) 0) x :=
  d3_congr (d3_comp hc (hasFDerivAt_q x)) (by ring) (by ring) (by ring)

theorem d3_zpow (n : ℕ) (x : E3) :
    HasFDerivAt (fun y : E3 => y 2 ^ n) (lin3 0 0 (n * x 2 ^ (n - 1))) x :=
  d3_congr (d3_comp (hasDerivAt_pow n (x 2)) (hasFDerivAt_coord2 x)) (by ring) (by ring)
    (by ring)

theorem d3_const_mul {f : E3 → ℝ} {x : E3} {a b c : ℝ} (k : ℝ) (hf : HasFDerivAt f (lin3 a b c) x) :
    HasFDerivAt (fun y => k * f y) (lin3 (k * a) (k * b) (k * c)) x :=
  d3_congr (d3_mul (hasFDerivAt_lin3_const k x) hf) (by ring) (by ring) (by ring)

namespace Axi

variable {A : Axi} {x : E3}

theorem hasFDerivAt_psi (hA : A.Good) (hx : 0 < q x) :
    HasFDerivAt A.psi (lin3 (2 * x 0 * A.P x) (2 * x 1 * A.P x) (A.Z x)) x := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.c_deriv _ hx
  have h := d3_add (d3_add (d3_add (d3_cq h0) (d3_mul (d3_cq h1) (d3_zpow 2 x)))
    (d3_mul (d3_cq h2) (d3_zpow 4 x))) (d3_mul (d3_cq h3) (d3_zpow 6 x))
  refine d3_congr h ?_ ?_ ?_ <;> simp only [P, Z] <;> norm_num <;> ring

theorem hasFDerivAt_P (hA : A.Good) (hx : 0 < q x) :
    HasFDerivAt A.P (lin3 (2 * x 0 * A.Pt x) (2 * x 1 * A.Pt x) (A.Pz x)) x := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.d_deriv _ hx
  have h := d3_add (d3_add (d3_add (d3_cq h0) (d3_mul (d3_cq h1) (d3_zpow 2 x)))
    (d3_mul (d3_cq h2) (d3_zpow 4 x))) (d3_mul (d3_cq h3) (d3_zpow 6 x))
  refine d3_congr h ?_ ?_ ?_ <;> simp only [Pt, Pz] <;> norm_num <;> ring

theorem hasFDerivAt_Z (hA : A.Good) (hx : 0 < q x) :
    HasFDerivAt A.Z (lin3 (2 * x 0 * A.Pz x) (2 * x 1 * A.Pz x) (A.Zz x)) x := by
  obtain ⟨_, h1, h2, h3⟩ := hA.c_deriv _ hx
  have h := d3_add (d3_add (d3_mul (d3_const_mul 2 (d3_cq h1)) (hasFDerivAt_coord2 x))
    (d3_mul (d3_const_mul 4 (d3_cq h2)) (d3_zpow 3 x)))
    (d3_mul (d3_const_mul 6 (d3_cq h3)) (d3_zpow 5 x))
  refine d3_congr h ?_ ?_ ?_ <;> simp only [Pz, Zz] <;> norm_num <;> ring

theorem gradient_psi (hA : A.Good) (hx : 0 < q x) :
    gradient A.psi x = !₂[2 * x 0 * A.P x, 2 * x 1 * A.P x, A.Z x] :=
  gradient_of_lin3 (hasFDerivAt_psi hA hx)

theorem isOpen_qpos : IsOpen {x : E3 | 0 < q x} :=
  isOpen_lt continuous_const continuous_q

theorem gradient_psi_eventually (hA : A.Good) (hx : 0 < q x) :
    gradient A.psi =ᶠ[nhds x] fun y => !₂[2 * y 0 * A.P y, 2 * y 1 * A.P y, A.Z y] :=
  Filter.eventually_of_mem (isOpen_qpos.mem_nhds hx) fun _ hy => gradient_psi hA hy

/-! ### The field -/

theorem rankOneField_eq (hA : A.Good) (hx : 0 < q x) : rankOneField A.psi x = A.field x := by
  have hq : q x ≠ 0 := hx.ne'
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  simp only [rankOneField]
  rw [gradient_psi hA hx, cross_north_apply]
  apply ext3 <;>
    simp only [field, cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1,
      vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul] <;> field_simp <;> (try rw [hqd]) <;> ring

theorem rankOneField_eventually (hA : A.Good) (hx : 0 < q x) :
    rankOneField A.psi =ᶠ[nhds x] A.field :=
  Filter.eventually_of_mem (isOpen_qpos.mem_nhds hx) fun _ hy => rankOneField_eq hA hy

theorem pairing_field (hx : q x ≠ 0) : inner ℝ (A.field x) (cross north x) = 1 := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [cross_north_apply, inner_eq3]
  simp only [field, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqd]; ring

theorem cross_field_K (hx : q x ≠ 0) :
    cross (A.field x) (cross north x) = !₂[2 * x 0 * A.P x, 2 * x 1 * A.P x, A.Z x] := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [cross_north_apply]
  apply ext3 <;>
    simp only [field, cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1,
      vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2] <;> field_simp <;> rw [hqd] <;> ring

theorem tangent_field (hx : q x ≠ 0) :
    inner ℝ (A.field x) !₂[2 * x 0 * A.P x, 2 * x 1 * A.P x, A.Z x] = 0 := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [inner_eq3]
  simp only [field, vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  field_simp
  rw [hqd]; ring

theorem decomposition_field (hx : q x ≠ 0) :
    ‖A.field x‖ ^ 2 • cross north x =
      (1 : ℝ) • A.field x +
        (1 : ℝ) • cross !₂[2 * x 0 * A.P x, 2 * x 1 * A.P x, A.Z x] (A.field x) := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [norm_sq_eq3, cross_north_apply]
  apply ext3 <;>
    simp only [field, cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1,
      vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul] <;> field_simp <;> rw [hqd] <;> ring

theorem field_ne_zero (hx : q x ≠ 0) : A.field x ≠ 0 := by
  intro h
  have := pairing_field (A := A) hx
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

theorem P_rot (v : ℝ) (x : E3) : A.P (rotatePoint 0 north v x) = A.P x := by
  simp only [P, q_rot, rotatePoint_apply2]

theorem Z_rot (v : ℝ) (x : E3) : A.Z (rotatePoint 0 north v x) = A.Z x := by
  simp only [Z, q_rot, rotatePoint_apply2]

theorem psi_rot (v : ℝ) (x : E3) : A.psi (rotatePoint 0 north v x) = A.psi x := by
  simp only [psi, q_rot, rotatePoint_apply2]

theorem field_rot (v : ℝ) (x : E3) :
    A.field (rotatePoint 0 north v x) = rotateVector north v (A.field x) := by
  rw [rotateVector_north]
  simp only [field]
  rw [P_rot, Z_rot, q_rot]
  apply ext3 <;> simp only [vec3_apply0, vec3_apply1, vec3_apply2, rotatePoint_apply0,
    rotatePoint_apply1, rotatePoint_apply2, fin3_apply0, fin3_apply1, fin3_apply2] <;> ring

/-! ### Second derivatives -/

theorem curl_congr {F G : E3 → E3} (h : F =ᶠ[nhds x] G) : curl F x = curl G x := by
  simp only [curl, partialDeriv, h.fderiv_eq]

theorem divergence_congr {F G : E3 → E3} (h : F =ᶠ[nhds x] G) :
    divergence F x = divergence G x := by
  simp only [divergence, partialDeriv, h.fderiv_eq]

theorem hasFDerivAt_field0 (hA : A.Good) (hx : 0 < q x) :
    HasFDerivAt (fun y => (y 0 * A.Z y - y 1) / q y)
      (lin3 (((1 * A.Z x + x 0 * (2 * x 0 * A.Pz x)) * q x - (x 0 * A.Z x - x 1) * (2 * x 0)) /
          q x ^ 2)
        (((x 0 * (2 * x 1 * A.Pz x) - 1) * q x - (x 0 * A.Z x - x 1) * (2 * x 1)) / q x ^ 2)
        ((x 0 * A.Zz x) * q x / q x ^ 2)) x := by
  have h := d3_div (d3_sub (d3_mul (hasFDerivAt_coord0 x) (hasFDerivAt_Z hA hx))
    (hasFDerivAt_coord1 x)) (hasFDerivAt_q x) hx.ne'
  refine d3_congr h ?_ ?_ ?_ <;> ring

theorem hasFDerivAt_field1 (hA : A.Good) (hx : 0 < q x) :
    HasFDerivAt (fun y => (y 1 * A.Z y + y 0) / q y)
      (lin3 (((x 1 * (2 * x 0 * A.Pz x) + 1) * q x - (x 1 * A.Z x + x 0) * (2 * x 0)) / q x ^ 2)
        (((1 * A.Z x + x 1 * (2 * x 1 * A.Pz x)) * q x - (x 1 * A.Z x + x 0) * (2 * x 1)) /
          q x ^ 2)
        ((x 1 * A.Zz x) * q x / q x ^ 2)) x := by
  have h := d3_div (d3_add (d3_mul (hasFDerivAt_coord1 x) (hasFDerivAt_Z hA hx))
    (hasFDerivAt_coord0 x)) (hasFDerivAt_q x) hx.ne'
  refine d3_congr h ?_ ?_ ?_ <;> ring

theorem hasFDerivAt_field2 (hA : A.Good) (hx : 0 < q x) :
    HasFDerivAt (fun y => -2 * A.P y)
      (lin3 (-2 * (2 * x 0 * A.Pt x)) (-2 * (2 * x 1 * A.Pt x)) (-2 * A.Pz x)) x :=
  d3_const_mul (-2) (hasFDerivAt_P hA hx)

theorem divergence_field (hA : A.Good) (hx : 0 < q x) : divergence A.field x = 0 := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hq := hx.ne'
  show divergence (fun y => (!₂[(y 0 * A.Z y - y 1) / q y, (y 1 * A.Z y + y 0) / q y,
    -2 * A.P y] : E3)) x = 0
  rw [divergence_vec3 (hasFDerivAt_field0 hA hx) (hasFDerivAt_field1 hA hx)
    (hasFDerivAt_field2 hA hx)]
  field_simp
  rw [hqd]; ring

theorem GS.identity (hG : A.GS) (hx : 0 < q x) : 4 * q x * A.Pt x + A.Zz x = q x := by
  have h0 := hG.gs0 _ hx
  have h1 := hG.gs1 _ hx
  have h2 := hG.gs2 _ hx
  have h3 := hG.gs3 _ hx
  simp only [Pt, Zz]
  linear_combination h0 + x 2 ^ 2 * h1 + x 2 ^ 4 * h2 + 4 * q x * x 2 ^ 6 * h3

theorem curl_field (hA : A.Good) (hG : A.GS) (hx : 0 < q x) :
    curl A.field x = cross north x := by
  have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  have hq := hx.ne'
  have hgs := hG.identity hx
  show curl (fun y => (!₂[(y 0 * A.Z y - y 1) / q y, (y 1 * A.Z y + y 0) / q y,
    -2 * A.P y] : E3)) x = cross north x
  rw [curl_vec3 (hasFDerivAt_field0 hA hx) (hasFDerivAt_field1 hA hx)
    (hasFDerivAt_field2 hA hx), cross_north_apply]
  apply ext3
  · simp only [vec3_apply0, fin3_apply0]
    field_simp
    linear_combination (-(x 1)) * hgs
  · simp only [vec3_apply1, fin3_apply1]
    field_simp
    linear_combination (x 0) * hgs
  · simp only [vec3_apply2, fin3_apply2]
    field_simp
    rw [hqd]; ring

theorem balance_field (hA : A.Good) (hG : A.GS) (hx : 0 < q x) :
    cross (curl A.field x) (A.field x) = -!₂[2 * x 0 * A.P x, 2 * x 1 * A.P x, A.Z x] := by
  rw [curl_field hA hG hx, ← cross_field_K hx.ne', cross_swap]

/-! ### Smoothness -/

theorem contDiffOn_cq {c : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ c (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (fun y => c (q y)) {x : E3 | 0 < q x} :=
  hc.comp (contDiff_q ∞).contDiffOn fun _ hy => hy

theorem contDiffOn_psi (hA : A.Good) : ContDiffOn ℝ ∞ A.psi {x : E3 | 0 < q x} := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.c_smooth
  have hz := (contDiff_coord ∞ 2).contDiffOn (s := {x : E3 | 0 < q x})
  exact (((contDiffOn_cq h0).add ((contDiffOn_cq h1).mul (hz.pow 2))).add
    ((contDiffOn_cq h2).mul (hz.pow 4))).add ((contDiffOn_cq h3).mul (hz.pow 6))

theorem contDiffOn_P (hA : A.Good) : ContDiffOn ℝ ∞ A.P {x : E3 | 0 < q x} := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.d_smooth
  have hz := (contDiff_coord ∞ 2).contDiffOn (s := {x : E3 | 0 < q x})
  exact (((contDiffOn_cq h0).add ((contDiffOn_cq h1).mul (hz.pow 2))).add
    ((contDiffOn_cq h2).mul (hz.pow 4))).add ((contDiffOn_cq h3).mul (hz.pow 6))

theorem contDiffOn_Z (hA : A.Good) : ContDiffOn ℝ ∞ A.Z {x : E3 | 0 < q x} := by
  obtain ⟨_, h1, h2, h3⟩ := hA.c_smooth
  have hz := (contDiff_coord ∞ 2).contDiffOn (s := {x : E3 | 0 < q x})
  exact ((contDiffOn_const.mul (contDiffOn_cq h1)).mul hz |>.add
    ((contDiffOn_const.mul (contDiffOn_cq h2)).mul (hz.pow 3))).add
    ((contDiffOn_const.mul (contDiffOn_cq h3)).mul (hz.pow 5))

theorem contDiffOn_field (hA : A.Good) : ContDiffOn ℝ ∞ A.field {x : E3 | 0 < q x} := by
  have hq : ∀ x ∈ {x : E3 | 0 < q x}, q x ≠ 0 := fun x hx => ne_of_gt hx
  have h0 := (contDiff_coord ∞ 0).contDiffOn (s := {x : E3 | 0 < q x})
  have h1 := (contDiff_coord ∞ 1).contDiffOn (s := {x : E3 | 0 < q x})
  have hQ := (contDiff_q ∞).contDiffOn (s := {x : E3 | 0 < q x})
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun x : E3 => (x 0 * A.Z x - x 1) / q x) _
    exact ((h0.mul (contDiffOn_Z hA)).sub h1).div hQ hq
  · show ContDiffOn ℝ ∞ (fun x : E3 => (x 1 * A.Z x + x 0) / q x) _
    exact ((h1.mul (contDiffOn_Z hA)).add h0).div hQ hq
  · show ContDiffOn ℝ ∞ (fun x : E3 => -2 * A.P x) _
    exact contDiffOn_const.mul (contDiffOn_P hA)

/-! ### On the unit circle -/

theorem P_on_Γ (hd0 : A.d0 1 = 0) (hx : x ∈ Γ) : A.P x = 0 := by
  simp [P, hx.1, hx.2, hd0]

theorem Z_on_Γ (hx : x ∈ Γ) : A.Z x = 0 := by
  simp [Z, hx.2]

theorem psi_on_Γ (hc0 : A.c0 1 = 0) (hx : x ∈ Γ) : A.psi x = 0 := by
  simp [psi, hx.1, hx.2, hc0]

theorem field_on_Γ (hd0 : A.d0 1 = 0) (hx : x ∈ Γ) : A.field x = cross north x := by
  rw [cross_north_apply]
  simp [field, P_on_Γ hd0 hx, Z_on_Γ hx, hx.1]

theorem gradient_psi_on_Γ (hA : A.Good) (hd0 : A.d0 1 = 0) (hx : x ∈ Γ) :
    gradient A.psi x = 0 := by
  have hq : 0 < q x := by rw [hx.1]; exact one_pos
  rw [gradient_psi hA hq, P_on_Γ hd0 hx, Z_on_Γ hx]
  simp

/-- The Hessian on the unit circle when `Ψ_t = 0` there. -/
theorem primitiveHessian_axis (hA : A.Good) (hd0 : A.d0 1 = 0) (hx : x ∈ Γ) (v : E3) :
    primitiveHessian A.psi x v =
      !₂[4 * A.e0 1 * x 0 * (x 0 * v 0 + x 1 * v 1), 4 * A.e0 1 * x 1 * (x 0 * v 0 + x 1 * v 1),
        2 * A.c1 1 * v 2] := by
  have hq : 0 < q x := by rw [hx.1]; exact one_pos
  unfold primitiveHessian
  rw [(gradient_psi_eventually hA hq).fderiv_eq]
  have hP := hasFDerivAt_P hA hq
  have h0 := d3_mul (d3_const_mul 2 (hasFDerivAt_coord0 x)) hP
  have h1 := d3_mul (d3_const_mul 2 (hasFDerivAt_coord1 x)) hP
  rw [fderiv_vec3_apply h0 h1 (hasFDerivAt_Z hA hq) v]
  have hPx := P_on_Γ hd0 hx
  have hPz : A.Pz x = 0 := by simp [Pz, hx.2]
  have hPt : A.Pt x = A.e0 1 := by simp [Pt, hx.1, hx.2]
  have hZz : A.Zz x = 2 * A.c1 1 := by simp [Zz, hx.1, hx.2]
  rw [hPx, hPz, hPt, hZz]
  apply ext3 <;> simp <;> ring

end Axi

end

end QS.CoreExample
