module

public import QS.Defs.AngularAction
public import QS.Defs.MagneticTime
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Module

/-! Magnetic lines meet `K` orbits on a leaf of nonzero phase speed
(`statements/NonzeroPairingJoin.md`). No strength variation is used:
only the joint chart of the leaf and the orbit clause of the action.

* `chart_point`, `chart_field_direction`: in a joint chart `B / F` is a constant vector `β` of
  angle space (both Boozer rows constant).
* `chart_independent`: `a ≠ 0` makes `β` independent of the orbit direction `k = ε(N, M)`.
* `exists_trajectory_reparam`: a curve with velocity `B / G`, `0 < G ≤ C`, is a reparametrized
  magnetic trajectory defined for all times.
* `lines_meet_orbits`: the straight lines of `β` and `k` through two points meet. -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology Set
open scoped ContDiff

/-- Cramer's rule in a plane, in vector form. -/
theorem cramer_plane (n b x y : E3) :
    inner ℝ n (cross b y) • x - inner ℝ n (cross b x) • y - inner ℝ n (cross x y) • b =
      -(inner ℝ b (cross x y)) • n := by
  apply E3.ext3 <;>
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum3,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring

/-- Three vectors orthogonal to `n ≠ 0` have zero determinant, in identity form. -/
theorem det_plane (n b x y : E3) :
    inner ℝ b (cross x y) * inner ℝ n n =
      inner ℝ n (cross x y) * inner ℝ b n + inner ℝ b (cross n y) * inner ℝ x n +
        inner ℝ b (cross x n) * inner ℝ y n := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The cross product of two vectors in terms of a third. -/
theorem cross_normal (n x y : E3) :
    inner ℝ n n • cross x y =
      inner ℝ n (cross x y) • n + inner ℝ x n • cross n y - inner ℝ y n • cross n x := by
  apply E3.ext3 <;>
  · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum3,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring

/-- The double cross product. -/
theorem cross_cross_self (x y : E3) :
    cross x (cross x y) = inner ℝ x y • x - inner ℝ x x • y := by
  apply E3.ext3 <;>
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum3,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring

/-- Two independent vectors orthogonal to `n ≠ 0` have a cross product with nonzero normal
part. -/
theorem chart_normal_ne_zero {n x y : E3} (hn : n ≠ 0) (hxn : inner ℝ x n = 0)
    (hyn : inner ℝ y n = 0) (hind : ∀ α β : ℝ, α • x + β • y = 0 → α = 0 ∧ β = 0) :
    inner ℝ n (cross x y) ≠ 0 := by
  have hm0 : inner ℝ n n ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  intro hj0
  have hcn := cross_normal n x y
  rw [hxn, hyn, hj0, zero_smul, zero_smul, zero_smul, add_zero, sub_zero] at hcn
  have hxy : cross x y = 0 := by
    rcases smul_eq_zero.mp hcn with h | h
    · exact absurd h hm0
    · exact h
  have hcc := cross_cross_self x y
  rw [hxy, cross_zero_right] at hcc
  have h1 := hind (inner ℝ x y) (-(inner ℝ x x))
    (by rw [neg_smul, ← sub_eq_add_neg]; exact hcc.symm)
  have hx0 : x = 0 := by
    have := h1.2
    rw [neg_eq_zero, real_inner_self_eq_norm_sq] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have h2 := hind 1 0 (by rw [hx0]; simp)
  exact one_ne_zero h2.1

/-- A vector orthogonal to `n ≠ 0` in terms of two others (Cramer's rule in the plane). -/
theorem tangent_combination {n x y z : E3} (hn : n ≠ 0) (hxn : inner ℝ x n = 0)
    (hyn : inner ℝ y n = 0) (hzn : inner ℝ z n = 0) :
    inner ℝ n (cross x y) • z = inner ℝ n (cross z y) • x - inner ℝ n (cross z x) • y := by
  have hm0 : inner ℝ n n ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hdet : inner ℝ z (cross x y) = 0 := by
    have := det_plane n z x y
    rw [hzn, hxn, hyn] at this
    simp only [mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hm0
  have hcr := cramer_plane n z x y
  rw [hdet, neg_zero, zero_smul, sub_eq_zero] at hcr
  exact hcr.symm

/-- Pointwise algebra of a joint chart: with both Boozer rows constant, `B / F` has the
constant coordinates `(cφ, -cθ) / (bθ cφ - bφ cθ)` in the coordinate vectors `X₁, X₂`. -/
theorem chart_point {b n x y : E3} {bθ bφ cθ cφ : ℝ} (hb : b ≠ 0) (hn : n ≠ 0)
    (hbn : inner ℝ b n = 0) (hxn : inner ℝ x n = 0) (hyn : inner ℝ y n = 0)
    (hind : ∀ α β : ℝ, α • x + β • y = 0 → α = 0 ∧ β = 0)
    (hbx : inner ℝ b x = bθ) (hby : inner ℝ b y = bφ)
    (hcx : inner ℝ n (cross b x) = cθ * inner ℝ n n)
    (hcy : inner ℝ n (cross b y) = cφ * inner ℝ n n) :
    bθ * cφ - bφ * cθ ≠ 0 ∧
      (cφ / (bθ * cφ - bφ * cθ)) • x + (-cθ / (bθ * cφ - bφ * cθ)) • y =
        (inner ℝ b b)⁻¹ • b := by
  set m := inner ℝ n n with hm
  set j := inner ℝ n (cross x y) with hj
  have hm0 : m ≠ 0 := by
    rw [hm, real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hF0 : inner ℝ b b ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  -- the three tangent vectors are coplanar
  have hdet : inner ℝ b (cross x y) = 0 := by
    have := det_plane n b x y
    rw [hbn, hxn, hyn] at this
    simp only [mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hm0
  -- Cramer: m (cφ x - cθ y) = j b
  have hcr := cramer_plane n b x y
  rw [hdet, hcx, hcy, neg_zero, zero_smul] at hcr
  -- j ≠ 0 by independence of the coordinate vectors
  have hj0 : j ≠ 0 := chart_normal_ne_zero hn hxn hyn hind
  -- pairing with b: m D = j F
  have hD : m * (bθ * cφ - bφ * cθ) = j * inner ℝ b b := by
    have := congrArg (fun v => inner ℝ v b) hcr
    simp only [inner_sub_left, inner_smul_left, inner_zero_left, RCLike.conj_to_real] at this
    rw [real_inner_comm b x, real_inner_comm b y, hbx, hby] at this
    linear_combination this
  have hD0 : bθ * cφ - bφ * cθ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hD
    exact mul_ne_zero hj0 hF0 hD.symm
  refine ⟨hD0, ?_⟩
  -- solve for b
  have hb' : b = (m / j) • (cφ • x - cθ • y) := by
    have h2 : j • b = m • (cφ • x - cθ • y) := by
      rw [smul_sub, smul_smul, smul_smul, mul_comm m cφ, mul_comm m cθ]
      have := hcr
      rw [sub_eq_zero] at this
      exact this.symm
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ hj0, one_smul]
  have hcoef : (inner ℝ b b)⁻¹ * (m / j) = 1 / (bθ * cφ - bφ * cθ) := by
    field_simp
    linear_combination hD
  calc (cφ / (bθ * cφ - bφ * cθ)) • x + (-cθ / (bθ * cφ - bφ * cθ)) • y
      = (1 / (bθ * cφ - bφ * cθ)) • (cφ • x - cθ • y) := by module
    _ = ((inner ℝ b b)⁻¹ * (m / j)) • (cφ • x - cθ • y) := by rw [hcoef]
    _ = (inner ℝ b b)⁻¹ • b := by rw [mul_smul, ← hb']

/-- Points of a chart lie on its leaf. -/
theorem chart_mem {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) : X u ∈ V ∧ s (X u) = t := by
  have : X u ∈ Set.range X := ⟨u, rfl⟩
  rw [hX.range_eq] at this
  exact this

/-- The derivative of a chart is tangent to the leaf. -/
theorem chart_tangent {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) {t : ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) (u w : ℝ × ℝ) :
    inner ℝ (fderiv ℝ X u w) (gradient s (X u)) = 0 := by
  have hx := (chart_mem hX u).1
  have hXd : Differentiable ℝ X := hX.contDiff.differentiable (by simp)
  have hsd : DifferentiableAt ℝ s (X u) :=
    (band.label.smooth.differentiableOn (by simp)).differentiableAt
      (band.label.isOpen.mem_nhds hx)
  rw [real_inner_comm, ← fderiv_eq_inner_gradient]
  have hsX : s ∘ X = fun _ => t := funext fun u => (chart_mem hX u).2
  have hc := fderiv_comp u hsd (hXd u)
  have h0 : fderiv ℝ (fun _ : ℝ × ℝ => t) u = 0 := by simp
  rw [hsX, h0] at hc
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) hc
  simpa using this.symm

/-- A linear map on the plane in terms of its columns. -/
theorem apply_pair (L : ℝ × ℝ →L[ℝ] E3) (α β : ℝ) :
    L (α, β) = α • L (1, 0) + β • L (0, 1) := by
  have he : ((α, β) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [he, map_add, map_smul, map_smul]

/-- The columns of the derivative of a chart are independent. -/
theorem chart_columns {S : Set E3} {B : E3 → E3} {s : E3 → ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart S B s X) (u : ℝ × ℝ) (α β : ℝ)
    (h : α • fderiv ℝ X u (1, 0) + β • fderiv ℝ X u (0, 1) = 0) : α = 0 ∧ β = 0 := by
  rw [← apply_pair] at h
  have := hX.immersion u (h.trans (map_zero _).symm)
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- Every vector orthogonal to `∇s` at a point of a chart is a value of its derivative. -/
theorem chart_tangent_surj {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) {t : ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) (u : ℝ × ℝ) {z : E3}
    (hz : inner ℝ z (gradient s (X u)) = 0) : ∃ w, fderiv ℝ X u w = z := by
  set n := gradient s (X u)
  have hn : n ≠ 0 := band.label.regular _ (chart_mem hX u).1
  have hj := chart_normal_ne_zero hn (chart_tangent band hX u (1, 0))
    (chart_tangent band hX u (0, 1)) (chart_columns hX u)
  have hc := tangent_combination hn (chart_tangent band hX u (1, 0))
    (chart_tangent band hX u (0, 1)) hz
  refine ⟨(inner ℝ n (cross z (fderiv ℝ X u (0, 1))) / inner ℝ n
      (cross (fderiv ℝ X u (1, 0)) (fderiv ℝ X u (0, 1))),
    -inner ℝ n (cross z (fderiv ℝ X u (1, 0))) / inner ℝ n
      (cross (fderiv ℝ X u (1, 0)) (fderiv ℝ X u (0, 1)))), ?_⟩
  rw [apply_pair]
  have hz' : z = (inner ℝ n (cross (fderiv ℝ X u (1, 0)) (fderiv ℝ X u (0, 1))))⁻¹ •
      (inner ℝ n (cross z (fderiv ℝ X u (0, 1))) • fderiv ℝ X u (1, 0) -
        inner ℝ n (cross z (fderiv ℝ X u (1, 0))) • fderiv ℝ X u (0, 1)) := by
    rw [← hc, smul_smul, inv_mul_cancel₀ hj, one_smul]
  conv_rhs => rw [hz']
  module

/-- In a joint chart `B / F` is a constant vector of angle space. -/
theorem chart_field_direction {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) {t : ℝ} {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) :
    ∃ β : ℝ × ℝ, ∀ u, fderiv ℝ X u β = (strengthSq B (X u))⁻¹ • B (X u) := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := hX.coefficients
  have hV := band.label.isOpen
  have hXV : ∀ u, X u ∈ V ∧ s (X u) = t := fun u => by
    have : X u ∈ Set.range X := ⟨u, rfl⟩
    rw [hX.range_eq] at this
    exact this
  have hXd : Differentiable ℝ X := hX.contDiff.differentiable (by simp)
  have hsd : ∀ x ∈ V, DifferentiableAt ℝ s x := fun x hx =>
    (band.label.smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  have hpoint : ∀ u, bθ * cφ - bφ * cθ ≠ 0 ∧
      (cφ / (bθ * cφ - bφ * cθ)) • fderiv ℝ X u (1, 0) +
        (-cθ / (bθ * cφ - bφ * cθ)) • fderiv ℝ X u (0, 1) =
        (inner ℝ (B (X u)) (B (X u)))⁻¹ • B (X u) := by
    intro u
    have hx := (hXV u).1
    have hn : gradient s (X u) ≠ 0 := band.label.regular _ hx
    have hnn : ‖gradient s (X u)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    have htan : ∀ w, inner ℝ (fderiv ℝ X u w) (gradient s (X u)) = 0 := by
      intro w
      rw [real_inner_comm, ← fderiv_eq_inner_gradient]
      have hsX : s ∘ X = fun _ => t := funext fun u => (hXV u).2
      have hc := fderiv_comp u (hsd _ hx) (hXd u)
      have h0 : fderiv ℝ (fun _ : ℝ × ℝ => t) u = 0 := by simp
      rw [hsX, h0] at hc
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) hc
      simpa using this.symm
    obtain ⟨hb1, hc1⟩ := h1 u
    obtain ⟨hb2, hc2⟩ := h2 u
    rw [div_eq_iff hnn] at hc1 hc2
    rw [← real_inner_self_eq_norm_sq] at hc1 hc2
    refine chart_point (band.equilibrium.nonzero _ hx) hn (band.label.tangent _ hx)
      (htan _) (htan _) ?_ hb1 hb2 hc1 hc2
    intro α β hαβ
    have : fderiv ℝ X u (α, β) = 0 := by
      have he : ((α, β) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [he, map_add, map_smul, map_smul]
      exact hαβ
    have := hX.immersion u (this.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  set D := bθ * cφ - bφ * cθ
  refine ⟨(cφ / D, -cθ / D), fun u => ?_⟩
  have he : ((cφ / D, -cθ / D) : ℝ × ℝ) =
      (cφ / D) • ((1 : ℝ), (0 : ℝ)) + (-cθ / D) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [he, map_add, map_smul, map_smul, (hpoint u).2, strengthSq, real_inner_self_eq_norm_sq]

/-- On a leaf with `a ≠ 0`, the constant direction of `B / F` is independent of the direction of
the `K` orbits. -/
theorem chart_independent {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {t : ℝ} (ha : a t ≠ 0)
    {X : ℝ × ℝ → E3} (hX : IsJointChart (leaf V s t) B s X) {β k : ℝ × ℝ}
    (hβ : ∀ u, fderiv ℝ X u β = (strengthSq B (X u))⁻¹ • B (X u))
    (hk : ∀ u, K (X u) = fderiv ℝ X u k) :
    β.1 * k.2 - β.2 * k.1 ≠ 0 := by
  intro hdet
  have hx : X 0 ∈ V ∧ s (X 0) = t := by
    have : X 0 ∈ Set.range X := ⟨0, rfl⟩
    rw [hX.range_eq] at this
    exact this
  set x := X 0
  set b := B x
  set n := gradient s x
  set F := strengthSq B x
  have hb : b ≠ 0 := band.equilibrium.nonzero _ hx.1
  have hn : n ≠ 0 := band.label.regular _ hx.1
  have hbn : inner ℝ b n = 0 := band.label.tangent _ hx.1
  have hF : F ≠ 0 := by
    simp only [F, strengthSq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  -- the relations `kᵢ β = βᵢ k` hold in angle space
  have hrel : ∀ i : Fin 2, (if i = 0 then k.2 else k.1) • ((F⁻¹ • b : E3)) =
      (if i = 0 then β.2 else β.1) • K x := by
    intro i
    have hv : (if i = 0 then k.2 else k.1) • β = (if i = 0 then β.2 else β.1) • k := by
      fin_cases i <;> ext <;> simp <;> linarith
    have := congrArg (fderiv ℝ X 0) hv
    rw [map_smul, map_smul, hβ 0, ← hk 0] at this
    exact this
  -- `β ≠ 0`
  have hβ0 : β ≠ 0 := by
    intro h0
    have := hβ 0
    rw [h0, map_zero] at this
    exact hb (by
      have h' := this.symm
      rcases smul_eq_zero.mp h' with h | h
      · exact absurd (inv_eq_zero.mp h) hF
      · exact h)
  -- hence `⟪K, n × b⟫ = 0`
  have hKnb : inner ℝ (K x) (cross n b) = 0 := by
    have hb0 : inner ℝ (F⁻¹ • b) (cross n b) = 0 := by
      rw [inner_smul_left, real_inner_comm (cross n b) b, inner_cross_self_right]; simp
    have h0 := congrArg (fun v => inner ℝ v (cross n b)) (hrel 0)
    have h1 := congrArg (fun v => inner ℝ v (cross n b)) (hrel 1)
    simp only [inner_smul_left, hb0, mul_zero, RCLike.conj_to_real] at h0 h1
    by_cases h2 : β.2 = 0
    · have h1' : β.1 ≠ 0 := by
        intro h1'
        exact hβ0 (Prod.ext h1' h2)
      simp only [Fin.isValue, one_ne_zero, ite_false] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left h1'
    · simp only [ite_true] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left h2
  -- the decomposition then forces `a = 0`
  have hdec := congrArg (fun v => inner ℝ v (cross n b)) (act.decomposition x hx.1)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hKnb, mul_zero] at hdec
  have hnb2 : inner ℝ (cross n b) (cross n b) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, norm_cross_sq_eq, real_inner_comm, hbn]
    have : ‖n‖ ^ 2 * ‖b‖ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))
    simpa using this
  rw [hx.2] at hdec
  have hbnb : inner ℝ b (cross n b) = 0 := by
    rw [real_inner_comm (cross n b) b]; exact inner_cross_self_right n b
  have : a t * inner ℝ (cross n b) (cross n b) = 0 := by
    have h := hdec
    change 0 = A t * inner ℝ b (cross n b) + a t * inner ℝ (cross n b) (cross n b) at h
    rw [hbnb, mul_zero, zero_add] at h
    exact h.symm
  exact ha ((mul_eq_zero.mp this).resolve_right hnb2)

/-- A curve with velocity `B / G` and `0 < G ≤ C` along it is a reparametrized magnetic
trajectory for all times. -/
theorem exists_trajectory_reparam {V : Set E3} {B : E3 → E3} {G : E3 → ℝ} {c : ℝ → E3}
    (hcV : ∀ τ, c τ ∈ V) (hc : ∀ τ, HasDerivAt c ((G (c τ))⁻¹ • B (c τ)) τ)
    (hGc : Continuous fun τ => G (c τ)) (hGpos : ∀ τ, 0 < G (c τ)) {C : ℝ}
    (hC : ∀ τ, G (c τ) ≤ C) (τ₁ : ℝ) :
    ∃ (γ : ℝ → E3) (σ₁ : ℝ), IsMagneticTrajectory V B univ γ ∧ γ 0 = c 0 ∧ γ σ₁ = c τ₁ := by
  set g : ℝ → ℝ := fun τ => (G (c τ))⁻¹ with hg
  have hgc : Continuous g := hGc.inv₀ fun τ => (hGpos τ).ne'
  set σ : ℝ → ℝ := fun τ => ∫ r in (0 : ℝ)..τ, g r with hσ
  have hσd : ∀ τ, HasDerivAt σ (g τ) τ := fun τ =>
    (hgc.integral_hasStrictDerivAt 0 τ).hasDerivAt
  have hσc : Continuous σ := continuous_iff_continuousAt.mpr fun τ => (hσd τ).continuousAt
  have hCpos : 0 < C := lt_of_lt_of_le (hGpos 0) (hC 0)
  have hglow : ∀ τ, C⁻¹ ≤ g τ := fun τ => inv_anti₀ (hGpos τ) (hC τ)
  have hmono : StrictMono σ := strictMono_of_deriv_pos fun τ => by
    rw [(hσd τ).deriv]; exact inv_pos.mpr (hGpos τ)
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have hmono2 : Monotone fun τ => σ τ - τ * C⁻¹ := by
    have hd : ∀ τ, HasDerivAt (fun τ => σ τ - τ * C⁻¹) (g τ - 1 * C⁻¹) τ := fun τ =>
      (hσd τ).sub ((hasDerivAt_id τ).mul_const C⁻¹)
    apply monotone_of_deriv_nonneg (fun τ => (hd τ).differentiableAt)
    intro τ
    rw [(hd τ).deriv]
    linarith [hglow τ]
  have htop : Tendsto σ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (inv_pos.mpr hCpos))
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    have := hmono2 hτ
    simp only [hσ0, zero_mul, sub_zero] at this
    simp only [id]
    linarith
  have hbot : Tendsto σ atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.atBot_mul_const (inv_pos.mpr hCpos))
    filter_upwards [eventually_le_atBot 0] with τ hτ
    have := hmono2 hτ
    simp only [hσ0, zero_mul, sub_zero] at this
    simp only [id]
    linarith
  have hsurj : Function.Surjective σ := hσc.surjective htop hbot
  set Θ := StrictMono.orderIsoOfSurjective σ hmono hsurj
  have hΘ : ∀ τ, Θ τ = σ τ := fun τ => rfl
  set θ : ℝ → ℝ := ⇑Θ.symm with hθ
  have hθc : Continuous θ := Θ.symm.continuous
  have hσθ : ∀ y, σ (θ y) = y := fun y => by rw [← hΘ]; exact Θ.apply_symm_apply y
  have hθσ : ∀ τ, θ (σ τ) = τ := fun τ => by rw [← hΘ]; exact Θ.symm_apply_apply τ
  have hθd : ∀ y, HasDerivAt θ (G (c (θ y))) y := by
    intro y
    have := HasDerivAt.of_local_left_inverse hθc.continuousAt (hσd (θ y))
      (inv_ne_zero (hGpos (θ y)).ne') (Eventually.of_forall hσθ)
    simpa [hg] using this
  refine ⟨fun y => c (θ y), σ τ₁, ?_, by have h0 := hθσ 0; rw [hσ0] at h0; simp only [h0], by simp only [hθσ]⟩
  have hγd : ∀ y, HasDerivAt (fun y => c (θ y)) (B (c (θ y))) y := by
    intro y
    have := (hc (θ y)).scomp y (hθd y)
    rwa [smul_smul, mul_inv_cancel₀ (hGpos (θ y)).ne', one_smul] at this
  exact
    { isOpen := isOpen_univ
      interval := ordConnected_univ
      nonempty := univ_nonempty
      interior := fun y _ => hcV (θ y)
      velocity := fun y _ => (hγd y).hasDerivWithinAt }

/-- On a leaf with `a ≠ 0`, the magnetic line through any point meets the `K` orbit of any other
point at a finite magnetic time. In the joint chart `B/F` is a constant vector `β` and the orbit
direction is `k = ε(N, M)`; `a ≠ 0` makes `β` and `k` independent, so the two straight lines in
angle space meet, and the line of `B/F` is a reparametrized magnetic trajectory. -/
theorem lines_meet_orbits {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {t : ℝ} (ht : t ∈ I) (ha : a t ≠ 0)
    {y z : E3} (hy : y ∈ leaf V s t) (hz : z ∈ leaf V s t) :
    ∃ (J : Set ℝ) (γ : ℝ → E3) (τ₁ w : ℝ), IsMagneticTrajectory V B J γ ∧ 0 ∈ J ∧ τ₁ ∈ J ∧
      γ 0 = y ∧ γ τ₁ = Φ w z := by
  obtain ⟨X, M, N, b, hrep⟩ := angles t ht
  have hX := hrep.1
  obtain ⟨ε, -, horb⟩ := act.orbit t ht X M N b hrep
  set k : ℝ × ℝ := ε • ((N : ℝ), (M : ℝ)) with hk
  have hK : ∀ u, K (X u) = fderiv ℝ X u k := fun u => (horb u).1
  have hΦ : ∀ u, ∀ v : ℝ, Φ v (X u) = X (u + v • k) := fun u => (horb u).2
  obtain ⟨β, hβ⟩ := chart_field_direction band hX
  have hdet := chart_independent band act ha hX hβ hK
  have hrange : Set.range X = leaf V s t := hX.range_eq
  obtain ⟨uy, rfl⟩ : y ∈ Set.range X := hrange ▸ hy
  obtain ⟨uz, rfl⟩ : z ∈ Set.range X := hrange ▸ hz
  -- the two straight lines meet
  set d := uz - uy
  set Dt := β.1 * k.2 - β.2 * k.1
  set τ₁ := (d.1 * k.2 - k.1 * d.2) / Dt
  set w := (β.2 * d.1 - β.1 * d.2) / Dt
  have hmeet : uy + τ₁ • β = uz + w • k := by
    have hd : uz = uy + d := by simp [d]
    rw [hd]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, τ₁, w]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, τ₁, w]
      field_simp
      ring
  -- the line of `B / F` through `y`
  have hV := band.label.isOpen
  have hXd : Differentiable ℝ X := hX.contDiff.differentiable (by simp)
  set c : ℝ → E3 := fun τ => X (uy + τ • β) with hc
  have hcS : ∀ τ, c τ ∈ leaf V s t := fun τ => hrange ▸ ⟨_, rfl⟩
  have hcd : ∀ τ, HasDerivAt c ((strengthSq B (c τ))⁻¹ • B (c τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => uy + τ • β) β τ := by
      simpa using ((hasDerivAt_id τ).smul_const β).const_add uy
    have := (hXd (uy + τ • β)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [hβ] at this
    exact this
  have hFcont : ContinuousOn (strengthSq B) V := by
    have := band.equilibrium.field_smooth.continuousOn
    exact (continuous_norm.comp_continuousOn this).pow 2
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun τ => (hcd τ).continuousAt
  have hGc : Continuous fun τ => strengthSq B (c τ) :=
    hFcont.comp_continuous hcc fun τ => (hcS τ).1
  have hGpos : ∀ τ, 0 < strengthSq B (c τ) := fun τ => by
    simp only [strengthSq]
    exact pow_pos (norm_pos_iff.mpr (band.equilibrium.nonzero _ (hcS τ).1)) 2
  obtain ⟨C, hC⟩ := (band.label.compact t ht).bddAbove_image
    (hFcont.mono fun x hx => hx.1)
  have hCb : ∀ τ, strengthSq B (c τ) ≤ C := fun τ => hC ⟨c τ, hcS τ, rfl⟩
  obtain ⟨γ, σ₁, hγ, hγ0, hγ1⟩ :=
    exists_trajectory_reparam (fun τ => (hcS τ).1) hcd hGc hGpos hCb τ₁
  refine ⟨univ, γ, σ₁, w, hγ, mem_univ _, mem_univ _, ?_, ?_⟩
  · rw [hγ0]; simp [c]
  · rw [hγ1, hΦ]
    simp only [c, hmeet]

end NonzeroJoin

end QS
