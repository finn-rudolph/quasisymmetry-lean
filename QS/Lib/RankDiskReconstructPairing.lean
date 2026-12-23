module

public import QS.Lib.RankDiskReconstructFlat
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrameAxis
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The covariant pairing on the actual jets, and the tangent and curl pivots.

In the moving variables the covariant equations (`covariant_x`, `covariant_y`) read
`⟪B/F, ∂ₓX⟫ + Λ z/F = ρ ∂ₓH̃/F` and `⟪B/F, ∂_z X⟫ - Λ x/F = ρ ∂_z H̃/F` (`pairing_x`,
`pairing_y`; the shear `y = z - s x`). On the jets the left sides are `E₁`, `E₂` of the actual
shape (with the frame link `jet_velocity` for `B/F` and the source induction for `Λ`), and the
right sides have vanishing jets since the multiplier `ρ` is flat at the axis
(`jet_multiplier_flat`, `RankDiskReconstructFlat`). Hence `E₁`, `E₂` vanish through degree
four (`pairing_of_velocity`), which gives the tangent pivot `x E₁ + z E₂ = 0` and the curl
pivot `∂ₓE₂ - ∂_z E₁ = 0` in the needed degrees. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

variable {Wl : ℝ → Set (ℝ × ℝ)}

/-! ### More jet bookkeeping -/

theorem JetEq.axial_mul {N : ℕ} {P : Poly} {F : ℝ × ℝ × ℝ → ℝ} (c : ℝ → ℝ) (h : JetEq N P F) :
    JetEq N (axial c * P) (fun x => c x.1 * F x) := by
  unfold JetEq at *
  rw [jetPoly_axial_mul, ← mul_sub]
  exact h.mul_left _

theorem JetEq.refl (N : ℕ) (F : ℝ × ℝ × ℝ → ℝ) : JetEq N (jetPoly F N) F := by
  unfold JetEq
  rw [sub_self]
  exact HighOrder.zero _

theorem jetPoly_snd_mul (hs : Slices Wl) {F : ℝ × ℝ × ℝ → ℝ} (hF : SmoothSl Wl F) (N : ℕ) :
    jetPoly (fun x => x.2.2 * F x) (N + 1) = v * jetPoly F N :=
  poly_ext fun i j => by
    rcases j with _ | j
    · rw [cf_v_mul_zero, cf_jetPoly]
      split_ifs
      · funext l
        exact jet_snd_mul_zero (hs.isOpen l) (hs.center l) (hF l) i
      · rfl
    · rw [cf_v_mul_succ, cf_jetPoly, cf_jetPoly]
      by_cases h : i + j ≤ N
      · rw [if_pos (by omega), if_pos h]
        funext l
        exact jet_snd_mul_succ (hs.isOpen l) (hs.center l) (hF l) i j
      · rw [if_neg (by omega), if_neg h]

theorem jetPoly_fst_mul (hs : Slices Wl) {F : ℝ × ℝ × ℝ → ℝ} (hF : SmoothSl Wl F) (N : ℕ) :
    jetPoly (fun x => x.2.1 * F x) (N + 1) = u * jetPoly F N :=
  poly_ext fun i j => by
    rcases i with _ | i
    · rw [cf_u_mul_zero, cf_jetPoly]
      split_ifs
      · funext l
        exact jet_fst_mul_zero (hs.isOpen l) (hs.center l) (hF l) j
      · rfl
    · rw [cf_u_mul_succ, cf_jetPoly, cf_jetPoly]
      by_cases h : i + j ≤ N
      · rw [if_pos (by omega), if_pos h]
        funext l
        exact jet_fst_mul_succ (hs.isOpen l) (hs.center l) (hF l) i j
      · rw [if_neg (by omega), if_neg h]

theorem JetEq.snd_mul (hs : Slices Wl) {N : ℕ} {P : Poly} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : SmoothSl Wl F) (h : JetEq N P F) : JetEq (N + 1) (v * P) (fun x => x.2.2 * F x) := by
  unfold JetEq at *
  rw [jetPoly_snd_mul hs hF, ← mul_sub]
  exact (highOrder_v.mul h).of_le (by omega)

theorem JetEq.fst_mul (hs : Slices Wl) {N : ℕ} {P : Poly} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : SmoothSl Wl F) (h : JetEq N P F) : JetEq (N + 1) (u * P) (fun x => x.2.1 * F x) := by
  unfold JetEq at *
  rw [jetPoly_fst_mul hs hF, ← mul_sub]
  exact (highOrder_u.mul h).of_le (by omega)

theorem SmoothSl.fst : SmoothSl Wl (fun x : ℝ × ℝ × ℝ => x.2.1) := fun _ => contDiffOn_fst

theorem SmoothSl.snd : SmoothSl Wl (fun x : ℝ × ℝ × ℝ => x.2.2) := fun _ => contDiffOn_snd

theorem SmoothSl.axial_mul {F : ℝ × ℝ × ℝ → ℝ} (c : ℝ → ℝ) (hF : SmoothSl Wl F) :
    SmoothSl Wl (fun x => c x.1 * F x) := fun l => by
  show ContDiffOn ℝ ∞ (fun z => c l * F (l, z)) (Wl l)
  exact contDiffOn_const.mul (hF l)

/-! ### The multiplier -/

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-! ### The covariant pairing in the moving variables -/

theorem inner_frame (hd : IsStrengthDisk V B p d) (l : ℝ) (a b : E3) :
    inner ℝ a b = inner ℝ a (deriv d.axis l) * inner ℝ b (deriv d.axis l) +
      inner ℝ a (Frenet.normal d.axis l) * inner ℝ b (Frenet.normal d.axis l) +
      inner ℝ a (Frenet.binormal d.axis l) * inner ℝ b (Frenet.binormal d.axis l) := by
  have hs := Frame.frame_sum hd.smooth_axis hd.unit_speed hd.curvature_pos l b
  calc inner ℝ a b = inner ℝ a (inner ℝ b (deriv d.axis l) • deriv d.axis l +
        inner ℝ b (Frenet.normal d.axis l) • Frenet.normal d.axis l +
        inner ℝ b (Frenet.binormal d.axis l) • Frenet.binormal d.axis l) := by rw [← hs]
    _ = _ := by
      simp only [inner_add_right, inner_smul_right]
      ring

/-- The metric of `(N/k, kL, T)` on frame components is the inner product. -/
theorem metric_frame (hd : IsStrengthDisk V B p d) (l : ℝ) (a b : E3) :
    (d.data.K l)⁻¹ * (Frenet.curvature d.axis l * inner ℝ a (Frenet.normal d.axis l)) *
        (Frenet.curvature d.axis l * inner ℝ b (Frenet.normal d.axis l)) +
      d.data.K l * (inner ℝ a (Frenet.binormal d.axis l) / Frenet.curvature d.axis l) *
        (inner ℝ b (Frenet.binormal d.axis l) / Frenet.curvature d.axis l) +
      inner ℝ a (deriv d.axis l) * inner ℝ b (deriv d.axis l) = inner ℝ a b := by
  rw [inner_frame hd l a b]
  have hk := (hd.curvature_pos l).ne'
  simp only [Data.K, Disk.data]
  field_simp
  ring

theorem movingField_eq (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    movingField d (l, z) = invStrength (l, z) • B (d.X (l, d.unshear (l, z))) := by
  have hu : ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
  have hvel := hd.velocity _ hu
  have hpos : 0 < 1 + z.1 := hd.strength_pos (d.unshear (l, z)) hz
  have e : (d.unshear (l, z)).1 = z.1 := rfl
  rw [e] at hvel
  rw [hvel, smul_smul, invStrength]
  show movingField d (l, z) = (((1 + z.1) ^ 2)⁻¹ * (1 + z.1) ^ 2) • movingField d (l, z)
  rw [inv_mul_cancel₀ (pow_pos hpos 2).ne', one_smul]

theorem partial_H_x (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) : partialAlong (1, 0) (d.H ∘ d.unshear) (l, z) =
      d.Hx (d.unshear (l, z)) - d.tilt l * d.Hy (d.unshear (l, z)) :=
  fderiv_shear_x (d.tilt l) (base_isOpen d) hd.H_smooth hz

theorem partial_H_z (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) : partialAlong (0, 1) (d.H ∘ d.unshear) (l, z) =
      d.Hy (d.unshear (l, z)) :=
  fderiv_shear_z (d.tilt l) (base_isOpen d) hd.H_smooth hz

/-- The `x` pairing: `⟪B/F, ∂ₓX⟫ + Λ z/F = ρ ∂ₓH̃/F`. -/
theorem pairing_x (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    inner ℝ (movingField d (l, z)) (fderiv ℝ (chartMoving d l) z (1, 0)) +
        z.2 * ((d.Λ ∘ d.unshear) (l, z) * invStrength (l, z)) =
      multMoving d (l, z) * (partialAlong (1, 0) (d.H ∘ d.unshear) (l, z) * invStrength (l, z)) := by
  have hu : ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
  have hx := hd.covariant_x _ hu
  have hy := hd.covariant_y _ hu
  rw [partial_H_x hd hz, fderiv_chartMoving hd hz, movingField_eq hd hz]
  set D := fderiv ℝ d.X (l, d.unshear (l, z))
  have e : ((0 : ℝ), ((1 : ℝ), (0 : ℝ)).1, ((1 : ℝ), (0 : ℝ)).2 - d.tilt l * ((1 : ℝ), (0 : ℝ)).1) =
      ((0 : ℝ), (1 : ℝ), (0 : ℝ)) - d.tilt l • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [e, map_sub, map_smul, inner_smul_left, inner_sub_right, inner_smul_right]
  have hXx : d.Xx (l, d.unshear (l, z)) = D (0, 1, 0) := rfl
  have hXy : d.Xy (l, d.unshear (l, z)) = D (0, 0, 1) := rfl
  rw [hXx] at hx
  rw [hXy] at hy
  rw [hx, hy]
  simp only [Disk.unshear, multMoving, Function.comp, RCLike.conj_to_real]
  ring

/-- The `z` pairing: `⟪B/F, ∂_z X⟫ - Λ x/F = ρ ∂_z H̃/F`. -/
theorem pairing_z (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    inner ℝ (movingField d (l, z)) (fderiv ℝ (chartMoving d l) z (0, 1)) -
        z.1 * ((d.Λ ∘ d.unshear) (l, z) * invStrength (l, z)) =
      multMoving d (l, z) * (partialAlong (0, 1) (d.H ∘ d.unshear) (l, z) * invStrength (l, z)) := by
  have hu : ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
  have hy := hd.covariant_y _ hu
  rw [partial_H_z hd hz, fderiv_chartMoving hd hz, movingField_eq hd hz]
  set D := fderiv ℝ d.X (l, d.unshear (l, z))
  have e : ((0 : ℝ), ((0 : ℝ), (1 : ℝ)).1, ((0 : ℝ), (1 : ℝ)).2 - d.tilt l * ((0 : ℝ), (1 : ℝ)).1) =
      ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp
  rw [e, inner_smul_left]
  have hXy : d.Xy (l, d.unshear (l, z)) = D (0, 0, 1) := rfl
  rw [hXy] at hy
  rw [hy]
  simp only [Disk.unshear, multMoving, Function.comp, RCLike.conj_to_real]
  ring

/-! ### `E₁`, `E₂` vanish through degree four -/

theorem flat_mul (hd : IsStrengthDisk V B p d) {G : ℝ × ℝ × ℝ → ℝ}
    (hG : SmoothSl (shearBase d) G) (N : ℕ) :
    JetEq N 0 (fun x => multMoving d x * G x) := by
  have hs := shearSlices hd
  have hρ : SmoothSl (shearBase d) (multMoving d) := fun l => by
    show ContDiffOn ℝ ∞ (fun z => d.ρ (l, d.unshear (l, z))) _
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ))
        (shearBase d l) := by
      show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((l, z.1, z.2 - d.tilt l * z.1) : ℝ × ℝ × ℝ)) _
      fun_prop
    exact hd.multiplier_smooth.comp hc fun z hz => ⟨trivial, hz⟩
  have h0 : JetEq N 0 (multMoving d) := by
    unfold JetEq
    rw [sub_zero]
    exact jet_multiplier_flat hd N
  have := h0.mul hs hρ hG (JetEq.refl N G)
  rwa [zero_mul] at this

/-- `E₁` and `E₂` of the actual shape vanish through degree four. -/
theorem pairing_of_velocity (hd : IsStrengthDisk V B p d)
    (hv : Close 5 (actualField d) (d.data.velocity (actualShape d)))
    (hl : HighOrder 4 (actualLambda d - d.data.lambda)) :
    HighOrder 5 (d.data.E₁ (actualShape d)) ∧ HighOrder 5 (d.data.E₂ (actualShape d)) := by
  simp only [Data.E₁, Data.E₂]
  generalize d.data.velocity (actualShape d) = W at hv ⊢
  obtain ⟨hvN, hvL, hvT⟩ := hv
  simp only [actualField] at hvN hvL hvT
  have hs := shearSlices hd
  have snN := normal_smooth hd
  have snL := binormal_smooth hd
  have snT := tangent_smooth hd
  have hfN : SmoothSl (shearBase d) (fieldN d) := fieldN_smooth hd
  have hfL : SmoothSl (shearBase d) (fieldL d) := fieldL_smooth hd
  have hfT : SmoothSl (shearBase d) (fieldT d) := fieldT_smooth hd
  have hR : SmoothSl (shearBase d) invStrength := fun l =>
    (invStrength_smooth l).mono fun z hz => hd.strength_pos (d.unshear (l, z)) hz
  have hLs : SmoothSl (shearBase d) (d.Λ ∘ d.unshear) := sheared_smooth hd.lambda_smooth
  have hHs : SmoothSl (shearBase d) (d.H ∘ d.unshear) := sheared_smooth hd.H_smooth
  have sp : ∀ (v : ℝ × ℝ) (F : ℝ × ℝ × ℝ → ℝ), SmoothSl (shearBase d) F →
      SmoothSl (shearBase d) (partialAlong v F) := fun v F hF =>
    partialAlong_smooth (Wl := shearBase d) hs.isOpen hF v
  -- jets of the field components through degree four
  have jf : ∀ (F : ℝ × ℝ × ℝ → ℝ) (P : Poly), HighOrder 5 (P - jetPoly F 4) → JetEq 4 P F :=
    fun F P h => by
      unfold JetEq
      have := h.neg
      rwa [neg_sub] at this
  -- jets of the partial derivatives of the components
  have jx : ∀ F, SmoothSl (shearBase d) F → JetEq 4 (du (jetPoly F 5)) (partialAlong (1, 0) F) :=
    fun F hF => by
      rw [jetPoly_du hs.isOpen hs.center hF 4]
      exact JetEq.refl _ _
  have jz : ∀ F, SmoothSl (shearBase d) F → JetEq 4 (dv (jetPoly F 5)) (partialAlong (0, 1) F) :=
    fun F hF => by
      rw [jetPoly_dv hs.isOpen hs.center hF 4]
      exact JetEq.refl _ _
  -- the source term `Λ/F`
  have hLam : JetEq 3 (d.data.lambda * Data.invF) (fun x => (d.Λ ∘ d.unshear) x * invStrength x) :=
    JetEq.mul hs hLs hR (by
      unfold JetEq
      exact hl) jetPoly_invStrength
  have hLR := hLs.mul hR
  have cN := hfN.axial_mul (fun l => (d.data.K l)⁻¹)
  have cL := hfL.axial_mul d.data.K
  -- the metric part, for a direction `w` with partial derivatives `pN pL pT`
  have metricJ : ∀ (X : Triple) (pN pL pT : ℝ × ℝ × ℝ → ℝ), SmoothSl (shearBase d) pN →
      SmoothSl (shearBase d) pL → SmoothSl (shearBase d) pT → JetEq 4 X.N pN → JetEq 4 X.L pL →
      JetEq 4 X.T pT → JetEq 4 (d.data.metric W X)
        (fun x => (d.data.K x.1)⁻¹ * fieldN d x * pN x + d.data.K x.1 * fieldL d x * pL x +
          fieldT d x * pT x) := by
    intro X pN pL pT spN spL spT hN hL hT
    have a1 := ((jf (fieldN d) W.N hvN).axial_mul (fun l => (d.data.K l)⁻¹)).mul hs
      cN spN hN
    have a2 := ((jf (fieldL d) W.L hvL).axial_mul d.data.K).mul hs cL spL hL
    have a3 := (jf (fieldT d) W.T hvT).mul hs hfT spT hT
    have := (a1.add hs (cN.mul spN) (cL.mul spL) a2).add hs
      ((cN.mul spN).add (cL.mul spL)) (hfT.mul spT) a3
    simpa only [Data.metric, mul_assoc] using this
  constructor
  · -- `E₁`
    have hm := metricJ (Xu (actualShape d)) _ _ _ (sp _ _ snN) (sp _ _ snL) (sp _ _ snT)
      (jx _ snN) (jx _ snL) (jx _ snT)
    have hsrc := hLam.snd_mul hs hLR
    have hE := hm.add hs ((cN.mul (sp _ _ snN)).add
      (cL.mul (sp _ _ snL)) |>.add (hfT.mul (sp _ _ snT)))
      (SmoothSl.snd.mul hLR) hsrc
    have hE' := hE.congr hs (G := fun x => multMoving d x *
        (partialAlong (1, 0) (d.H ∘ d.unshear) x * invStrength x)) fun l z hz => by
      simp only [partial_normal hd hz, partial_binormal hd hz, partial_tangent hd hz]
      have hp := pairing_x hd hz
      have hm := metric_frame hd l (movingField d (l, z)) (fderiv ℝ (chartMoving d l) z (1, 0))
      simp only [fieldN, fieldL, fieldT]
      linear_combination hm + hp
    have h0 := flat_mul hd ((sp (1, 0) _ hHs).mul hR) 4
    unfold JetEq at hE' h0
    have := h0.sub hE'
    convert this using 1
    ring
  · -- `E₂`
    have hm := metricJ (Xv (actualShape d)) _ _ _ (sp _ _ snN) (sp _ _ snL) (sp _ _ snT)
      (jz _ snN) (jz _ snL) (jz _ snT)
    have hsrc := hLam.fst_mul hs hLR
    have hE := hm.sub hs ((cN.mul (sp _ _ snN)).add
      (cL.mul (sp _ _ snL)) |>.add (hfT.mul (sp _ _ snT)))
      (SmoothSl.fst.mul hLR) hsrc
    have hE' := hE.congr hs (G := fun x => multMoving d x *
        (partialAlong (0, 1) (d.H ∘ d.unshear) x * invStrength x)) fun l z hz => by
      simp only [partial_normal hd hz, partial_binormal hd hz, partial_tangent hd hz]
      have hp := pairing_z hd hz
      have hm := metric_frame hd l (movingField d (l, z)) (fderiv ℝ (chartMoving d l) z (0, 1))
      simp only [fieldN, fieldL, fieldT]
      linear_combination hm + hp
    have h0 := flat_mul hd ((sp (0, 1) _ hHs).mul hR) 4
    unfold JetEq at hE' h0
    have := h0.sub hE'
    convert this using 1
    ring

/-- The tangent pivot from the pairing. -/
theorem tangent_of_pairing {U : Triple} (h1 : HighOrder 5 (d.data.E₁ U))
    (h2 : HighOrder 5 (d.data.E₂ U)) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → degreePart (u * d.data.E₁ U + v * d.data.E₂ U) m = 0 := by
  intro m _ hm
  refine degreePart_zero_of_highOrder (HighOrder.of_le (by omega : m + 1 ≤ 5) ?_)
  exact (h1.mul_left _).add (h2.mul_left _)

/-- The curl pivot from the pairing. -/
theorem curl_of_pairing {U : Triple} (h1 : HighOrder 5 (d.data.E₁ U))
    (h2 : HighOrder 5 (d.data.E₂ U)) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → d.data.residual U m = 0 := by
  intro m _ hm
  refine degreePart_zero_of_highOrder (HighOrder.of_le (by omega : m - 1 + 1 ≤ 4) ?_)
  exact (highOrder_du h2).sub (highOrder_dv h1)

end

end QS.RankDisk
