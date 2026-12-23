module

public import QS.Proofs.ZeroMomentCore
import QS.Lib.FrenetCross
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.ZeroMomentCurve
import QS.Proofs.ZeroMomentFields
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentPhysics
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! `T(Vλ) = O₂` on the core.

`T(Vλ) = [T, V]λ + V(Tλ)` by the commutator identity. On the core:
* `Tλ = O₃`: `PrimitiveRanks` bounds `|Bλ|` by `C·dist³`, so `Tλ` and its first two
  derivatives vanish there (`fderiv_fderiv_zero_of_cubic`);
* `[T, V] = 0` (`bracket_tangent`, from `bracket_binormal`) and its derivative vanishes
  (`bracket_second_order`). Hence `d(T(Vλ)) = 0`, and `d(B(Vλ)) = 0` since `B = |B| T` and
  `B(Vλ) = 0` there. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

/-! ### A cubic bound kills the second derivative -/

/-- A smooth function bounded by `C‖y - x‖³` near `x` has zero second derivative at `x`. -/
theorem fderiv_fderiv_zero_of_cubic {f : E3 → ℝ} {x : E3} {U W : Set E3} (hU : IsOpen U)
    (hxU : x ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hW : W ∈ 𝓝 x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ W, |f y| ≤ C * ‖y - x‖ ^ 3) :
    fderiv ℝ (fderiv ℝ f) x = 0 := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hxU)
  have hd1 : fderiv ℝ f x = 0 := (hasFDerivAt_zero_of_cubic hW hC hb).fderiv
  have hf0 : f x = 0 := by
    have := hb x (mem_of_mem_nhds hW)
    simp only [sub_self, norm_zero] at this
    norm_num at this
    exact this
  have hD2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hfx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  -- the diagonal vanishes
  have hdiag : ∀ h : E3, fderiv ℝ (fderiv ℝ f) x h h = 0 := by
    intro h
    set Q := fderiv ℝ (fderiv ℝ f) x h h with hQ
    have hp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • h) h t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hpc : Continuous (fun t : ℝ => x + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hUt : {t : ℝ | x + t • h ∈ U} ∈ 𝓝 (0 : ℝ) :=
      hpc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
    have hWt : {t : ℝ | x + t • h ∈ W} ∈ 𝓝 (0 : ℝ) :=
      hpc.continuousAt.preimage_mem_nhds (by simpa using hW)
    set g : ℝ → ℝ := fun t => f (x + t • h) with hg
    set g' : ℝ → ℝ := fun t => fderiv ℝ f (x + t • h) h with hg'
    have hgd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hUt] with t ht
      have hdt : DifferentiableAt ℝ f (x + t • h) :=
        (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
      exact hdt.hasFDerivAt.comp_hasDerivAt t (hp t)
    have hg'd : HasDerivAt g' Q 0 := by
      have h1 := (hD2.comp_hasDerivAt_of_eq 0 (hp 0) (by simp)).clm_apply (hasDerivAt_const 0 h)
      refine h1.congr_deriv ?_
      simp [hQ]
    have hg'0 : g' 0 = 0 := by simp [hg', hd1]
    have hg0 : g 0 = 0 := by simp [hg, hf0]
    -- L'Hôpital: `g t / t² → Q/2`
    have hdiv : Tendsto (fun t => g' t / (2 * t)) (𝓝[≠] 0) (𝓝 (Q / 2)) := by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hg'd).div_const 2
      refine hs.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
      simp only [slope_def_field, hg'0, sub_zero]
      ring
    have hl := HasDerivAt.lhopital_zero_nhdsNE (eventually_nhdsWithin_of_eventually_nhds hgd)
      (eventually_nhdsWithin_of_forall fun t _ => by
        simpa using hasDerivAt_pow 2 t)
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => mul_ne_zero two_ne_zero ht)
      (by
        have hc := (hgd.self_of_nhds).continuousAt.tendsto
        rw [hg0] at hc
        exact hc.mono_left nhdsWithin_le_nhds)
      (by
        have hc : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
          simpa using ((continuous_pow 2).tendsto (0 : ℝ))
        exact hc.mono_left nhdsWithin_le_nhds) hdiv
    -- the cubic bound: `g t / t² → 0`
    have hz : Tendsto (fun t => g t / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have ha : Tendsto (fun t : ℝ => C * ‖h‖ ^ 3 * |t|) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ => C * ‖h‖ ^ 3 * |t|) (𝓝 0) (𝓝 (C * ‖h‖ ^ 3 * |0|)) :=
          (continuous_const.mul continuous_abs).tendsto 0
        simpa using hc.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ ha
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hWt, self_mem_nhdsWithin]
        with t ht (htne : t ≠ 0)
      have ht2 : 0 < t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
      calc |g t| ≤ C * ‖x + t • h - x‖ ^ 3 := hb _ ht
        _ = C * ‖h‖ ^ 3 * |t| * t ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, pow_succ |t| 2, sq_abs]
          ring
    have := tendsto_nhds_unique hl hz
    linarith
  -- polarization with the symmetric second derivative
  ext h k
  have hs := hfx.isSymmSndFDerivAt (by simp) h k
  have hhk := hdiag (h + k)
  simp only [map_add, add_apply, hdiag h, hdiag k] at hhk
  simp only [zero_apply]
  linarith

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- `Tλ = O₃`: the first and second derivatives of `Tλ` vanish on the core. -/
theorem tangent_current_cubic {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (fieldTangent B z)) x = 0 ∧
    fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ (parallelCurrentCoeff B) z (fieldTangent B z))) x =
      0 := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hest := H.zeroRank.estimates
  dsimp only at hest
  obtain ⟨W, hWo, hΓW, -, C, hC, hb⟩ := hest
  have hBc : ContinuousAt (fun z => ‖B z‖) x := (hE.differentiableAt_field hxU).continuousAt.norm
  have hBx : ‖B x‖ = 1 := IsAxisParam.norm_field H.unit hx
  have hnear : ∀ᶠ y in 𝓝 x, (1 : ℝ) / 2 < ‖B y‖ :=
    hBc.eventually (lt_mem_nhds (by show (1 : ℝ) / 2 < ‖B x‖; rw [hBx]; norm_num))
  have hW' : W ∩ {y | (1 : ℝ) / 2 < ‖B y‖} ∈ 𝓝 x :=
    inter_mem (hWo.mem_nhds (hΓW hx)) hnear
  have key : ∀ y ∈ W ∩ {y | (1 : ℝ) / 2 < ‖B y‖},
      |fderiv ℝ (parallelCurrentCoeff B) y (fieldTangent B y)| ≤ (2 * C) * ‖y - x‖ ^ 3 := by
    rintro y ⟨hy, hy2⟩
    have hy2' : (1 : ℝ) / 2 < ‖B y‖ := hy2
    have h := (hb y hy).2
    have hd : Metric.infDist y Γ ≤ ‖y - x‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hx
    have h0 : 0 ≤ Metric.infDist y Γ := Metric.infDist_nonneg
    have hp : Metric.infDist y Γ ^ 3 ≤ ‖y - x‖ ^ 3 := pow_le_pow_left₀ h0 hd 3
    have hp' := mul_le_mul_of_nonneg_left hp hC.le
    have h1 := norm_nonneg (fderiv ℝ Ψ y)
    have h2 := norm_nonneg (fderiv ℝ p y)
    have h3 := norm_nonneg (fderiv ℝ (angularPairing B K) y)
    have h4 := abs_nonneg (magneticDerivative B (strengthSq B) y)
    have h6 := norm_nonneg (boozerField B y - (angularPairing B K y)⁻¹ • K y)
    have hm : |magneticDerivative B (parallelCurrentCoeff B) y| ≤ C * ‖y - x‖ ^ 3 := by
      linarith
    have hT : fderiv ℝ (parallelCurrentCoeff B) y (fieldTangent B y) =
        ‖B y‖⁻¹ * magneticDerivative B (parallelCurrentCoeff B) y := by
      rw [fieldTangent, map_smul, smul_eq_mul]
      rfl
    have hpos : 0 < ‖B y‖ := by linarith
    have hinv : ‖B y‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    rw [hT, abs_mul, abs_of_pos (inv_pos.2 hpos)]
    have hma := abs_nonneg (magneticDerivative B (parallelCurrentCoeff B) y)
    calc ‖B y‖⁻¹ * |magneticDerivative B (parallelCurrentCoeff B) y|
        ≤ 2 * |magneticDerivative B (parallelCurrentCoeff B) y| :=
          mul_le_mul_of_nonneg_right hinv hma
      _ ≤ 2 * (C * ‖y - x‖ ^ 3) := by linarith
      _ = (2 * C) * ‖y - x‖ ^ 3 := by ring
  have hsm : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (parallelCurrentCoeff B) z (fieldTangent B z)) U :=
    contDiffOn_dir hE.contDiffOn_parallelCurrentCoeff (contDiffOn_fieldTangent hE) hE.isOpen
  exact ⟨(hasFDerivAt_zero_of_cubic hW' (by linarith) key).fderiv,
    fderiv_fderiv_zero_of_cubic hE.isOpen hxU hsm hW' (by linarith) key⟩

end Setting

section Frame

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include H hη hlam

/-- `[B, V] = DV·B - DB·V = 0` on the core. -/
theorem bracket_binormal (l : ℝ) :
    fderiv ℝ (Moments.V B) (η l) (B (η l)) - fderiv ℝ B (η l) (Moments.V B (η l)) = 0 := by
  have hk := H.curvature_pos hη
  rw [fderiv_V_field H hη hlam, V_eq H hη, map_smul, fderiv_field_binormal H hη hlam]
  simp only [xf, smul_add, smul_smul]
  rw [mul_div_cancel₀ _ (hk l).ne']
  module

end Frame

/-- `B = |B| T` everywhere. -/
theorem field_eq_norm_smul (B : E3 → E3) (z : E3) : B z = ‖B z‖ • fieldTangent B z := by
  unfold fieldTangent
  rw [smul_smul]
  by_cases h : B z = 0
  · simp [h]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

namespace Setting

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
include H

/-- `[T, V] = DV·T - DT·V = 0` on the core. -/
theorem bracket_tangent {x : E3} (hx : x ∈ Γ) :
    fderiv ℝ (Moments.V B) x (fieldTangent B x) - fderiv ℝ (fieldTangent B) x (Moments.V B x) =
      0 := by
  obtain ⟨η, P, hη⟩ := H.exists_param
  obtain ⟨lam, hlam⟩ := H.exists_current
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hTx : fieldTangent B x = B x := IsAxisParam.fieldTangent_eq H.unit hx
  have hBx : ‖B x‖ = 1 := IsAxisParam.norm_field H.unit hx
  have hN : DifferentiableAt ℝ (fun z => ‖B z‖) x :=
    H.differentiableAt_of_on (hE.field_smooth.norm ℝ hE.nonzero) hx
  have hT : DifferentiableAt ℝ (fieldTangent B) x :=
    H.differentiableAt_of_on (contDiffOn_fieldTangent hE) hx
  -- `DB = d|B| ⊗ T + |B| DT`
  have hDB : HasFDerivAt B (‖B x‖ • fderiv ℝ (fieldTangent B) x +
      (fderiv ℝ (fun z => ‖B z‖) x).smulRight (fieldTangent B x)) x := by
    have h := hN.hasFDerivAt.smul hT.hasFDerivAt
    have he : ((fun z => ‖B z‖) • fieldTangent B) = B :=
      funext fun z => (field_eq_norm_smul B z).symm
    rwa [he] at h
  -- `d|B|(V) = 0` since `dF(V) = 2⟨D_T T, V⟩ = 0`
  have hF : HasFDerivAt (strengthSq B) (‖B x‖ • fderiv ℝ (fun z => ‖B z‖) x +
      ‖B x‖ • fderiv ℝ (fun z => ‖B z‖) x) x := by
    have h := hN.hasFDerivAt.mul hN.hasFDerivAt
    have he : ((fun z => ‖B z‖) * fun z => ‖B z‖) = strengthSq B := funext fun z => by
      simp [strengthSq, sq]
    rwa [he] at h
  have hdN : fderiv ℝ (fun z => ‖B z‖) x (Moments.V B x) = 0 := by
    have h1 := H.fderiv_strength hx (Moments.V B x)
    rw [hF.fderiv] at h1
    have h2 : inner ℝ (fieldCurvature B x) (Moments.V B x) = 0 := by
      rw [real_inner_comm]
      exact inner_cross_self_right _ _
    simp only [add_apply, hBx, one_smul, h2, mul_zero] at h1
    linarith
  have hDBV : fderiv ℝ B x (Moments.V B x) = fderiv ℝ (fieldTangent B) x (Moments.V B x) := by
    rw [hDB.fderiv]
    simp [hBx, hdN]
  rw [← hDBV, hTx]
  have hx' := hx
  rw [← hη.range] at hx'
  obtain ⟨l, rfl⟩ := hx'
  exact bracket_binormal H hη hlam l

end Setting

/-- `T(Vλ) = O₂`: the derivative of `B(Vλ)` vanishes on the core. -/
theorem transport_second_order (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∀ x ∈ Γ, fderiv ℝ (fun z => fderiv ℝ (Moments.Vlambda B) z (B z)) x = 0 := by
  intro x hx
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hUx : U ∈ 𝓝 x := hE.isOpen.mem_nhds hxU
  set lamf := parallelCurrentCoeff B with hlamf
  set T := fieldTangent B with hTdef
  set V := Moments.V B with hVdef
  have hlamU : ContDiffOn ℝ ∞ lamf U := hE.contDiffOn_parallelCurrentCoeff
  have hTU : ContDiffOn ℝ ∞ T U := contDiffOn_fieldTangent hE
  have hVU : ContDiffOn ℝ ∞ V U := contDiffOn_V hE
  have hgU : ContDiffOn ℝ ∞ (Moments.Vlambda B) U := contDiffOn_Vlambda hE
  have hBx : ‖B x‖ = 1 := IsAxisParam.norm_field H.unit hx
  have hTx : T x = B x := IsAxisParam.fieldTangent_eq H.unit hx
  -- `T(Vλ)` and its differentiability
  set Tg : E3 → ℝ := fun z => fderiv ℝ (Moments.Vlambda B) z (T z) with hTg
  have hTgd : DifferentiableAt ℝ Tg x :=
    differentiableAt_dir (H.contDiffAt_two hgU hx) (H.differentiableAt_of_on hTU hx)
  have hN : DifferentiableAt ℝ (fun z => ‖B z‖) x :=
    H.differentiableAt_of_on (hE.field_smooth.norm ℝ hE.nonzero) hx
  -- `B(Vλ) = |B| T(Vλ)`
  have hBg : (fun z => fderiv ℝ (Moments.Vlambda B) z (B z)) = fun z => ‖B z‖ * Tg z := by
    funext z
    conv_lhs => rw [field_eq_norm_smul B z]
    rw [map_smul, smul_eq_mul]
  have hTg0 : Tg x = 0 := by
    show fderiv ℝ (Moments.Vlambda B) x (T x) = 0
    rw [hTx]
    exact binormal_transport H x hx
  have hm : HasFDerivAt (fun z => ‖B z‖ * Tg z)
      (‖B x‖ • fderiv ℝ Tg x + Tg x • fderiv ℝ (fun z => ‖B z‖) x) x :=
    hN.hasFDerivAt.mul hTgd.hasFDerivAt
  rw [hBg, hm.fderiv, hTg0, zero_smul, add_zero, hBx, one_smul]
  -- `T(Vλ) = V(Tλ) + dλ([T, V])` near `x`
  set Tl : E3 → ℝ := fun z => fderiv ℝ lamf z (T z) with hTl
  set br : E3 → E3 := fun z => fderiv ℝ V z (T z) - fderiv ℝ T z (V z) with hbr
  have hloc : Tg =ᶠ[𝓝 x] fun y => fderiv ℝ Tl y (V y) + fderiv ℝ lamf y (br y) := by
    filter_upwards [hE.isOpen.mem_nhds hxU] with y hy
    have hly : ContDiffAt ℝ ∞ lamf y := hlamU.contDiffAt (hE.isOpen.mem_nhds hy)
    have hVy : DifferentiableAt ℝ V y :=
      ((hVU.contDiffAt (hE.isOpen.mem_nhds hy)).differentiableAt (by simp))
    have hTy : DifferentiableAt ℝ T y :=
      ((hTU.contDiffAt (hE.isOpen.mem_nhds hy)).differentiableAt (by simp))
    have hc := fderiv_dir_comm hly hVy hTy
    show fderiv ℝ (Moments.Vlambda B) y (T y) = _
    have hg : Moments.Vlambda B = fun z => fderiv ℝ lamf z (V z) := rfl
    rw [hg]
    rw [sub_eq_iff_eq_add] at hc
    rw [hc, add_comm]
  rw [hloc.fderiv_eq]
  -- differentiate both terms
  have hTlU : ContDiffOn ℝ ∞ Tl U := contDiffOn_dir hlamU hTU hE.isOpen
  have hTl2 : DifferentiableAt ℝ (fderiv ℝ Tl) x :=
    ((hTlU.contDiffAt hUx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hl2 : DifferentiableAt ℝ (fderiv ℝ lamf) x :=
    ((hlamU.contDiffAt hUx).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hVx : DifferentiableAt ℝ V x := H.differentiableAt_of_on hVU hx
  have hbrd : DifferentiableAt ℝ br x :=
    (differentiableAt_dir (H.contDiffAt_two hVU hx) (H.differentiableAt_of_on hTU hx)).sub
      (differentiableAt_dir (H.contDiffAt_two hTU hx) hVx)
  obtain ⟨hTl1, hTl2z⟩ := H.tangent_current_cubic hx
  have hbr0 : br x = 0 := H.bracket_tangent hx
  have hbr1 : fderiv ℝ br x = 0 := bracket_second_order H x hx
  have e1 : fderiv ℝ (fun y => fderiv ℝ Tl y (V y)) x = 0 := by
    rw [fderiv_clm_apply hTl2 hVx]
    change (fderiv ℝ Tl x).comp (fderiv ℝ V x) + (fderiv ℝ (fderiv ℝ Tl) x).flip (V x) = 0
    rw [hTl1, hTl2z]
    ext v
    simp
  have e2 : fderiv ℝ (fun y => fderiv ℝ lamf y (br y)) x = 0 := by
    rw [fderiv_clm_apply hl2 hbrd, hbr1, hbr0]
    ext v
    simp
  have hsum : HasFDerivAt (fun y => fderiv ℝ Tl y (V y) + fderiv ℝ lamf y (br y))
      (fderiv ℝ (fun y => fderiv ℝ Tl y (V y)) x + fderiv ℝ (fun y => fderiv ℝ lamf y (br y)) x)
      x :=
    (hTl2.clm_apply hVx).hasFDerivAt.add (hl2.clm_apply hbrd).hasFDerivAt
  rw [hsum.fderiv, e1, e2, add_zero]

end QS.ZeroMoment
