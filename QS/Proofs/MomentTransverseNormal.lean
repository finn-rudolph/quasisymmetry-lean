module

public import QS.Proofs.ZeroMomentCore
public import QS.Proofs.ZeroMomentCurve
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.FrenetPlanar
import QS.Proofs.MomentTransverseJets
import QS.Proofs.MomentTransverseOmega
import QS.Proofs.MomentTransverseSecond
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracket
import QS.Proofs.ZeroMomentBracketCubic
import QS.Proofs.ZeroMomentTraceCore
public import QS.Proofs.ZeroMomentTraceField
public import QS.Proofs.ZeroMomentTraceCalculus
import QS.Proofs.ZeroMomentTraceCurrent
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The transverse second-order frame of `B` on the unit-strength core.

At `η l`, in the Frenet frame `(T, N, L)`:
* `fieldAccel_frame_param`: `Dβ` for `β = D_B B`, from `Dβ u = D²B(u, B) + DB DB u` and the
  mixed frame `second_frame_tangent`.
* `inner_fderiv_fderiv_fieldAccel_symm`: `⟨D²β(a, b), c⟩ = ⟨D²β(c, a), b⟩` (`β = ∇(F/2 + p)`).
* `Setting.curlCLM_fderiv_fderiv`: `d(curl B)(a) = λ DB a + dλ(a) B` on `Γ` (`G`, `DG` vanish).
* `second_frame_normal`: `D²B(N, N)`, `D²B(N, L)`, `D²B(L, L)`. The `T` components come from
  the curl rows, the `N` components from `D²ζ = 0` (`PrimitiveRanks`) with
  `⟨D²β(a, b), T⟩ = ⟨D²β(T, a), b⟩` and `D²β(T, a) = (Dβ a)' - Dβ a'`, the `L` components from
  `d(div B) = 0` and the axial curl row. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- The normal and binormal curl components in the frame `(t, n, t × n)`. -/
theorem inner_curlCLM_frame_normal (M : E3 →L[ℝ] E3) {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1)
    (htn : inner ℝ t n = 0) :
    inner ℝ (curlCLM M) n = inner ℝ (M (cross t n)) t - inner ℝ (M t) (cross t n) ∧
    inner ℝ (curlCLM M) (cross t n) = inner ℝ (M t) n - inner ℝ (M n) t := by
  have hnt : inner ℝ n t = 0 := by rw [real_inner_comm]; exact htn
  have hL : ‖cross t n‖ = 1 := by rw [norm_cross_of_perp ht hnt, hn]
  have hnL : inner ℝ n (cross t n) = 0 := by rw [real_inner_comm]; exact inner_cross_self_right t n
  have hLt : inner ℝ (cross t n) t = 0 := inner_cross_self_left t n
  have c1 : cross n (cross t n) = t := by
    rw [cross_cross_eq, real_inner_self_eq_norm_sq, hn, hnt]
    simp
  have c2 : cross (cross t n) t = n := by
    rw [cross_swap, cross_cross_eq, real_inner_self_eq_norm_sq, ht, htn]
    simp
  constructor
  · have h := inner_curlCLM_frame (t := n) (n := cross t n) hL hnL M
    rw [c1] at h
    exact h
  · have h := inner_curlCLM_frame (t := cross t n) (n := t) ht hLt M
    rw [c2] at h
    exact h

/-- Third-order symmetry: `⟨D²β(a, b), c⟩ = ⟨D²β(c, a), b⟩` for `β = D_B B = ∇(F/2 + p)`. -/
theorem inner_fderiv_fderiv_fieldAccel_symm {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (hE : IsEquilibrium U B p) {z : E3} (hz : z ∈ U) (a b c : E3) :
    inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z a b) c =
      inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z c a) b := by
  have hβz : ContDiffAt ℝ ∞ (fieldAccel B) z := contDiffAt_of_on hE (contDiffOn_fieldAccel hE) hz
  have hD : DifferentiableAt ℝ (fderiv ℝ (fieldAccel B)) z :=
    (hβz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsa : ∀ u a c : E3, inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z u a) c =
      inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) z u c) a := by
    intro u a c
    have he : (fun y => inner ℝ (fderiv ℝ (fieldAccel B) y a) c) =ᶠ[𝓝 z]
        fun y => inner ℝ (fderiv ℝ (fieldAccel B) y c) a := by
      filter_upwards [hE.isOpen.mem_nhds hz] with y hy
      exact inner_fderiv_fieldAccel_symm hE hy a c
    have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L u) he.fderiv_eq
    beta_reduce at h1
    rwa [fderiv_inner_apply_const hD, fderiv_inner_apply_const hD] at h1
  have hs := hβz.isSymmSndFDerivAt (by simp)
  rw [hs a b, hsa b a c, hs b c, hsa c b a]

/-- Along `η`, `(DX u)' = D²X(T, u) + DX u'` for a field `X` smooth on `U`. -/
theorem hasDerivAt_fderiv_curve (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ)
    {η : ℝ → E3} {P : ℝ} (hη : IsAxisParam Γ B η P) {X : E3 → E3} (hX : ContDiffOn ℝ ∞ X U)
    {l : ℝ} {u : ℝ → E3} {u' : E3} (hu : HasDerivAt u u' l) :
    HasDerivAt (fun l => fderiv ℝ X (η l) (u l))
      (fderiv ℝ (fderiv ℝ X) (η l) (deriv η l) (u l) + fderiv ℝ X (η l) u') l := by
  have hE := H.equilibrium
  have hxU := H.subset (hη.mem l)
  have hD : DifferentiableAt ℝ (fderiv ℝ X) (η l) :=
    ((hX.fderiv_of_isOpen hE.isOpen (m := ∞) (by simp)).contDiffAt
      (hE.isOpen.mem_nhds hxU)).differentiableAt (by simp)
  have h := (hD.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)).clm_apply hu
  rw [← hη.velocity l] at h
  exact h

/-- On the core, `d(curl B)(a) = dλ(a) B + λ DB a`. -/
theorem Setting.curlCLM_fderiv_fderiv (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {x : E3}
    (hx : x ∈ Γ) (v : E3) :
    curlCLM (fderiv ℝ (fderiv ℝ B) x v) =
      parallelCurrentCoeff B x • fderiv ℝ B x v +
        fderiv ℝ (parallelCurrentCoeff B) x v • B x := by
  have hE := H.equilibrium
  have hxU := H.subset hx
  have hBz : ContDiffAt ℝ ∞ B x := contDiffAt_of_on hE hE.field_smooth hxU
  have hD : DifferentiableAt ℝ (fderiv ℝ B) x :=
    (hBz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (parallelCurrentCoeff B) x :=
    (contDiffAt_of_on hE hE.contDiffOn_parallelCurrentCoeff hxU).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B x := hE.differentiableAt_field hxU
  obtain ⟨hG, -⟩ := H.flat_pressureCurrent hx
  have h2 := (hl.hasFDerivAt.smul hB.hasFDerivAt).add hG.hasFDerivAt
  have heq : curl B =ᶠ[𝓝 x] (parallelCurrentCoeff B • B) + pressureCurrent B p := by
    filter_upwards [hE.isOpen.mem_nhds hxU] with z hz
    rw [hE.curl_eq hz]
    rfl
  have h3 := h2.congr_of_eventuallyEq heq
  have h4 := congrArg (fun M : E3 →L[ℝ] E3 => M v) ((hasFDerivAt_curl hD).unique h3)
  simpa using h4

section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include H hη hlam

/-- `Dβ` on the core for `β = D_B B`: `Dβ T = -k² T + kx N + kτ L`,
`Dβ N = kx T + (3k² - x' + x² - 2λτ + 3τ²) N - (τ' + 2τx) L`,
`Dβ L = kτ T - (τ' + 2τx) N + (x' + x² - τ²) L`. -/
theorem fieldAccel_frame_param (l : ℝ) :
    fderiv ℝ (fieldAccel B) (η l) (deriv η l) =
        (-(Frenet.curvature η l * Frenet.curvature η l)) • deriv η l +
          (Frenet.curvature η l * xf η l) • Frenet.normal η l +
          (Frenet.curvature η l * Frenet.torsion η l) • Frenet.binormal η l ∧
    fderiv ℝ (fieldAccel B) (η l) (Frenet.normal η l) =
        (Frenet.curvature η l * xf η l) • deriv η l +
          (3 * (Frenet.curvature η l * Frenet.curvature η l) - deriv (xf η) l +
            xf η l * xf η l - 2 * lam * Frenet.torsion η l +
            3 * (Frenet.torsion η l * Frenet.torsion η l)) • Frenet.normal η l +
          (-deriv (Frenet.torsion η) l - 2 * (Frenet.torsion η l * xf η l)) •
            Frenet.binormal η l ∧
    fderiv ℝ (fieldAccel B) (η l) (Frenet.binormal η l) =
        (Frenet.curvature η l * Frenet.torsion η l) • deriv η l +
          (-deriv (Frenet.torsion η) l - 2 * (Frenet.torsion η l * xf η l)) •
            Frenet.normal η l +
          (deriv (xf η) l + xf η l * xf η l - Frenet.torsion η l * Frenet.torsion η l) •
            Frenet.binormal η l := by
  have hE := H.equilibrium
  have hxU := H.subset (hη.mem l)
  have hBz : ContDiffAt ℝ ∞ B (η l) := contDiffAt_of_on hE hE.field_smooth hxU
  have hsym := hBz.isSymmSndFDerivAt (by simp)
  have hvel : B (η l) = deriv η l := (hη.velocity l).symm
  have hMT := fderiv_field_tangent H hη l
  have hMN := fderiv_field_normal H hη hlam l
  have hML := fderiv_field_binormal H hη hlam l
  obtain ⟨hTT2, hTN2, hTL2⟩ := second_frame_tangent H hη hlam l
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_fieldAccel_apply hE hxU, hvel, hTT2, hMT, map_smul, hMN]
    match_scalars <;> ring
  · rw [fderiv_fieldAccel_apply hE hxU, hvel, hsym, hTN2, hMN, map_add, map_add, map_smul,
      map_smul, map_smul, hMT, hMN, hML]
    match_scalars <;> ring
  · rw [fderiv_fieldAccel_apply hE hxU, hvel, hsym, hTL2, hML, map_add, map_smul, map_smul, hMN,
      hML]
    match_scalars <;> ring

end Core

/-- The transverse second derivatives `D²B(N, N)`, `D²B(N, L)`, `D²B(L, L)` on the core, in
`k`, `x, x', x''`, `τ, τ', τ''`, `λ` and `G₁ = dλ(N)`. -/
theorem second_frame_normal (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    (l : ℝ) :
    fderiv ℝ (fderiv ℝ B) (η l) (Frenet.normal η l) (Frenet.normal η l) =
        (2 * Frenet.curvature η l ^ 2 - lam ^ 2 + 2 * Frenet.torsion η l ^ 2 -
            deriv (xf η) l) • deriv η l +
          ((-4 * Frenet.curvature η l ^ 2 * xf η l + 4 * lam * deriv (Frenet.torsion η) l -
              2 * Frenet.torsion η l ^ 2 * xf η l -
              10 * Frenet.torsion η l * deriv (Frenet.torsion η) l + 2 * xf η l ^ 3 -
              4 * xf η l * deriv (xf η) l + deriv (deriv (xf η)) l) /
            Frenet.curvature η l) • Frenet.normal η l +
          ((Frenet.curvature η l *
                (fderiv ℝ (parallelCurrentCoeff B) (η l) (Frenet.normal η l) +
                  Frenet.curvature η l * lam - 2 * Frenet.curvature η l * Frenet.torsion η l) +
              lam * Frenet.torsion η l ^ 2 - lam * xf η l ^ 2 - lam * deriv (xf η) l -
              2 * Frenet.torsion η l ^ 3 + 2 * Frenet.torsion η l * xf η l ^ 2 +
              4 * Frenet.torsion η l * deriv (xf η) l +
              2 * deriv (Frenet.torsion η) l * xf η l + deriv (deriv (Frenet.torsion η)) l) /
            Frenet.curvature η l) • Frenet.binormal η l ∧
    fderiv ℝ (fderiv ℝ B) (η l) (Frenet.normal η l) (Frenet.binormal η l) =
        (-lam * xf η l - 2 * Frenet.torsion η l * xf η l - deriv (Frenet.torsion η) l) •
            deriv η l +
          ((-2 * Frenet.curvature η l ^ 2 * Frenet.torsion η l + lam * Frenet.torsion η l ^ 2 -
              lam * xf η l ^ 2 - lam * deriv (xf η) l - 2 * Frenet.torsion η l ^ 3 +
              2 * Frenet.torsion η l * xf η l ^ 2 + 4 * Frenet.torsion η l * deriv (xf η) l +
              2 * deriv (Frenet.torsion η) l * xf η l + deriv (deriv (Frenet.torsion η)) l) /
            Frenet.curvature η l) • Frenet.normal η l +
          ((2 * Frenet.curvature η l ^ 2 * xf η l - 4 * lam * deriv (Frenet.torsion η) l +
              2 * Frenet.torsion η l ^ 2 * xf η l +
              10 * Frenet.torsion η l * deriv (Frenet.torsion η) l - 2 * xf η l ^ 3 +
              4 * xf η l * deriv (xf η) l - deriv (deriv (xf η)) l) /
            Frenet.curvature η l) • Frenet.binormal η l ∧
    fderiv ℝ (fderiv ℝ B) (η l) (Frenet.binormal η l) (Frenet.binormal η l) =
        (-2 * Frenet.torsion η l ^ 2 + deriv (xf η) l) • deriv η l +
          ((2 * Frenet.torsion η l ^ 2 * xf η l +
              2 * Frenet.torsion η l * deriv (Frenet.torsion η) l - 2 * xf η l ^ 3 -
              4 * xf η l * deriv (xf η) l - deriv (deriv (xf η)) l) /
            Frenet.curvature η l) • Frenet.normal η l +
          ((-lam * Frenet.torsion η l ^ 2 + lam * xf η l ^ 2 + lam * deriv (xf η) l +
              2 * Frenet.torsion η l ^ 3 - 2 * Frenet.torsion η l * xf η l ^ 2 -
              4 * Frenet.torsion η l * deriv (xf η) l -
              2 * deriv (Frenet.torsion η) l * xf η l - deriv (deriv (Frenet.torsion η)) l) /
            Frenet.curvature η l) • Frenet.binormal η l := by
  have hE := H.equilibrium
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hx := hη.mem l
  have hxU := H.subset hx
  have hk0 : Frenet.curvature η l ≠ 0 := (hk l).ne'
  obtain ⟨hkc, hxc, hx1c, -, htc, ht1c, -, -⟩ := jets_smooth hs hk
  have hk' := hasDerivAt_of_smooth hkc l
  have hx' := hasDerivAt_of_smooth hxc l
  have hx1' := hasDerivAt_of_smooth hx1c l
  have ht' := hasDerivAt_of_smooth htc l
  have ht1' := hasDerivAt_of_smooth ht1c l
  have hkx := deriv_curvature_eq hs hk l
  have hT1 := hu l
  have hN1 := Frenet3.norm_normal hk l
  have hTN := Frenet3.inner_tangent_normal hs hu hk l
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := frame_table hT1 hN1 hTN
  have hBz : ContDiffAt ℝ ∞ B (η l) := contDiffAt_of_on hE hE.field_smooth hxU
  have hβz : ContDiffAt ℝ ∞ (fieldAccel B) (η l) :=
    contDiffAt_of_on hE (contDiffOn_fieldAccel hE) hxU
  have hsym := hBz.isSymmSndFDerivAt (by simp)
  have hvel : B (η l) = deriv η l := (hη.velocity l).symm
  have hMT := fderiv_field_tangent H hη l
  have hMN := fderiv_field_normal H hη hlam l
  have hML := fderiv_field_binormal H hη hlam l
  obtain ⟨-, hTN2, hTL2⟩ := second_frame_tangent H hη hlam l
  rw [Frenet3.binormal_eq] at hMN hML hTN2 hTL2 ⊢
  set T := deriv η l with hTdef
  set N := Frenet.normal η l with hNdef
  set L := cross T N with hLdef
  set k := Frenet.curvature η l with hkdef
  set x0 := xf η l with hx0def
  set x1 := deriv (xf η) l with hx1def
  set x2 := deriv (deriv (xf η)) l with hx2def
  set t0 := Frenet.torsion η l with ht0def
  set t1 := deriv (Frenet.torsion η) l with ht1def
  set t2 := deriv (deriv (Frenet.torsion η)) l with ht2def
  set G1 := fderiv ℝ (parallelCurrentCoeff B) (η l) N with hG1def
  set D2 := fderiv ℝ (fderiv ℝ B) (η l) with hD2def
  -- `Dβ` along the core
  have hβall := fieldAccel_frame_param H hη hlam
  obtain ⟨hβT, hβN, hβL⟩ := hβall l
  rw [Frenet3.binormal_eq] at hβT hβN hβL
  -- `D²β(T, N) + Dβ N' = (Dβ N)'` and `D²β(T, L) + Dβ L' = (Dβ L)'`
  have gN := ((((hk'.fun_mul hx').smul (Frenet3.hasDerivAt_tangent hs hk l)).add
    (((((((hk'.fun_mul hk').const_mul 3).fun_sub hx1').fun_add (hx'.fun_mul hx')).fun_sub
      (ht'.const_mul (2 * lam))).fun_add ((ht'.fun_mul ht').const_mul 3)).smul
      (Frenet3.hasDerivAt_normal hs hu hk l))).add
    ((ht1'.neg.fun_sub ((ht'.fun_mul hx').const_mul 2)).smul
      (Frenet3.hasDerivAt_binormal hs hu hk l))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l' => (hβall l').2.1)
  have eN := (hasDerivAt_fderiv_curve H hη (contDiffOn_fieldAccel hE)
    (Frenet3.hasDerivAt_normal hs hu hk l)).unique gN
  have gL := ((((hk'.fun_mul ht').smul (Frenet3.hasDerivAt_tangent hs hk l)).add
    ((ht1'.neg.fun_sub ((ht'.fun_mul hx').const_mul 2)).smul
      (Frenet3.hasDerivAt_normal hs hu hk l))).add
    (((hx1'.fun_add (hx'.fun_mul hx')).fun_sub (ht'.fun_mul ht')).smul
      (Frenet3.hasDerivAt_binormal hs hu hk l))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l' => (hβall l').2.2)
  have eL := (hasDerivAt_fderiv_curve H hη (contDiffOn_fieldAccel hE)
    (Frenet3.hasDerivAt_binormal hs hu hk l)).unique gL
  rw [Frenet3.binormal_eq] at eN eL
  simp only [← hTdef, ← hNdef, ← hkdef, ← hx0def, ← hx1def, ← ht0def, ← ht1def, ← hLdef,
    Pi.neg_apply] at hβT hβN hβL eN eL
  -- `D²ζ(a, b) = 0`
  have hζ : ∀ u v : E3, inner ℝ (fderiv ℝ (fderiv ℝ (fieldAccel B)) (η l) T u) v +
      inner ℝ (fderiv ℝ (fieldAccel B) (η l) v) (fderiv ℝ B (η l) u) +
      inner ℝ (fderiv ℝ (fieldAccel B) (η l) u) (fderiv ℝ B (η l) v) +
      k * inner ℝ N (D2 u v) = 0 := by
    intro u v
    have h := fderiv_fderiv_inner (hβz.of_le (by simp)) (hBz.of_le (by simp)) u v
    rw [H.fderiv_fderiv_accel_field hx] at h
    have hβ0 : fieldAccel B (η l) = k • N := by
      show fderiv ℝ B (η l) (B (η l)) = _
      rw [hvel, hMT]
    rw [hβ0, hvel, inner_fderiv_fderiv_fieldAccel_symm hE hxU u v T, real_inner_smul_left] at h
    simpa using h.symm
  -- the curl rows and the divergence
  have hcurl : ∀ v : E3, curlCLM (D2 v) = lam • fderiv ℝ B (η l) v +
      fderiv ℝ (parallelCurrentCoeff B) (η l) v • T := by
    intro v
    rw [H.curlCLM_fderiv_fderiv hx v, hlam _ hx, hvel]
  have hdiv : ∀ v : E3, inner ℝ (D2 v T) T + inner ℝ (D2 v N) N + inner ℝ (D2 v L) L = 0 := by
    intro v
    rw [← traceCLM_frame hT1 hN1 hTN]
    exact traceCLM_fderiv_divergence_free hE hxU v
  have cT : ∀ v : E3, inner ℝ (D2 v N) L - inner ℝ (D2 v L) N =
      inner ℝ (lam • fderiv ℝ B (η l) v + fderiv ℝ (parallelCurrentCoeff B) (η l) v • T) T := by
    intro v
    rw [← hcurl v, inner_curlCLM_frame hN1 hTN]
  have cNL : ∀ v : E3, (inner ℝ (D2 v L) T - inner ℝ (D2 v T) L =
      inner ℝ (lam • fderiv ℝ B (η l) v + fderiv ℝ (parallelCurrentCoeff B) (η l) v • T) N) ∧
      (inner ℝ (D2 v T) N - inner ℝ (D2 v N) T =
      inner ℝ (lam • fderiv ℝ B (η l) v + fderiv ℝ (parallelCurrentCoeff B) (η l) v • T) L) := by
    intro v
    obtain ⟨h1, h2⟩ := inner_curlCLM_frame_normal (D2 v) hT1 hN1 hTN
    rw [hcurl v] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  -- the scalar equations
  have hNT : D2 N T = D2 T N := hsym N T
  have hLT : D2 L T = D2 T L := hsym L T
  have hLN : D2 L N = D2 N L := hsym L N
  have sNN := hζ N N
  have sNL := hζ N L
  have sLL := hζ L L
  rw [eq_sub_of_add_eq eN] at sNN sNL
  rw [eq_sub_of_add_eq eL] at sLL
  have cTN := cT N
  obtain ⟨cNN, cLN⟩ := cNL N
  obtain ⟨cNLL, -⟩ := cNL L
  have dN := hdiv N
  have dL := hdiv L
  rw [hNT] at cNN cLN dN
  rw [hLT] at cNLL dL
  rw [hLN] at dL
  simp only [hβT, hβN, hβL, hMT, hMN, hML, hTN2, hTL2, hkx, map_add, map_smul, map_neg,
    inner_add_left, inner_add_right, inner_sub_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, f1, f2, f3, f4, f5, f6, f7, f8, f9, Pi.neg_apply, smul_eq_mul]
    at sNN sNL sLL cTN cNN cLN cNLL dN dL
  -- the nine components
  set aT := inner ℝ (D2 N N) T
  set aN := inner ℝ (D2 N N) N
  set aL := inner ℝ (D2 N N) L
  set bT := inner ℝ (D2 N L) T
  set bN := inner ℝ (D2 N L) N
  set bL := inner ℝ (D2 N L) L
  set cT' := inner ℝ (D2 L L) T
  set cN' := inner ℝ (D2 L L) N
  set cL' := inner ℝ (D2 L L) L
  have e1 : inner ℝ N (D2 N N) = aN := real_inner_comm _ _
  have e2 : inner ℝ N (D2 N L) = bN := real_inner_comm _ _
  have e3 : inner ℝ N (D2 L L) = cN' := real_inner_comm _ _
  rw [e1] at sNN
  rw [e2] at sNL
  rw [e3] at sLL
  simp only [← hG1def] at cTN
  -- solve for the components
  have haT : aT = 2 * k ^ 2 - lam ^ 2 + 2 * t0 ^ 2 - x1 := by linear_combination (-1 : ℝ) * cLN
  have hbT : bT = -lam * x0 - 2 * t0 * x0 - t1 := by linear_combination cNN
  have hcT : cT' = -2 * t0 ^ 2 + x1 := by linear_combination cNLL
  have haN : aN = (-4 * k ^ 2 * x0 + 4 * lam * t1 - 2 * t0 ^ 2 * x0 - 10 * t0 * t1 + 2 * x0 ^ 3 -
      4 * x0 * x1 + x2) / k := by
    rw [eq_div_iff hk0]
    linear_combination sNN
  have hbN : bN = (-2 * k ^ 2 * t0 + lam * t0 ^ 2 - lam * x0 ^ 2 - lam * x1 - 2 * t0 ^ 3 +
      2 * t0 * x0 ^ 2 + 4 * t0 * x1 + 2 * t1 * x0 + t2) / k := by
    rw [eq_div_iff hk0]
    linear_combination sNL
  have hcN : cN' = (2 * t0 ^ 2 * x0 + 2 * t0 * t1 - 2 * x0 ^ 3 - 4 * x0 * x1 - x2) / k := by
    rw [eq_div_iff hk0]
    linear_combination sLL
  have haL : aL = (k * (G1 + k * lam - 2 * k * t0) + lam * t0 ^ 2 - lam * x0 ^ 2 - lam * x1 -
      2 * t0 ^ 3 + 2 * t0 * x0 ^ 2 + 4 * t0 * x1 + 2 * t1 * x0 + t2) / k := by
    rw [eq_div_iff hk0]
    linear_combination k * cTN + sNL
  have hbL : bL = (2 * k ^ 2 * x0 - 4 * lam * t1 + 2 * t0 ^ 2 * x0 + 10 * t0 * t1 - 2 * x0 ^ 3 +
      4 * x0 * x1 - x2) / k := by
    rw [eq_div_iff hk0]
    linear_combination k * dN - sNN
  have hcL : cL' = (-lam * t0 ^ 2 + lam * x0 ^ 2 + lam * x1 + 2 * t0 ^ 3 - 2 * t0 * x0 ^ 2 -
      4 * t0 * x1 - 2 * t1 * x0 - t2) / k := by
    rw [eq_div_iff hk0]
    linear_combination k * dL - sNL
  -- assemble
  have fr : ∀ v : E3, v = inner ℝ v T • T + inner ℝ v N • N + inner ℝ v L • L :=
    eq_frame_sum hT1 hN1 hTN
  refine ⟨?_, ?_, ?_⟩
  · rw [fr (D2 N N), show inner ℝ (D2 N N) T = _ from haT, show inner ℝ (D2 N N) N = _ from haN,
      show inner ℝ (D2 N N) L = _ from haL]
  · rw [fr (D2 N L), show inner ℝ (D2 N L) T = _ from hbT, show inner ℝ (D2 N L) N = _ from hbN,
      show inner ℝ (D2 N L) L = _ from hbL]
  · rw [fr (D2 L L), show inner ℝ (D2 L L) T = _ from hcT, show inner ℝ (D2 L L) N = _ from hcN,
      show inner ℝ (D2 L L) L = _ from hcL]

end QS.ZeroMoment
