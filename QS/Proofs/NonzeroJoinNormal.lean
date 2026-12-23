module

public import QS.Defs.ActionAverage
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.NonzeroJoinGeometry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! The normalized variation system for `NonzeroPairingJoin` (`statements/NonzeroPairingJoin.md`).

For a smooth solenoidal `v` with `⟪Dv(B), w⟫ + ⟪B, Dv(w)⟫ = -h ds(w)`, `B h = 0`, on an open set
`W` of the band where `A ≠ 0`, put `f = ⟪B, v⟫ / A` and `U = v - f K` (`acrossPart`). Then
`⟪U, B⟫ = 0` and

* `strain_across`: `⟪DU(B), w⟫ = ⟪U, DB(w)⟫ - A df(w) - (h - f h_s) ds(w) - (Bf) ⟪K, w⟫`;
* `transport_across`: `Bf = ⟪U, DB(B)⟫ / A`, and `DB(B) = ∇𝓗` (`field_convective`);
* `divergence_across`: `div U = -Kf`, linear in `U, BU` by `strain_across` at `w = K`;
* `second_across`: differentiating `strain_across` along `B` (symmetry of second derivatives,
  `B h = B h_s = 0`, `Bs = 0`, `B A = 0`) gives `B²U = -∇⟪U, ∇𝓗⟫ + M₁(BU) + M₀(U)`.

The coefficients are explicit, through the coordinate transpose `transposeE`. -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology Set
open scoped ContDiff

/-- The part of `v` across the generator, `U = v - (⟪B, v⟫ / A) K`. -/
@[expose] noncomputable def acrossPart (B K v : E3 → E3) (s : E3 → ℝ) (A : ℝ → ℝ) (x : E3) : E3 :=
  v x - (inner ℝ (B x) (v x) / A (s x)) • K x

/-- Total pressure `𝓗 = p + F/2`. -/
@[expose] noncomputable def totalPressure (B : E3 → E3) (p : E3 → ℝ) (x : E3) : ℝ :=
  p x + strengthSq B x / 2

/-- The real inner product as a continuous bilinear map. -/
@[expose] noncomputable def innerL : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E3)).toContinuousLinearMap

theorem innerL_apply (v w : E3) : innerL v w = inner ℝ v w := rfl

/-- The transpose of an endomorphism of `E3`, in coordinates. -/
noncomputable def transposeE (L : E3 →L[ℝ] E3) : E3 →L[ℝ] E3 :=
  ∑ i : Fin 3, (innerL (L (EuclideanSpace.single i 1))).smulRight (EuclideanSpace.single i 1)

theorem inner_transposeE (L : E3 →L[ℝ] E3) (z w : E3) :
    inner ℝ (transposeE L z) w = inner ℝ z (L w) := by
  conv_rhs => rw [E3.eq_sum_single w]
  simp only [transposeE, Fin.sum_univ_three, add_apply,
    ContinuousLinearMap.smulRight_apply, innerL_apply, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [real_inner_comm z, real_inner_comm z, real_inner_comm z]
  ring

theorem contDiffOn_transposeE {L : E3 → E3 →L[ℝ] E3} {W : Set E3}
    (hL : ContDiffOn ℝ ∞ L W) : ContDiffOn ℝ ∞ (fun x => transposeE (L x)) W := by
  simp only [transposeE]
  refine ContDiffOn.sum fun i _ => ?_
  exact (innerL.contDiff.comp_contDiffOn (hL.clm_apply contDiffOn_const)).smulRight
    contDiffOn_const

theorem contDiffOn_innerL {c : E3 → E3} {W : Set E3} (hc : ContDiffOn ℝ ∞ c W) :
    ContDiffOn ℝ ∞ (fun x => innerL (c x)) W :=
  innerL.contDiff.comp_contDiffOn hc

/-- The strain of `U = v - f K` against `B`, given `⟪U, B⟫ = 0` near the point and the strain
identities of `v` and `K`. -/
theorem strain_across {B v K : E3 → E3} {f : E3 → ℝ} {x : E3} {h hs : ℝ} {σ : E3 →L[ℝ] ℝ}
    (hB : DifferentiableAt ℝ B x) (hv : DifferentiableAt ℝ v x) (hK : DifferentiableAt ℝ K x)
    (hf : DifferentiableAt ℝ f x)
    (hperp : ∀ᶠ y in 𝓝 x, inner ℝ (v y - f y • K y) (B y) = 0)
    (hsv : ∀ w, inner ℝ (fderiv ℝ v x (B x)) w + inner ℝ (B x) (fderiv ℝ v x w) = -h * σ w)
    (hsK : ∀ w, inner ℝ (fderiv ℝ K x (B x)) w + inner ℝ (B x) (fderiv ℝ K x w) = -hs * σ w)
    (w : E3) :
    inner ℝ (fderiv ℝ (fun y => v y - f y • K y) x (B x)) w =
      inner ℝ (v x - f x • K x) (fderiv ℝ B x w) - inner ℝ (B x) (K x) * fderiv ℝ f x w
        - (h - f x * hs) * σ w - fderiv ℝ f x (B x) * inner ℝ (K x) w := by
  have hU : DifferentiableAt ℝ (fun y => v y - f y • K y) x := hv.sub (hf.smul hK)
  have h0 : fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (B y)) x = 0 := by
    rw [(show (fun y => inner ℝ (v y - f y • K y) (B y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) from
      hperp).fderiv_eq]
    simp
  have hw := congrArg (fun L : E3 →L[ℝ] ℝ => L w) h0
  simp only [zero_apply] at hw
  rw [fderiv_inner_apply ℝ hU hB] at hw
  have hDU : ∀ z, fderiv ℝ (fun y => v y - f y • K y) x z =
      fderiv ℝ v x z - (f x • fderiv ℝ K x z + fderiv ℝ f x z • K x) := by
    intro z
    rw [fderiv_fun_sub hv (show DifferentiableAt ℝ (fun y => f y • K y) x from hf.smul hK),
      fderiv_fun_smul hf hK]
    simp
  rw [hDU] at hw ⊢
  simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hw ⊢
  have h1 := hsv w
  have h2 := hsK w
  have h2' : f x * (inner ℝ (fderiv ℝ K x (B x)) w + inner ℝ (B x) (fderiv ℝ K x w)) =
      f x * (-hs * σ w) := by rw [h2]
  have c1 := real_inner_comm (B x) (fderiv ℝ v x w)
  have c2 := real_inner_comm (B x) (fderiv ℝ K x w)
  have c3 := real_inner_comm (B x) (K x)
  rw [c1, c2, c3] at hw
  linear_combination h1 - h2' - hw

/-- `⟪DU(z), B⟫ = -⟪U, DB(z)⟫` where `⟪U, B⟫ = 0` near the point. -/
theorem inner_deriv_perp {B U : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (hU : DifferentiableAt ℝ U x) (hperp : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (B y) = 0) (z : E3) :
    inner ℝ (U x) (fderiv ℝ B x z) + inner ℝ (fderiv ℝ U x z) (B x) = 0 := by
  have h0 : fderiv ℝ (fun y => inner ℝ (U y) (B y)) x = 0 := by
    rw [(show (fun y => inner ℝ (U y) (B y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) from hperp).fderiv_eq]
    simp
  have hw := congrArg (fun L : E3 →L[ℝ] ℝ => L z) h0
  simp only [zero_apply] at hw
  rwa [fderiv_inner_apply ℝ hU hB] at hw

/-- Transport of `f` along `B`: `Bf = ⟪U, DB(B)⟫ / ⟪B, K⟫`. -/
theorem transport_across {B v K : E3 → E3} {f : E3 → ℝ} {x : E3} {h hs : ℝ} {σ : E3 →L[ℝ] ℝ}
    (hB : DifferentiableAt ℝ B x) (hv : DifferentiableAt ℝ v x) (hK : DifferentiableAt ℝ K x)
    (hf : DifferentiableAt ℝ f x)
    (hperp : ∀ᶠ y in 𝓝 x, inner ℝ (v y - f y • K y) (B y) = 0)
    (hsv : ∀ w, inner ℝ (fderiv ℝ v x (B x)) w + inner ℝ (B x) (fderiv ℝ v x w) = -h * σ w)
    (hsK : ∀ w, inner ℝ (fderiv ℝ K x (B x)) w + inner ℝ (B x) (fderiv ℝ K x w) = -hs * σ w)
    (hσB : σ (B x) = 0) (hα : inner ℝ (B x) (K x) ≠ 0) :
    fderiv ℝ f x (B x) =
      inner ℝ (v x - f x • K x) (fderiv ℝ B x (B x)) / inner ℝ (B x) (K x) := by
  have e1 := strain_across hB hv hK hf hperp hsv hsK (B x)
  have e2 := inner_deriv_perp hB (hv.sub (hf.smul hK)) hperp (B x)
  have c := real_inner_comm (B x) (K x)
  rw [hσB] at e1
  rw [eq_div_iff hα]
  linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2 - (fderiv ℝ f x (B x) / 2) * c

/-- `div U = -Kf` for solenoidal `v` and `K`. -/
theorem divergence_across {v K : E3 → E3} {f : E3 → ℝ} {x : E3}
    (hv : DifferentiableAt ℝ v x) (hK : DifferentiableAt ℝ K x) (hf : DifferentiableAt ℝ f x)
    (hdv : divergence v x = 0) (hdK : divergence K x = 0) :
    divergence (fun y => v y - f y • K y) x = -fderiv ℝ f x (K x) := by
  rw [divergence_sub hv (show DifferentiableAt ℝ (fun y => f y • K y) x from hf.smul hK),
    divergence_smul hf hK, hdv, hdK]
  ring

/-- The derivative of `F = |B|²`: `dF(w) = 2 ⟪B, DB w⟫`. -/
theorem fderiv_strengthSq_apply' {B : E3 → E3} {x : E3} (hB : DifferentiableAt ℝ B x)
    (w : E3) : fderiv ℝ (strengthSq B) x w = 2 * inner ℝ (B x) (fderiv ℝ B x w) := by
  have h := hB.hasFDerivAt.norm_sq
  have hF : strengthSq B = fun y => ‖B y‖ ^ 2 := rfl
  rw [hF, h.fderiv]
  simp

theorem fderiv_totalPressure_apply {B : E3 → E3} {p : E3 → ℝ} {x : E3}
    (hB : DifferentiableAt ℝ B x) (hp : DifferentiableAt ℝ p x) (w : E3) :
    fderiv ℝ (totalPressure B p) x w = fderiv ℝ p x w + inner ℝ (B x) (fderiv ℝ B x w) := by
  have hF : DifferentiableAt ℝ (strengthSq B) x := hB.norm_sq ℝ
  have hd : HasFDerivAt (totalPressure B p)
      (fderiv ℝ p x + (1 / 2 : ℝ) • fderiv ℝ (strengthSq B) x) x := by
    have := hp.hasFDerivAt.add (hF.hasFDerivAt.const_smul (1 / 2 : ℝ))
    convert this using 1
    funext y
    simp only [totalPressure, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hd.fderiv, add_apply, smul_apply, fderiv_strengthSq_apply' hB, smul_eq_mul]
  ring

/-- Force balance: `(B·∇)B = ∇𝓗` with `𝓗 = p + F/2`. -/
theorem field_convective {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} (eq : IsEquilibrium V B p)
    {x : E3} (hx : x ∈ V) : fderiv ℝ B x (B x) = gradient (totalPressure B p) x := by
  have hB : DifferentiableAt ℝ B x :=
    (eq.field_smooth.differentiableOn (by simp)).differentiableAt (eq.isOpen.mem_nhds hx)
  have hp : DifferentiableAt ℝ p x :=
    (eq.pressure_smooth.differentiableOn (by simp)).differentiableAt (eq.isOpen.mem_nhds hx)
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, fderiv_totalPressure_apply hB hp]
  have hanti := inner_fderiv_sub_inner_fderiv B x (B x) w
  rw [eq.balance x hx, ← fderiv_eq_inner_gradient] at hanti
  have hc := real_inner_comm (B x) (fderiv ℝ B x w)
  linarith

/-- Differentiability at a point of an open set from smoothness on it. -/
theorem dAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E3 → F} {W : Set E3}
    (hg : ContDiffOn ℝ ∞ g W) (hW : IsOpen W) {x : E3} (hx : x ∈ W) : DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)

theorem fderiv_apply_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : E3 → E3 →L[ℝ] F} {x : E3} (hc : DifferentiableAt ℝ c x) (w z : E3) :
    fderiv ℝ (fun y => c y w) x z = fderiv ℝ c x z w := by
  rw [fderiv_clm_apply hc (differentiableAt_const w)]
  simp

theorem fderiv_apply_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : E3 → E3 →L[ℝ] F} {B : E3 → E3} {x : E3} (hc : DifferentiableAt ℝ c x)
    (hB : DifferentiableAt ℝ B x) (z : E3) :
    fderiv ℝ (fun y => c y (B y)) x z = fderiv ℝ c x z (B x) + c x (fderiv ℝ B x z) := by
  rw [fderiv_clm_apply hc hB]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

/-- **Second-order equation**: differentiating `strain_across` along `B`,
with `Bf = ⟪U, G⟫ / α`, `G = DB(B)`, `α = ⟪B, K⟫`, and `B h = B h_s = 0`, `Bs = 0`, `Bα = 0`.
Scalar form against a fixed vector `w`. -/
theorem second_across {W : Set E3} (hW : IsOpen W) {B v K : E3 → E3} {f s h hs : E3 → ℝ}
    (hB : ContDiffOn ℝ ∞ B W) (hv : ContDiffOn ℝ ∞ v W) (hK : ContDiffOn ℝ ∞ K W)
    (hf : ContDiffOn ℝ ∞ f W) (hsm : ContDiffOn ℝ ∞ s W) (hh : ContDiffOn ℝ ∞ h W)
    (hhs : ContDiffOn ℝ ∞ hs W)
    (hstr : ∀ y ∈ W, ∀ w, inner ℝ (fderiv ℝ (fun y => v y - f y • K y) y (B y)) w =
      inner ℝ (v y - f y • K y) (fderiv ℝ B y w) - inner ℝ (B y) (K y) * fderiv ℝ f y w
        - (h y - f y * hs y) * fderiv ℝ s y w - fderiv ℝ f y (B y) * inner ℝ (K y) w)
    (htr : ∀ y ∈ W, fderiv ℝ f y (B y) =
      inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y)) / inner ℝ (B y) (K y))
    (hα : ∀ y ∈ W, inner ℝ (B y) (K y) ≠ 0) (hsB : ∀ y ∈ W, fderiv ℝ s y (B y) = 0)
    {x : E3} (hx : x ∈ W) (hhB : fderiv ℝ h x (B x) = 0) (hhsB : fderiv ℝ hs x (B x) = 0)
    (hαB : fderiv ℝ (fun y => inner ℝ (B y) (K y)) x (B x) = 0) (w : E3) :
    inner ℝ (fderiv ℝ (fun y => fderiv ℝ (fun y => v y - f y • K y) y (B y)) x (B x)) w =
      -fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y))) x w
      - (inner ℝ (K x) w / inner ℝ (B x) (K x)) *
          inner ℝ (fderiv ℝ (fun y => v y - f y • K y) x (B x)) (fderiv ℝ B x (B x))
      + ((fderiv ℝ (fun y => inner ℝ (B y) (K y)) x w - inner ℝ (K x) (fderiv ℝ B x w)
          + hs x * fderiv ℝ s x w - inner ℝ (fderiv ℝ K x (B x)) w) / inner ℝ (B x) (K x)) *
          inner ℝ (v x - f x • K x) (fderiv ℝ B x (B x))
      + inner ℝ (v x - f x • K x) (fderiv ℝ (fderiv ℝ B) x (B x) w)
      + inner ℝ (v x - f x • K x) (fderiv ℝ B x (fderiv ℝ B x w))
      - (inner ℝ (K x) w / inner ℝ (B x) (K x)) *
          inner ℝ (v x - f x • K x) (fderiv ℝ (fun y => fderiv ℝ B y (B y)) x (B x)) := by
  have hWx : W ∈ 𝓝 x := hW.mem_nhds hx
  have hU : ContDiffOn ℝ ∞ (fun y => v y - f y • K y) W := hv.sub (hf.smul hK)
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) W := hB.fderiv_of_isOpen hW (by simp)
  have hDU : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => v y - f y • K y)) W := hU.fderiv_of_isOpen hW (by simp)
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  have hDs : ContDiffOn ℝ ∞ (fderiv ℝ s) W := hsm.fderiv_of_isOpen hW (by simp)
  have hαs : ContDiffOn ℝ ∞ (fun y => inner ℝ (B y) (K y)) W := hB.inner ℝ hK
  have hG : ContDiffOn ℝ ∞ (fun y => fderiv ℝ B y (B y)) W := hDB.clm_apply hB
  have hZ : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun y => v y - f y • K y) y (B y)) W := hDU.clm_apply hB
  have hBf : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (B y)) W := hDf.clm_apply hB
  have hg : ContDiffOn ℝ ∞ (fun y => h y - f y * hs y) W := hh.sub (hf.mul hhs)
  have dw : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F),
      DifferentiableAt ℝ (fun _ : E3 => c) x := fun c => differentiableAt_const c
  -- Differentiate the strain identity along `B`.
  have hEq : (fun y => inner ℝ (fderiv ℝ (fun y => v y - f y • K y) y (B y)) w) =ᶠ[𝓝 x] fun y =>
      inner ℝ (v y - f y • K y) (fderiv ℝ B y w) - inner ℝ (B y) (K y) * fderiv ℝ f y w
        - (h y - f y * hs y) * fderiv ℝ s y w - fderiv ℝ f y (B y) * inner ℝ (K y) w :=
    Filter.eventually_of_mem hWx fun y hy => hstr y hy w
  have d1 : DifferentiableAt ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y w)) x :=
    (dAt hU hW hx).inner ℝ ((dAt hDB hW hx).clm_apply (dw w))
  have d2 : DifferentiableAt ℝ (fun y => inner ℝ (B y) (K y) * fderiv ℝ f y w) x :=
    (dAt hαs hW hx).mul ((dAt hDf hW hx).clm_apply (dw w))
  have d3 : DifferentiableAt ℝ (fun y => (h y - f y * hs y) * fderiv ℝ s y w) x :=
    (dAt hg hW hx).mul ((dAt hDs hW hx).clm_apply (dw w))
  have d4 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (B y) * inner ℝ (K y) w) x :=
    (dAt hBf hW hx).mul ((dAt hK hW hx).inner ℝ (dw w))
  have Hsum : HasFDerivAt (fun y =>
      inner ℝ (v y - f y • K y) (fderiv ℝ B y w) - inner ℝ (B y) (K y) * fderiv ℝ f y w
        - (h y - f y * hs y) * fderiv ℝ s y w - fderiv ℝ f y (B y) * inner ℝ (K y) w)
      (fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y w)) x
        - fderiv ℝ (fun y => inner ℝ (B y) (K y) * fderiv ℝ f y w) x
        - fderiv ℝ (fun y => (h y - f y * hs y) * fderiv ℝ s y w) x
        - fderiv ℝ (fun y => fderiv ℝ f y (B y) * inner ℝ (K y) w) x) x :=
    ((d1.hasFDerivAt.sub d2.hasFDerivAt).sub d3.hasFDerivAt).sub d4.hasFDerivAt
  have hA := congrArg (fun L : E3 →L[ℝ] ℝ => L (B x)) hEq.fderiv_eq
  rw [Hsum.fderiv, fderiv_inner_apply ℝ (dAt hZ hW hx) (dw w)] at hA
  have h0w : fderiv ℝ (fun _ : E3 => w) x = 0 := fderiv_const_apply w
  rw [h0w] at hA
  simp only [sub_apply, zero_apply, inner_zero_right, zero_add] at hA
  have e1 : fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y w)) x (B x) =
      inner ℝ (v x - f x • K x) (fderiv ℝ (fderiv ℝ B) x (B x) w) +
        inner ℝ (fderiv ℝ (fun y => v y - f y • K y) x (B x)) (fderiv ℝ B x w) := by
    rw [fderiv_inner_apply ℝ (dAt hU hW hx) ((dAt hDB hW hx).clm_apply (dw w)),
      fderiv_apply_const (dAt hDB hW hx)]
  have e2 : fderiv ℝ (fun y => inner ℝ (B y) (K y) * fderiv ℝ f y w) x (B x) =
      inner ℝ (B x) (K x) * fderiv ℝ (fderiv ℝ f) x (B x) w := by
    rw [fderiv_fun_mul (dAt hαs hW hx) ((dAt hDf hW hx).clm_apply (dw w))]
    simp only [add_apply, smul_apply, smul_eq_mul, hαB, mul_zero, add_zero]
    rw [fderiv_apply_const (dAt hDf hW hx)]
  have eg : fderiv ℝ (fun y => h y - f y * hs y) x (B x) = -(fderiv ℝ f x (B x) * hs x) := by
    rw [fderiv_fun_sub (dAt hh hW hx)
      (show DifferentiableAt ℝ (fun y => f y * hs y) x from (dAt hf hW hx).mul (dAt hhs hW hx)),
      fderiv_fun_mul (dAt hf hW hx) (dAt hhs hW hx)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hhB, hhsB]
    ring
  have e3 : fderiv ℝ (fun y => (h y - f y * hs y) * fderiv ℝ s y w) x (B x) =
      (h x - f x * hs x) * fderiv ℝ (fderiv ℝ s) x (B x) w +
        fderiv ℝ s x w * -(fderiv ℝ f x (B x) * hs x) := by
    rw [fderiv_fun_mul (dAt hg hW hx) ((dAt hDs hW hx).clm_apply (dw w))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_apply_const (dAt hDs hW hx), eg]
  have e4 : fderiv ℝ (fun y => fderiv ℝ f y (B y) * inner ℝ (K y) w) x (B x) =
      fderiv ℝ f x (B x) * inner ℝ (fderiv ℝ K x (B x)) w +
        inner ℝ (K x) w * fderiv ℝ (fun y => fderiv ℝ f y (B y)) x (B x) := by
    rw [fderiv_fun_mul (dAt hBf hW hx) ((dAt hK hW hx).inner ℝ (dw w))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_inner_apply ℝ (dAt hK hW hx) (dw w)]
    simp
  -- Symmetry of second derivatives.
  have sf := (hf.contDiffAt hWx).isSymmSndFDerivAt (by simp) (B x) w
  have eBfw := fderiv_apply_field (dAt hDf hW hx) (dAt hB hW hx) w
  have ss := (hsm.contDiffAt hWx).isSymmSndFDerivAt (by simp) (B x) w
  have hBs0 : fderiv ℝ (fun y => fderiv ℝ s y (B y)) x = 0 := by
    rw [(show (fun y => fderiv ℝ s y (B y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) from
      Filter.eventually_of_mem hWx hsB).fderiv_eq]
    simp
  have eBs := fderiv_apply_field (dAt hDs hW hx) (dAt hB hW hx) w
  rw [hBs0, zero_apply] at eBs
  -- The strain identity at `DB(w)`.
  have hH1 := hstr x hx (fderiv ℝ B x w)
  -- `Bf α = ⟪U, G⟫` near the point.
  have hprod : (fun y => fderiv ℝ f y (B y) * inner ℝ (B y) (K y)) =ᶠ[𝓝 x]
      fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y)) :=
    Filter.eventually_of_mem hWx fun y hy => by
      dsimp only
      rw [htr y hy, div_mul_cancel₀ _ (hα y hy)]
  have hP : ∀ z, fderiv ℝ f x (B x) * fderiv ℝ (fun y => inner ℝ (B y) (K y)) x z +
      inner ℝ (B x) (K x) * fderiv ℝ (fun y => fderiv ℝ f y (B y)) x z =
      fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y))) x z := by
    intro z
    have := congrArg (fun L : E3 →L[ℝ] ℝ => L z) hprod.fderiv_eq
    rw [fderiv_fun_mul (dAt hBf hW hx) (dAt hαs hW hx)] at this
    simpa only [add_apply, smul_apply, smul_eq_mul, add_comm] using this
  have P1 := hP (B x)
  rw [hαB, mul_zero, zero_add] at P1
  have P2 := hP w
  have eDu : fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y))) x (B x) =
      inner ℝ (v x - f x • K x) (fderiv ℝ (fun y => fderiv ℝ B y (B y)) x (B x)) +
        inner ℝ (fderiv ℝ (fun y => v y - f y • K y) x (B x)) (fderiv ℝ B x (B x)) :=
    fderiv_inner_apply ℝ (dAt hU hW hx) (dAt hG hW hx) (B x)
  have hT : inner ℝ (fderiv ℝ (fun y => fderiv ℝ (fun y => v y - f y • K y) y (B y)) x (B x)) w =
      inner ℝ (v x - f x • K x) (fderiv ℝ (fderiv ℝ B) x (B x) w)
        + inner ℝ (v x - f x • K x) (fderiv ℝ B x (fderiv ℝ B x w))
        - fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y))) x w
        + fderiv ℝ f x (B x) * (fderiv ℝ (fun y => inner ℝ (B y) (K y)) x w
          - inner ℝ (K x) (fderiv ℝ B x w) + hs x * fderiv ℝ s x w
          - inner ℝ (fderiv ℝ K x (B x)) w)
        - inner ℝ (K x) w * fderiv ℝ (fun y => fderiv ℝ f y (B y)) x (B x) := by
    linear_combination hA + e1 - e2 - e3 - e4 + hH1 - (h x - f x * hs x) * ss
      + (h x - f x * hs x) * eBs - inner ℝ (B x) (K x) * sf
      + inner ℝ (B x) (K x) * eBfw - P2
  have hDBf : fderiv ℝ (fun y => fderiv ℝ f y (B y)) x (B x) =
      fderiv ℝ (fun y => inner ℝ (v y - f y • K y) (fderiv ℝ B y (B y))) x (B x) /
        inner ℝ (B x) (K x) := by
    rw [eq_div_iff (hα x hx), mul_comm]
    exact P1
  rw [hT, hDBf, eDu, htr x hx]
  field_simp
  ring

/-- **Normalized variation system**. On an open set of the band where `A ≠ 0`,
`U = v - (⟪B, v⟫ / A) K` satisfies `div U = ℓ₁(BU) + ℓ₀(U)` and
`B²U = -∇⟪U, ∇𝓗⟫ + M₁(BU) + M₀(U)` with smooth coefficients (`𝓗 = p + F/2`). Uses
`AngularDefect` for `𝓛_K B♭ = -h_s ds` with `B h_s = 0`. -/
theorem normalized_system {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a)
    (defect : HasRegularDefect V B p s Φ K Ψ a)
    {v : E3 → E3} {h : E3 → ℝ} (hv : ContDiffOn ℝ ∞ v V)
    (hdiv : ∀ x ∈ V, divergence v x = 0)
    (hh : ContDiffOn ℝ ∞ h V) (htransport : ∀ x ∈ V, fderiv ℝ h x (B x) = 0)
    (hstrain : ∀ x ∈ V, ∀ w : E3,
      inner ℝ (fderiv ℝ v x (B x)) w + inner ℝ (B x) (fderiv ℝ v x w) =
        -h x * fderiv ℝ s x w)
    {W : Set E3} (hW : IsOpen W) (hWV : W ⊆ V) (hWA : ∀ x ∈ W, A (s x) ≠ 0) :
    ∃ (ℓ₀ ℓ₁ : E3 → E3 →L[ℝ] ℝ) (M₀ M₁ : E3 → E3 →L[ℝ] E3),
      ContDiffOn ℝ ∞ ℓ₀ W ∧ ContDiffOn ℝ ∞ ℓ₁ W ∧ ContDiffOn ℝ ∞ M₀ W ∧
      ContDiffOn ℝ ∞ M₁ W ∧
      (∀ x ∈ W, divergence (acrossPart B K v s A) x =
        ℓ₁ x (fderiv ℝ (acrossPart B K v s A) x (B x)) + ℓ₀ x (acrossPart B K v s A x)) ∧
      ∀ x ∈ W, fderiv ℝ (fun y => fderiv ℝ (acrossPart B K v s A) y (B y)) x (B x) =
        -gradient (fun y => inner ℝ (acrossPart B K v s A y)
            (gradient (totalPressure B p) y)) x +
          M₁ x (fderiv ℝ (acrossPart B K v s A) x (B x)) + M₀ x (acrossPart B K v s A x) := by
  have hV := band.label.isOpen
  have hsI : ∀ x ∈ V, s x ∈ I := fun x hx => band.label.image_eq ▸ mem_image_of_mem s hx
  have hBs : ContDiffOn ℝ ∞ B W := band.equilibrium.field_smooth.mono hWV
  have hKs : ContDiffOn ℝ ∞ K W := act.action.generator_smooth.mono hWV
  have hss : ContDiffOn ℝ ∞ s W := band.label.smooth.mono hWV
  have hvs : ContDiffOn ℝ ∞ v W := hv.mono hWV
  have hhW : ContDiffOn ℝ ∞ h W := hh.mono hWV
  have hhsW : ContDiffOn ℝ ∞ (labelDefect B s Φ a) W := defect.label_smooth.mono hWV
  have hAs : ContDiffOn ℝ ∞ (fun x => A (s x)) W :=
    (act.pairing_smooth.comp band.label.smooth hsI).mono hWV
  have hfs : ContDiffOn ℝ ∞ (fun y => inner ℝ (B y) (v y) / A (s y)) W :=
    (hBs.inner ℝ hvs).div hAs hWA
  have hpairW : ∀ y ∈ W, inner ℝ (B y) (K y) = A (s y) := fun y hy => act.pairing y (hWV hy)
  have hαW : ∀ y ∈ W, inner ℝ (B y) (K y) ≠ 0 := fun y hy => (hpairW y hy) ▸ hWA y hy
  have hUeq : acrossPart B K v s A =
      fun y => v y - (inner ℝ (B y) (v y) / A (s y)) • K y := rfl
  have hperp : ∀ y ∈ W, inner ℝ (v y - (inner ℝ (B y) (v y) / A (s y)) • K y) (B y) = 0 := by
    intro y hy
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm (B y) (v y), real_inner_comm (B y) (K y), hpairW y hy]
    field_simp [hWA y hy]
    ring
  have hperpE : ∀ y ∈ W, ∀ᶠ z in 𝓝 y,
      inner ℝ (v z - (inner ℝ (B z) (v z) / A (s z)) • K z) (B z) = 0 :=
    fun y hy => Filter.eventually_of_mem (hW.mem_nhds hy) hperp
  have hsK : ∀ y ∈ W, ∀ w, inner ℝ (fderiv ℝ K y (B y)) w + inner ℝ (B y) (fderiv ℝ K y w) =
      -labelDefect B s Φ a y * fderiv ℝ s y w := by
    intro y hy w
    have hcomm : fderiv ℝ K y (B y) = fderiv ℝ B y (K y) := by
      have := act.commute y (hWV hy)
      rw [VectorField.lieBracket_eq] at this
      exact (sub_eq_zero.mp this).symm
    have hlie := defect.label_lie_eq y (hWV hy) w
    simp only [lieMagneticForm] at hlie
    rw [hcomm]
    exact hlie
  have hsB : ∀ y ∈ W, fderiv ℝ s y (B y) = 0 := fun y hy => by
    rw [fderiv_eq_inner_gradient, real_inner_comm]
    exact band.label.tangent y (hWV hy)
  have hstrW := fun y (hy : y ∈ W) w => strain_across (dAt hBs hW hy) (dAt hvs hW hy)
    (dAt hKs hW hy) (dAt hfs hW hy) (hperpE y hy) (hstrain y (hWV hy)) (hsK y hy) w
  have htrW := fun y (hy : y ∈ W) => transport_across (dAt hBs hW hy) (dAt hvs hW hy)
    (dAt hKs hW hy) (dAt hfs hW hy) (hperpE y hy) (hstrain y (hWV hy)) (hsK y hy)
    (hsB y hy) (hαW y hy)
  have hαB : ∀ x ∈ W, fderiv ℝ (fun y => inner ℝ (B y) (K y)) x (B x) = 0 := by
    intro x hx
    have hI : I ∈ 𝓝 (s x) := band.label.image_eq ▸
      label_image_mem_nhds hV band.label.smooth band.label.regular (hWV hx) (hV.mem_nhds (hWV hx))
    have hAd : DifferentiableAt ℝ A (s x) :=
      (act.pairing_smooth.differentiableOn (by simp)).differentiableAt hI
    have heq : (fun y => inner ℝ (B y) (K y)) =ᶠ[𝓝 x] (A ∘ s) :=
      Filter.eventually_of_mem (hW.mem_nhds hx) hpairW
    rw [heq.fderiv_eq, fderiv_comp x hAd (dAt hss hW hx), ContinuousLinearMap.comp_apply,
      hsB x hx, map_zero]
  -- smoothness of the pieces of the coefficients
  have hαs : ContDiffOn ℝ ∞ (fun x => inner ℝ (B x) (K x)) W := hBs.inner ℝ hKs
  have hαinv : ContDiffOn ℝ ∞ (fun x => (inner ℝ (B x) (K x))⁻¹) W := hαs.inv hαW
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) W := hBs.fderiv_of_isOpen hW (by simp)
  have hDK : ContDiffOn ℝ ∞ (fderiv ℝ K) W := hKs.fderiv_of_isOpen hW (by simp)
  have hDs : ContDiffOn ℝ ∞ (fderiv ℝ s) W := hss.fderiv_of_isOpen hW (by simp)
  have hDα : ContDiffOn ℝ ∞ (fderiv ℝ (fun x => inner ℝ (B x) (K x))) W := hαs.fderiv_of_isOpen hW (by simp)
  have hG : ContDiffOn ℝ ∞ (fun y => fderiv ℝ B y (B y)) W := hDB.clm_apply hBs
  have hDG : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => fderiv ℝ B y (B y)) x (B x)) W :=
    (hG.fderiv_of_isOpen hW (by simp)).clm_apply hBs
  have hD2B : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ B) x (B x)) W :=
    (hDB.fderiv_of_isOpen hW (by simp)).clm_apply hBs
  refine ⟨fun x => (inner ℝ (B x) (K x))⁻¹ • (-innerL (fderiv ℝ B x (K x)) +
      ((inner ℝ (B x) (K x))⁻¹ * inner ℝ (K x) (K x)) • innerL (fderiv ℝ B x (B x))),
    fun x => (inner ℝ (B x) (K x))⁻¹ • innerL (K x),
    fun x => transposeE (((inner ℝ (B x) (K x))⁻¹ • (fderiv ℝ (fun x => inner ℝ (B x) (K x)) x -
        (innerL (K x)).comp (fderiv ℝ B x) + labelDefect B s Φ a x • fderiv ℝ s x -
        innerL (fderiv ℝ K x (B x)))).smulRight (fderiv ℝ B x (B x)) +
      fderiv ℝ (fderiv ℝ B) x (B x) + (fderiv ℝ B x).comp (fderiv ℝ B x) -
      ((inner ℝ (B x) (K x))⁻¹ • innerL (K x)).smulRight (fderiv ℝ (fun y => fderiv ℝ B y (B y)) x (B x))),
    fun x => transposeE (-(((inner ℝ (B x) (K x))⁻¹ • innerL (K x)).smulRight (fderiv ℝ B x (B x)))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hαinv.smul ((contDiffOn_innerL (hDB.clm_apply hKs)).neg.add
      ((hαinv.mul (hKs.inner ℝ hKs)).smul (contDiffOn_innerL hG)))
  · exact hαinv.smul (contDiffOn_innerL hKs)
  · have hlam := hαinv.smul (((hDα.sub ((contDiffOn_innerL hKs).clm_comp hDB)).add
      (hhsW.smul hDs)).sub (contDiffOn_innerL (hDK.clm_apply hBs)))
    have hN := (((hlam.smulRight hG).add hD2B).add (hDB.clm_comp hDB)).sub
      ((hαinv.smul (contDiffOn_innerL hKs)).smulRight hDG)
    exact contDiffOn_transposeE hN
  · exact contDiffOn_transposeE ((hαinv.smul (contDiffOn_innerL hKs)).smulRight hG).neg
  · intro x hx
    rw [hUeq, divergence_across (dAt hvs hW hx) (dAt hKs hW hx) (dAt hfs hW hx)
      (hdiv x (hWV hx)) (act.solenoidal x (hWV hx))]
    have e := hstrW x hx (K x)
    rw [act.tangent x (hWV hx), mul_zero, sub_zero, htrW x hx] at e
    have ha : inner ℝ (B x) (K x) * (inner ℝ (B x) (K x))⁻¹ = 1 := mul_inv_cancel₀ (hαW x hx)
    have c1 := real_inner_comm
      (fderiv ℝ (fun y => v y - (inner ℝ (B y) (v y) / A (s y)) • K y) x (B x)) (K x)
    have c2 := real_inner_comm (v x - (inner ℝ (B x) (v x) / A (s x)) • K x)
      (fderiv ℝ B x (K x))
    have c3 := real_inner_comm (v x - (inner ℝ (B x) (v x) / A (s x)) • K x)
      (fderiv ℝ B x (B x))
    simp only [smul_apply, add_apply, neg_apply, innerL_apply, smul_eq_mul]
    linear_combination (-(inner ℝ (B x) (K x))⁻¹) * e
      + fderiv ℝ (fun y => inner ℝ (B y) (v y) / A (s y)) x (K x) * ha
      - (inner ℝ (B x) (K x))⁻¹ * c1 + (inner ℝ (B x) (K x))⁻¹ * c2
      - ((inner ℝ (B x) (K x))⁻¹ * (inner ℝ (B x) (K x))⁻¹ * inner ℝ (K x) (K x)) * c3
  · intro x hx
    rw [hUeq]
    apply ext_inner_right ℝ
    intro w
    have hsc := second_across hW hBs hvs hKs hfs hss hhW hhsW (fun y hy => hstrW y hy) htrW
      hαW hsB hx (htransport x (hWV hx)) (defect.label_transport x (hWV hx)) (hαB x hx) w
    have hu : (fun y => inner ℝ (v y - (inner ℝ (B y) (v y) / A (s y)) • K y)
        (gradient (totalPressure B p) y)) =ᶠ[𝓝 x]
        (fun y => inner ℝ (v y - (inner ℝ (B y) (v y) / A (s y)) • K y)
          (fderiv ℝ B y (B y))) :=
      Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy => by
        dsimp only
        rw [field_convective band.equilibrium (hWV hy)]
    rw [inner_add_left, inner_add_left, inner_neg_left, ← fderiv_eq_inner_gradient,
      hu.fderiv_eq, inner_transposeE, inner_transposeE, hsc]
    simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerL_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul,
      inner_add_right, inner_sub_right, inner_neg_right, inner_smul_right]
    ring

end NonzeroJoin

end QS
