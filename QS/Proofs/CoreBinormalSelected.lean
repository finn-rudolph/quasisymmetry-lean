module

public import QS.Proofs.CoreBinormalSkew
public import QS.Proofs.CoreBinormalTransverse
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationSecond
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! On the selected circles DH = 0, the generating field is a bounded
multiple of B plus a uniformly small multiple of B × ∇H. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem selected_of_normal (hS : Setting W B K p) (hx : x ∈ W)
    (hg : gradient Ψ x = cross (B x) (K x)) (h : fderiv ℝ Ψ x (rawL B p x) = 0) :
    driftH B p x = 0 := by
  have hk := hS.H_killed hx
  rw [fderiv_eq_inner_gradient, real_inner_comm] at hk
  rw [fderiv_eq_inner_gradient, hg, rawL, inner_cross_eq, cross_cross_eq,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, hk, zero_mul,
    zero_sub, neg_eq_zero] at h
  rw [driftH, fderiv_eq_inner_gradient, real_inner_comm]
  exact (mul_eq_zero.mp h).resolve_left (by
    rw [real_inner_comm _ (K x)]
    exact hS.pairing_ne x hx)

@[expose] noncomputable def ratio (B K : E3 → E3) (x : E3) :=
  inner ℝ (K x) (B x) / inner ℝ (B x) (B x)
@[expose] noncomputable def offset (B K : E3 → E3) (x : E3) :=
  K x - ratio B K x • B x
@[expose] noncomputable def slopeK (B K : E3 → E3) (p : E3 → ℝ) (x : E3) :=
  inner ℝ (offset B K x) (rawL B p x) / ‖rawL B p x‖ ^ 2

theorem field_self_ne (hS : Setting W B K p) (hx : x ∈ W) : inner ℝ (B x) (B x) ≠ 0 := by
  rw [real_inner_self_eq_norm_sq]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr fun h =>
    hS.pairing_ne x hx (by rw [angularPairing, h, inner_zero_left]))

theorem ratio_cont (hS : Setting W B K p) (hx : x ∈ W) :
    ContinuousAt (ratio B K) x := by
  have hb := hS.field_smooth.continuousOn.continuousAt (hS.isOpen.mem_nhds hx)
  have hk := hS.generator_smooth.continuousOn.continuousAt (hS.isOpen.mem_nhds hx)
  exact (hk.inner (𝕜 := ℝ) hb).div (hb.inner (𝕜 := ℝ) hb) (field_self_ne hS hx)

theorem slope_cont (hS : Setting W B K p) (hx : x ∈ W) (hne : rawL B p x ≠ 0) :
    ContinuousAt (slopeK B K p) x := by
  have hb := hS.field_smooth.continuousOn.continuousAt (hS.isOpen.mem_nhds hx)
  have hk := hS.generator_smooth.continuousOn.continuousAt (hS.isOpen.mem_nhds hx)
  have hl := (rawL_smooth hS).continuousOn.continuousAt (hS.isOpen.mem_nhds hx)
  exact ((hk.sub ((ratio_cont hS hx).smul hb)).inner (𝕜 := ℝ) hl).div (hl.norm.pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))

theorem slope_zero (hS : Setting W B K p) (hx : x ∈ W)
    (fr : IsKernelFrame B K p Ψ o e r c x) (hc : 0 < c) : slopeK B K p x = 0 := by
  have he : K x = c⁻¹ • B x := by
    rw [fr.field_eq, fr.generator_eq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [slopeK, offset, ratio, he, real_inner_smul_left, mul_div_cancel_right₀ _
    (field_self_ne hS hx), sub_self, inner_zero_left, zero_div]

theorem selected_field (hS : Setting W B K p) (hx : x ∈ W) (hne : rawL B p x ≠ 0)
    (hd : driftH B p x = 0) :
    K x = ratio B K x • B x + slopeK B K p x • rawL B p x := by
  have hb : inner ℝ (offset B K x) (B x) = 0 := by
    rw [offset, ratio, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _
      (field_self_ne hS hx), sub_self]
  have hg : inner ℝ (offset B K x) (gradient (totalPressure B p) x) = 0 := by
    rw [offset, inner_sub_left, real_inner_smul_left, real_inner_comm _ (K x),
      real_inner_comm _ (B x), ← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient, hS.H_killed hx,
      show fderiv ℝ (totalPressure B p) x (B x) = 0 from hd, mul_zero, sub_zero]
  have hh : ‖rawL B p x‖ ^ 2 • offset B K x =
      inner ℝ (offset B K x) (rawL B p x) • rawL B p x := smul_of_inner_eq_zero hb hg
  have hz : slopeK B K p x • rawL B p x = offset B K x := by
    rw [slopeK, div_eq_inv_mul, mul_smul, ← hh, inv_smul_smul₀
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))]
  rw [hz, offset, add_sub_cancel]

@[expose] noncomputable def surrogate (B K : E3 → E3) (p g : E3 → ℝ) (y : E3) :=
  ratio B K y * dirB B g y + slopeK B K p y * dirB (rawL B p) g y

theorem surrogate_eq (hS : Setting W B K p) (hx : x ∈ W) (hne : rawL B p x ≠ 0)
    (hd : driftH B p x = 0) (g : E3 → ℝ) :
    dirB K g x = surrogate B K p g x := by
  rw [surrogate, ← fderiv_eq_dirB, ← fderiv_eq_dirB, ← fderiv_eq_dirB,
    selected_field hS hx hne hd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem Regime.K_small (H : Regime U Γ s I W B K p Ψ o e r c) :
    H.tube.Tiny (surrogate B K p (mainCoeff o e r (varU B K o e))) := by
  intro x hx P ht
  have hs := slope_cont H.setting (H.incl hx) (binormal_core (H.frame x hx) H.circle hx H.pos).1
  have ha := (H.D_small x hx P ht).mul (ratio_cont H.setting (H.incl hx))
  have hb := Scan.Reads.mul (H.L_bound x hx P ht) hs
  rw [slope_zero H.setting (H.incl hx) (H.frame x hx) H.pos, zero_mul] at hb
  rw [mul_zero] at ha
  rw [show (0 : ℝ) = 0 + 0 by simp]
  exact ha.add hb

end QS.CoreBinormal
