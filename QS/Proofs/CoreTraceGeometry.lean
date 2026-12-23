module

public import QS.Proofs.CoreTraceKernel
public import QS.Proofs.CoreTraceTransport
public import QS.Proofs.CoreVariationSixth
import QS.Proofs.ZeroMomentBracketCross
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Verifying the kernel hypotheses at a single core point. Only orders zero and one of rotation
agreement enter. -/

public section
namespace QS.CoreTrace
open CoreVariation Filter Topology Set

/-- Spatial matrix of the magnetic derivative. -/
@[expose] noncomputable def matrixAt (B : E3 → E3) (x : E3) (i j : Fin 3) :=
  pd j (comp B i) x

/-- All coefficients of the kernel test, evaluated at one point. -/
structure Guards (B : E3 → E3) (p : E3 → ℝ) (e x : E3) : Prop where
  axes : Axes (B x) (gradient (totalPressure B p) x) e
  p_eq : ∑ m, rowP B p m x * e m = 0
  shear : ∑ i, gradient (totalPressure B p) x i * (∑ j, matrixAt B x i j * e j) ≠ 0
  drift : ∑ m, pd m (driftH B p) x * e m ≠ 0

variable {W : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {x e : E3}

private theorem make_axes {b c : E3} {t : ℝ} (ht : t ≠ 0) (hb : b ≠ 0) (he : ‖e‖ = 1)
    (hbe : inner ℝ b e = 0) (hc : t • c = cross e b) : Axes b c e := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have hbe0 : cross b e ≠ 0 := by
    have h : 0 < ‖b‖ := norm_pos_iff.mpr hb
    intro hz
    have hz' := norm_cross_sq_eq b e
    rw [hz, norm_zero, he, hbe] at hz'
    nlinarith
  have hbc : cross b c = (t⁻¹ * ‖b‖ ^ 2) • e := by
    have h : t • cross b c = ‖b‖ ^ 2 • e := by
      rw [← cross_smul_right, hc, cross_cross_eq, hbe, zero_smul, sub_zero,
        real_inner_self_eq_norm_sq]
    rw [mul_smul, ← h, inv_smul_smul₀ ht]
  have hbc0 : cross b c ≠ 0 := by
    rw [hbc]
    exact smul_ne_zero (mul_ne_zero (inv_ne_zero ht) (pow_ne_zero _
      (norm_ne_zero_iff.mpr hb))) he0
  refine ⟨hbc0, he0, along_cross hbc0 hbc, along_cross hbe0 (s := -t) ?_⟩
  rw [neg_smul, hc, cross_swap b e]

/-- Differentiate K H = 0 along e. This gives the needed component of
D_B c directly, without differentiating a frame along the circle. -/
private theorem dce (hS : Setting W B K p) (hx : x ∈ W) {t : ℝ} (ht : t ≠ 0)
    (hk : K x = t • B x) (hd : fderiv ℝ K x e = 0) :
    inner ℝ (fderiv ℝ (gradient (totalPressure B p)) x e) (B x) = 0 := by
  have hev : (fun y => inner ℝ (gradient (totalPressure B p) y) (K y)) =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (hS.isOpen.mem_nhds hx) fun y hy => hS.inner_c_generator hy
  have h := congrArg (fun L : E3 →L[ℝ] ℝ => L e) hev.fderiv_eq
  simp only [fderiv_const_apply, zero_apply] at h
  rw [fderiv_inner_apply ℝ (hS.dc hx) (hS.dK hx), hd, inner_zero_right, zero_add, hk,
    inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left ht

theorem guards_of_core {U Γ : Set E3} {s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {o : E3} {r : ℝ} (hcirc : IsAxisCircle Γ o e r) (hmatch : MatchesRotationToAllOrders Γ K o e)
    (hS : Setting W B K p) (hx : x ∈ Γ) (hxW : x ∈ W)
    (htest : inner ℝ e (primitiveHessian Ψ x e) ≠ 0) : Guards B p e x := by
  let t := A₀ / F₀
  have ht : t ≠ 0 := div_ne_zero hC.pairing_pos.ne' hC.axial.positive.ne'
  have hk : K x = t • B x := hC.generator x hx
  have hb : B x ≠ 0 := by
    intro h
    exact hS.pairing_ne x hxW (by simp [angularPairing, h])
  have hbe : inner ℝ (B x) e = 0 := by
    apply mul_left_cancel₀ ht
    rw [mul_zero, ← real_inner_smul_left, ← hk, eq_of_matches hmatch hx]
    exact inner_cross_self_left _ _
  have hd : ∀ v, fderiv ℝ K x v = cross e v := fun v => by
    rw [fderiv_eq_of_matches hmatch hx (hS.dK hxW), fderiv_rot_apply]
  have hde : fderiv ℝ K x e = 0 := by rw [hd, cross_self_eq_zero]
  have hc : t • gradient (totalPressure B p) x = cross e (B x) := by
    rw [← hS.field_accel hxW, ← map_smul, ← hk, ← hS.fderiv_generator_field hxW, hd]
  have hm : inner ℝ (gradient (totalPressure B p) x) (fderiv ℝ B x e) ≠ 0 := by
    intro hz
    have hev : gradient Ψ =ᶠ[𝓝 x] fun y => cross (B y) (K y) :=
      Filter.eventually_of_mem (hF.equilibrium.isOpen.mem_nhds (hF.axis.1 hx))
        (fun y hy => hC.extended.primitive.gradient_eq y hy)
    apply htest
    rw [primitiveHessian, hev.fderiv_eq, ZeroMoment.fderiv_cross_apply (hS.dB hxW) (hS.dK hxW),
      hde, cross_zero_right, add_zero, hk, cross_smul_right, inner_smul_right,
      ← inner_cross_eq, real_inner_comm (B x), ← inner_cross_eq,
      cross_swap (B x) e, ← hc, inner_neg_left, real_inner_smul_left, hz]
    ring
  have hdc := dce hS hxW ht hk hde
  refine ⟨make_axes ht hb hcirc.1 hbe hc, ?_, ?_, ?_⟩
  · have heq : ∀ m, rowP B p m x =
        2 * fderiv ℝ (gradient (totalPressure B p)) x (B x) m := by
      intro m
      rw [rowP, ← fderiv_eq_dirB, ← fderiv_component (hS.dc hxW) m,
        show (fun z => gradient (totalPressure B p) z m) = pd m (totalPressure B p) from
          funext fun z => gradient_apply _ _ _]
    simp only [heq, mul_assoc, ← Finset.mul_sum, ← inner_sum]
    rw [inner_fderiv_gradient_symm (hS.H_at hxW), hdc, mul_zero]
  · have heq : ∀ i, ∑ j, matrixAt B x i j * e j = fderiv ℝ B x e i := by
      intro i
      simp only [matrixAt, pd_comp (hS.dB hxW), Fin.sum_univ_three]
      rw [E3.endo_apply_eq _ e]
      ring
    simp only [heq, ← inner_sum]
    exact hm
  · have h := hS.fderiv_driftH_apply hxW e
    rw [hdc, add_zero, fderiv_eq_sum_pd] at h
    simp only [mul_comm (pd _ _ _), h]
    exact hm

end QS.CoreTrace
