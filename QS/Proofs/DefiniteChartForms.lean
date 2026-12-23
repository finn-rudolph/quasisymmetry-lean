module

public import QS.Proofs.DefiniteChartField
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.PrimitiveRankProjection
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Recover both Boozer forms through zero flux. The angular coefficient
I comes from pairing with Y. The radial coefficient β is smooth with parameters
by division in one Cartesian variable. -/

public section

namespace QS.DefiniteDisk.Chart

open Set BoozerDisk
open scoped ContDiff Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ} {d : BoozerDisk} {Q : ℝ → ℝ}

theorem FieldChart.volume (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    strengthSq B (d.X y) * Q (ψ y.2) * d.S y = 1 := by
  by_cases hz : y.2 ≠ 0
  · exact h.volume_off hF hC hy hz
  have hdx : ContDiffOn ℝ ∞ (fderiv ℝ d.X) d.domain :=
    h.smooth.fderiv_of_isOpen (isOpen_domain _) (by simp)
  have hs : ContDiffOn ℝ ∞ d.S d.domain :=
    ContDiffOn.inner ℝ (hdx.clm_apply contDiffOn_const)
      (contDiffOn_cross (hdx.clm_apply contDiffOn_const) (hdx.clm_apply contDiffOn_const))
  have hq : ContDiffOn ℝ ∞ (fun w => Q (ψ w.2)) d.domain :=
    h.smooth_Q.comp (smooth_psi.comp_contDiffOn contDiffOn_snd) (fun _ hw => mem_flux hw.2)
  have hb : ContDiffOn ℝ ∞ (fun w => strengthSq B (d.X w)) d.domain :=
    (PrimitiveRank.contDiffOn_strengthSq hF).comp h.smooth (fun w hw => h.image ⟨w,hw,rfl⟩)
  exact eq_along (δ := d.δ) hy
    (a := fun w => strengthSq B (d.X w) * Q (ψ w.2) * d.S w) (b := fun _ => 1)
    ((hb.mul hq).mul hs).continuousOn continuousOn_const (fun t => (y.1,t,0)) (by fun_prop)
    (Prod.ext rfl (not_ne_iff.mp hz).symm)
    (fun _ ht hm => h.volume_off hF hC hm (fun he => ht (congrArg Prod.fst he)))

theorem FieldChart.contravariant (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    B (d.X y) = (d.S y)⁻¹ • d.W y := by
  have hx := h.image (mem_image_of_mem d.X hy)
  rw [PrimitiveRank.field_eq_smul_boozer hF hx, h.field y hy, smul_smul,
    eq_inv_of_mul_eq_one_left (h.volume hF hC hy)]

theorem FieldChart.longitudinal (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hact : IsFreeCircleAction U Φ K) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    inner ℝ (B (d.X y)) (d.Xl y) = d.G (ψ y.2) := by
  rw [h.generator hact hy]
  exact h.pairing y hy

theorem FieldChart.angular (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hF : IsAngularFilling U Γ B p s I) (hact : IsFreeCircleAction U Φ K)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) :
    y.2.1 * inner ℝ (B (d.X y)) (d.Xv y) - y.2.2 * inner ℝ (B (d.X y)) (d.Xu y) =
      ((Q (ψ y.2))⁻¹ - d.G (ψ y.2)) / d.omega (ψ y.2) := by
  have hx := h.image (mem_image_of_mem d.X hy)
  have hY : inner ℝ (B (d.X y)) (boozerField B (d.X y)) = 1 := by
    rw [boozerField, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (PrimitiveRank.strengthSq_ne_zero hF hx)
  rw [h.field y hy, real_inner_smul_right, W, inner_add_right, h.longitudinal hact hy,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hY
  rw [eq_div_iff (h.ne_speed _ (mem_flux hy.2))]
  have hne := h.ne_Q _ (mem_flux hy.2)
  apply mul_left_cancel₀ hne
  rw [mul_sub _ _ (d.G _), mul_inv_cancel₀ hne]
  linarith only [hY]

theorem FieldChart.exists_covariant (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hF : IsAngularFilling U Γ B p s I) (hact : IsFreeCircleAction U Φ K) :
    ∃ β J, ContDiffOn ℝ ∞ β d.domain ∧ ContDiffOn ℝ ∞ J d.fluxes ∧
      ∀ y ∈ d.domain,
        inner ℝ (B (d.X y)) (d.Xu y) = y.2.1 * β y - y.2.2 * J (ψ y.2) ∧
        inner ℝ (B (d.X y)) (d.Xv y) = y.2.2 * β y + y.2.1 * J (ψ y.2) := by
  let i := fun t => ((Q t)⁻¹ - d.G t) / d.omega t
  have hi : ContDiffOn ℝ ∞ i d.fluxes :=
    ((h.smooth_Q.inv h.ne_Q).sub h.smooth_G).div h.smooth_speed h.ne_speed
  have h0 : i 0 = 0 := by
    have hh := h.angular hF hact (axis_mem_domain h.pos 0)
    simpa [i] using hh.symm
  obtain ⟨D,hD,hE⟩ := smooth_division (r := d.δ) hi h0
  let J := fun t => D t / 2
  have hJ : ContDiffOn ℝ ∞ J d.fluxes := hD.div_const _
  have hj : ContDiffOn ℝ ∞ (fun y => J (ψ y.2)) d.domain :=
    hJ.comp (smooth_psi.comp_contDiffOn contDiffOn_snd) (fun _ hy => mem_flux hy.2)
  let a := fun y => inner ℝ (B (d.X y)) (d.Xu y) + y.2.2 * J (ψ y.2)
  let b := fun y => inner ℝ (B (d.X y)) (d.Xv y) - y.2.1 * J (ψ y.2)
  have hB := hF.equilibrium.field_smooth.comp h.smooth (fun y hy => h.image ⟨y,hy,rfl⟩)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ d.X) d.domain :=
    h.smooth.fderiv_of_isOpen (isOpen_domain d) (by simp)
  have ha : ContDiffOn ℝ ∞ a d.domain :=
    (ContDiffOn.inner ℝ hB (hd.clm_apply contDiffOn_const)).add (contDiffOn_snd.snd.mul hj)
  have hb : ContDiffOn ℝ ∞ b d.domain :=
    (ContDiffOn.inner ℝ hB (hd.clm_apply contDiffOn_const)).sub (contDiffOn_snd.fst.mul hj)
  have he : ∀ y ∈ d.domain, y.2.1 * b y = y.2.2 * a y := by
    intro y hy
    have hh := (h.angular hF hact hy).trans (hE _ (mem_flux hy.2))
    unfold a b J ψ q
    unfold ψ q at hh
    linarith only [hh]
  obtain ⟨β,hβ,hcoeff⟩ := divide_radial (δ := d.δ) ha hb he
  exact ⟨β,J,hβ,hJ,fun y hy => ⟨eq_sub_of_add_eq (hcoeff y hy).1,
    eq_add_of_sub_eq (hcoeff y hy).2⟩⟩

theorem FieldChart.finish (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ D : BoozerDisk, IsBoozerChart U Γ B p Φ D := by
  obtain ⟨β,J,hβ,hJ,he⟩ := h.exists_covariant hF hC.extended.action
  exact ⟨{d with β := β, J := J}, h.pos, h.smooth, h.image, h.fibers, h.base, h.action, hβ,
    h.smooth_G, hJ, h.smooth_speed, h.smooth_pressure, h.pressure,
    fun _ hy => h.contravariant hF hC hy, fun _ hy => h.longitudinal hC.extended.action hy,
    fun y hy => (he y hy).1, fun y hy => (he y hy).2⟩

end QS.DefiniteDisk.Chart
