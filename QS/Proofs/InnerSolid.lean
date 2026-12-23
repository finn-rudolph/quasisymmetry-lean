module

public import QS.Proofs.InnerTube
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The tube is a solid torus (step C5.5)

The image `U' = E(ℝ × {|ζ| < ε})` is an open solid torus. On `U'` without
the line, `w` takes the values `0 < w < ε²` and has nonzero gradient. The
level `w = t` is the image of `[0, L]` times a circle, compact and
connected.
-/

public section

namespace QS.Inner

open Set Filter Topology Metric
open scoped ContDiff

private noncomputable def scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (ha : 0 < a) : F ≃L[ℝ] F where
  toFun x := a • x
  invFun x := a⁻¹ • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv _ := inv_smul_smul₀ ha.ne' _
  right_inv _ := smul_inv_smul₀ ha.ne' _

private theorem scale_period {L : ℝ} (h : 0 < L) (x y : ℝ) :
    (∃ k : ℤ, (L / (2 * Real.pi)) * x - (L / (2 * Real.pi)) * y = k * L) ↔ SameAngle x y := by
  have hh : (2 * Real.pi) ≠ 0 := (by positivity)
  have he (k : ℤ) : L / (2 * Real.pi) * x - L / (2 * Real.pi) * y - k * L =
      (L / (2 * Real.pi)) * (x - y - k * (2 * Real.pi)) := by field_simp
  apply exists_congr
  intro k
  rw [← sub_eq_zero, he, mul_eq_zero,
    or_iff_right (div_ne_zero h.ne' hh), sub_eq_zero]

namespace Tube

variable {U G : Set E3} {w : E3 → ℝ} {E : ℝ × ℂ → E3} {L ε t : ℝ}
    (h : Tube U G w E L ε)
include h

/-- The tube is an open solid torus. -/
theorem solid : IsOpenSolidTorus (E '' cylinder ε) := by
  let A : ℝ ≃L[ℝ] ℝ := scale (L / (2 * Real.pi)) (div_pos h.period (by positivity))
  let C := Complex.equivRealProdCLM.symm.trans (scale ε h.pos)
  let F := A.prodCongr C
  have iff (z : Space) : F z ∈ cylinder ε ↔ z ∈ solidCover := by
    change ‖ε • Complex.equivRealProdCLM.symm z.2‖ < ε ↔ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.pos, mul_lt_iff_lt_one_right h.pos,
      ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,Complex.normSq_apply]
    simp [solidCover, Complex.equivRealProdCLM_symm_apply, sq]
  have eq : F '' solidCover = cylinder ε := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (iff y).mpr hy
    · exact fun hz => ⟨F.symm z,(iff _).mp (by rwa [F.apply_symm_apply]),F.apply_symm_apply z⟩
  have H (z) (hz : z ∈ solidCover) := (iff z).mpr hz
  refine ⟨E ∘ F,fun z hz => (((h.an _ (H z hz)).comp
    (F.toContinuousLinearMap.analyticAt z)).contDiffAt).contDiffWithinAt,?_,?_,?_⟩
  · rw [image_comp,eq]
  · intro z hz
    rw [fderiv_comp _ (h.an _ (H z hz)).differentiableAt F.differentiableAt,F.hasFDerivAt.fderiv]
    exact (h.bij _ (H z hz)).comp F.bijective
  · intro z hz y hy
    rw [Function.comp_apply,Function.comp_apply,h.fibre _ (H z hz) _ (H y hy)]
    exact and_congr C.injective.eq_iff (scale_period h.period z.1 y.1)

/-- The line lies in the tube. -/
theorem sub : G ⊆ E '' cylinder ε := by
  rw [← h.axis]
  rintro _ ⟨t,rfl⟩
  exact ⟨(t,0), show ‖(0 : ℂ)‖ < ε by simpa using h.pos,rfl⟩

/-- `w = 0` on the line. -/
theorem zero {x : E3} (hx : x ∈ G) : w x = 0 := by
  rw [← h.axis] at hx
  obtain ⟨t,rfl⟩ := hx
  simpa using h.radius (t,0) (by change ‖(0 : ℂ)‖ < ε; simpa using h.pos)

/-- Off the line, `0 < w < ε²` in the tube. -/
theorem bounds {x : E3} (hx : x ∈ E '' cylinder ε \ G) : 0 < w x ∧ w x < ε^2 := by
  obtain ⟨⟨z,hz,rfl⟩,hne⟩ := hx
  have hn : z.2 ≠ 0 := by
    intro he
    apply hne
    rw [← h.axis]
    exact ⟨z.1,by rw [← he]⟩
  rw [h.radius z hz]
  exact ⟨pow_pos (norm_pos_iff.mpr hn) _,sq_lt_sq' ((neg_lt_zero.mpr h.pos).trans_le
    (norm_nonneg _)) hz⟩

/-- Off the line, `∇w ≠ 0` in the tube. -/
theorem regular (hw : AnalyticOnNhd ℝ w U) {x : E3} (hx : x ∈ E '' cylinder ε \ G) :
    gradient w x ≠ 0 := by
  have hp := (h.bounds hx).1
  obtain ⟨z,hz,rfl⟩ := hx.1
  let k := fun r : ℝ => (z.1,r • z.2)
  have he : k 1 = z := by simp [k]
  have hd : HasDerivAt k (0,z.2) 1 := by
    simpa only [one_smul] using (hasDerivAt_const (1 : ℝ) z.1).prodMk
      ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
  have hk : HasDerivAt (w ∘ E ∘ k) (2 * w (E z)) 1 := by
    have H : HasDerivAt (fun r : ℝ => r^2 * w (E z)) (2 * w (E z)) 1 := by
      simpa using ((hasDerivAt_id' (1 : ℝ)).fun_pow 2).mul_const (w (E z))
    apply H.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually ((open_cylinder ε).eventually_mem
      (show k 1 ∈ cylinder ε by rwa [he]))] with r hr
    simp only [Function.comp_apply, h.radius _ hr, h.radius z hz, k, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have ha : AnalyticAt ℝ E (k 1) := by rw [he]; exact h.an z hz
  have hb : AnalyticAt ℝ w ((E ∘ k) 1) := by rw [Function.comp_apply,he]; exact hw _ (h.mem hz)
  have H := hk.unique (hb.differentiableAt.hasFDerivAt.comp_hasDerivAt 1
    (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 1 hd))
  intro hg
  rw [Function.comp_apply, he, fderiv_eq_inner_gradient, hg, inner_zero_left] at H
  exact (mul_pos two_pos hp).ne' H

/-- The level `w = t` is the image of `[0, L]` times the circle of radius `√t`. -/
theorem leaf_eq (ht : 0 < t) (hlt : t < ε ^ 2) :
    leaf (E '' cylinder ε \ G) w t =
      E '' (Icc 0 L ×ˢ sphere (0 : ℂ) (Real.sqrt t)) := by
  ext x
  have hr := Real.sqrt_lt ht.le h.pos.le |>.mpr hlt
  constructor
  · rintro ⟨⟨⟨z,hz,rfl⟩,-⟩,rfl⟩
    obtain ⟨r,hL,he⟩ := h.reduce z hz
    exact ⟨(r,z.2),⟨hL,by simp [h.radius _ hz]⟩,he⟩
  · rintro ⟨z,⟨_,hz⟩,rfl⟩
    have he : ‖z.2‖ = Real.sqrt t := by simpa [mem_sphere] using hz
    have hm : z ∈ cylinder ε := he.trans_lt hr
    have hw := (h.radius z hm).trans ((congrArg (· ^ 2) he).trans (Real.sq_sqrt ht.le))
    exact ⟨⟨⟨z,hm,rfl⟩,fun hg => ht.ne ((h.zero hg).symm.trans hw)⟩,hw⟩

/-- The levels of `w` in the tube are compact and connected. -/
theorem surface (ht : 0 < t) (hlt : t < ε ^ 2) :
    IsCompact (leaf (E '' cylinder ε \ G) w t) ∧ IsConnected (leaf (E '' cylinder ε \ G) w t) := by
  rw [h.leaf_eq ht hlt]
  have hc : ContinuousOn E (Icc 0 L ×ˢ sphere (0 : ℂ) (Real.sqrt t)) := by
    refine h.an.continuousOn.mono fun z hz => ?_
    have he : ‖z.2‖ = Real.sqrt t := by simpa [mem_sphere] using hz.2
    exact he.trans_lt ((Real.sqrt_lt ht.le h.pos.le).mpr hlt)
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact ⟨(isCompact_Icc.prod (isCompact_sphere _ _)).image_of_continuousOn hc,
    ((isConnected_Icc h.period.le).prod (isConnected_sphere hr _ (Real.sqrt_nonneg t))).image E hc⟩

end Tube
end QS.Inner
