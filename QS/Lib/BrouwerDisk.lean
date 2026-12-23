module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Brouwer's fixed point theorem for the disk (step C6.4)

A continuous map of the closed unit disk of the plane to itself has a
fixed point. Otherwise the displacement `f(z) - z` has no zero and so has a
continuous argument on the disk. On the unit circle this argument would
agree somewhere with the polar angle, and there the image would lie
outside the disk.
-/

open Set Filter Topology Metric Complex

namespace QS.BrouwerDisk

private theorem match_angle {a : ℂ → ℝ} (ha : Continuous a) :
    ∃ t : ℝ, a (exp (t * I)) = t := by
  let z (t : ℝ) := exp (t * I)
  have hc : Continuous z := by unfold z; fun_prop
  have hz (t : ℝ) : z t ∈ closedBall (0 : ℂ) 1 := by
    simp [z, mem_closedBall]
  have hk := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨x, _, hx⟩ := hk.exists_isMinOn ⟨_, hz 0⟩ ha.continuousOn
  obtain ⟨y, hy', hy⟩ := hk.exists_isMaxOn ⟨_, hz 0⟩ ha.continuousOn
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (hx hy')
    ((ha.comp hc).sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ Icc (a (z (a y)) - a y) (a (z (a x)) - a x) from
      ⟨sub_nonpos.mpr (hy (hz _)), sub_nonneg.mpr (hx (hz _))⟩)
  exact ⟨t, sub_eq_zero.mp ht⟩

/-- A continuous map from the plane into the closed unit disk fixes a point. -/
public theorem bounded_fixed_point {f : ℂ → ℂ} (hf : Continuous f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    ∃ z, f z = z := by
  by_contra! h
  have hs : IsSimplyConnected (univ : Set ℂ) :=
    @SimplyConnectedSpace.ofContractible _ _ ((convex_univ (𝕜 := ℝ)).contractibleSpace univ_nonempty)
  have h0 : (0 : ℂ) ∉ (fun z => f z - z) '' univ := by
    rintro ⟨z, -, he⟩
    exact h z (sub_eq_zero.mp he)
  obtain ⟨g, hg, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_univ
    (hf.sub continuous_id).continuousOn h0
  obtain ⟨t, ht⟩ := match_angle (continuous_im.comp (continuousOn_univ.mp hg))
  let z := exp (t * I)
  let r := Real.exp (g z).re
  have hr : 0 < r := Real.exp_pos _
  have eq : f z = (r + 1 : ℝ) * z := by
    have e : exp (g z) = f z - z := he (mem_univ z)
    have he' : (r : ℂ) * z = exp (g z) := by
      change (Real.exp (g z).re : ℂ) * exp (t * I) = _
      rw [ofReal_exp, ← exp_add, ← (show (g z).im = t from ht), re_add_im]
    rw [ofReal_add, ofReal_one, add_mul, one_mul, he', e, sub_add_cancel]
  have hle := hb z
  rw [eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    show ‖z‖ = 1 from norm_exp_ofReal_mul_I _, mul_one] at hle
  exact (lt_add_of_pos_left 1 hr).not_ge hle

/-- Brouwer's fixed point theorem for the closed complex unit disk. -/
public theorem fixed_point {f : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}
    (hf : Continuous f) : ∃ z, f z = z := by
  let p (z : ℂ) := (max 1 ‖z‖)⁻¹ • z
  have hpos (z : ℂ) : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  have hc : Continuous p :=
    ((continuous_const.max continuous_norm).inv₀ (fun z => (hpos z).ne')).smul continuous_id
  have hp (z) : p z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, show p z = (max 1 ‖z‖)⁻¹ • z from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos z)), inv_mul_le_iff₀ (hpos z), mul_one]
    exact le_max_right _ _
  let P (z) : closedBall (0 : ℂ) 1 := ⟨p z, hp z⟩
  have hd : Continuous P := hc.subtype_mk _
  obtain ⟨z, hz⟩ := bounded_fixed_point (continuous_subtype_val.comp (hf.comp hd))
    (fun z => by simpa only [mem_closedBall, dist_zero_right, Function.comp_apply] using (f (P z)).2)
  change (f (P z) : ℂ) = z at hz
  have hle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, hz] using (f (P z)).2
  exact ⟨P z, Subtype.ext (by change (f (P z) : ℂ) = p z; simp [hz, p, max_eq_left hle])⟩

/-- The version transported along a disk parametrization. -/
public theorem fixed_point_on {X : Type*} [TopologicalSpace X] {D : Set X}
    (e : closedBall (0 : ℂ) 1 ≃ₜ D) {f : X → X} (hf : ContinuousOn f D)
    (hm : MapsTo f D D) : ∃ x ∈ D, f x = x := by
  let F : D → D := fun x => ⟨f x, hm x.2⟩
  have hc : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  obtain ⟨z, hz⟩ := fixed_point (e.symm.continuous.comp (hc.comp e.continuous))
  exact ⟨e z, (e z).2, congrArg Subtype.val (e.symm_apply_eq.mp hz)⟩

end QS.BrouwerDisk
