module

public import QS.Proofs.CoreBinormalEvaluate
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Continuity and limiting values of the two moving unit vectors. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}

structure Axes (L N : E3 → E3) (x n e : E3) : Prop where
  left : ContinuousAt L x
  right : ContinuousAt N x
  lx : L x = e
  nx : N x = n

theorem Regime.axes (H : Regime U Γ s I W B K p Ψ o e r c) (hx : x ∈ Γ) :
    Axes (binormalField B p) (normalField B p) x (inward o r x) e := by
  have hS := H.setting
  have hm := hS.isOpen.mem_nhds (H.incl hx)
  have hb := hS.field_smooth.continuousOn.continuousAt hm
  have hb0 : B x ≠ 0 := by
    intro h0
    exact hS.pairing_ne x (H.incl hx) (by rw [angularPairing, h0, inner_zero_left])
  have ht : ContinuousAt (fieldTangent B) x :=
    (hb.norm.inv₀ (norm_ne_zero_iff.mpr hb0)).smul hb
  let G := gradient (totalPressure B p)
  let Z := fun y => G y - inner ℝ (G y) (fieldTangent B y) • fieldTangent B y
  have hg : ContinuousAt G x := hS.c_smooth.continuousOn.continuousAt hm
  have hz : ContinuousAt Z x := hg.sub ((hg.inner (𝕜 := ℝ) ht).smul ht)
  have hp := H.plane hx
  have hr := H.circle.2.1
  have hc := H.pos
  have hpos : 0 < c^2 * r := by positivity
  have he : Z x = (c^2 * r) • inward o r x := by
    unfold Z G
    rw [((H.frame x hx).normal hr).2.2, fieldTangent, real_inner_smul_left,
      real_inner_smul_right, hp.nb, mul_zero, mul_zero, zero_smul, sub_zero]
  have hn : ‖inward o r x‖ = 1 := by
    have hh := hp.nn
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (inward o r x)]
  have hn' : ‖Z x‖ = c^2 * r := by
    rw [he, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hl := (rawL_smooth hS).continuousOn.continuousAt hm
  obtain ⟨hne, hle⟩ := binormal_core (H.frame x hx) H.circle hx hc
  refine ⟨(hl.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hl,
    (hz.norm.inv₀ (hn'.trans_ne hpos.ne')).smul hz, hle, ?_⟩
  change ‖Z x‖⁻¹ • Z x = _
  rw [hn', he, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

theorem Axes.discrepancy {L N : E3 → E3} (h : Axes L N x n e)
    (hp : Plane n e (B x)) (hF : Form P X n e) (hj : P.VJet W 5 X)
    (hX : ContDiffOn ℝ ∞ X W) (l : Fin 5 → Fin 3) (k : Fin 3) :
    P.Reads (fun y => pds (List.ofFn l) (comp X k) y -
      topCoeff X L N y * L y k * ∏ j, N y (l j)) 0 := by
  have ha := hF.top hj hX h.left h.right h.lx h.nx hp.ee hp.nn
  have hs : ContinuousAt (fun y => L y k * ∏ j, N y (l j)) x :=
    ((PiLp.continuous_apply 2 _ k).continuousAt.comp h.left).mul
      (tendsto_finsetProd _ fun j _ =>
        ((PiLp.continuous_apply 2 _ (l j)).continuousAt.comp h.right))
  have hb := ha.mul hs
  rw [h.lx, h.nx, mul_comm _ (amplitude _ _ _ _), ← mul_assoc] at hb
  have hh := (hF.read hj hX l k).sub hb
  rw [sub_self] at hh
  exact hh.congr (.of_forall fun _ => by ring)

end QS.CoreBinormal
