module

public import QS.Defs.QuasisymmetricFilling
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.JointBoozerCompose
import QS.Proofs.PropagateCore
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! Common step for the witnesses of `FillingBand`, `InnerFilling` and `QuasisymmetricMarking`.
The angular examples already have normalized intervals. Obtain smoothness of their periodic
profiles from the atlas of `JointBoozerAtlas`, using the pressure condition in those examples. -/

namespace QS

open scoped ContDiff

private theorem smoothExampleProfile {W C : Set E3} {B : E3 → E3} {p a : E3 → ℝ}
    {J : Set ℝ} (h : IsAngularFilling W C B p a J) {t : ℝ} (ht : t ∈ J)
    {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}
    (hr : IsPrimitiveRepresentation (leaf (W \ C) a t) B a X M N b) :
    ContDiff ℝ ∞ b := by
  have charts : HasJointCharts (W \ C) B a J := by
    intro u hu
    obtain ⟨Y, _, _, _, hY, _⟩ := h.angular u hu
    exact ⟨Y, hY⟩
  have atlas := (JointBoozerAtlas.proof _ _ _ _ _ h.isRegularBand charts).1
  obtain ⟨D, _, htD, Y, hY⟩ := atlas.local_family t ht
  obtain ⟨L, _, d, hd⟩ := atlas.leaf_change t ht _ _ (hY.chart t htD) hr.1
  have hs : ContDiff ℝ ∞ X := by
    rw [show X = Function.uncurry Y ∘ (fun u => (t, changeAngles L d u)) from funext hd]
    have hL : ContDiff ℝ ∞ (changeAngles L d) := by
      rw [JointBoozer.changeAngles_eq_aff]
      exact JointBoozer.contDiff_affAngles _ _ _ _ _
    exact hY.smooth.comp_contDiff (contDiff_const.prodMk hL) (fun _ => ⟨htD, trivial⟩)
  have mem : ∀ u, X u ∈ W := fun u => (JointBoozer.chart_mem hr.1 u).1.1
  have hnorm := (h.equilibrium.field_smooth.comp_contDiff hs mem).norm ℝ
    (fun u => h.equilibrium.nonzero _ (mem u))
  -- A right inverse for the primitive phase, as in RigidityScope.
  have hg : Int.gcd M N = 1 := hr.2.1
  have hab : (M : ℝ) * Int.gcdA M N + (N : ℝ) * Int.gcdB M N = 1 := by
    have he := Int.gcd_eq_gcd_ab M N
    rw [hg] at he
    exact_mod_cast he.symm
  let f := fun z : ℝ => (z * (Int.gcdA M N : ℝ), -(z * (Int.gcdB M N : ℝ)))
  have hb : b = (fun u => ‖(B ∘ X) u‖) ∘ f := by
    funext z
    change b z = ‖B (X (f z))‖
    rw [hr.2.2.2.2]
    congr 1
    simp only [f]
    linear_combination (-z) * hab
  rw [hb]
  exact hnorm.comp (by unfold f; fun_prop)

/-- An angular filling with label image (0,c) satisfies the hypotheses of `QS.Rigidity`. -/
public theorem IsAngularFilling.quasisymmetric_of_Ioo {W C : Set E3} {B : E3 → E3}
    {p a : E3 → ℝ} {c : ℝ} (h : IsAngularFilling W C B p a (Set.Ioo 0 c)) :
    IsQuasisymmetricFilling W C B p a := by
  have hI : ∀ x ∈ W \ C, a x ∈ Set.Ioo 0 c :=
    fun x hx => h.label.image_eq ▸ Set.mem_image_of_mem a hx
  have hc : 0 < c := Set.nonempty_Ioo.mp h.label.interval_nonempty
  have hlabel : IsFluxLabel W C B a := {
    smooth := h.label.smooth
    pos := fun x hx => (hI x hx).1
    bounded := ⟨c, fun x hx => (hI x hx).2.le⟩
    regular := h.label.regular
    tangent := h.label.tangent
    compact := h.label.image_eq.symm ▸ h.label.compact
    connected := h.label.image_eq.symm ▸ h.label.connected
    enclosed := h.label.image_eq.symm ▸ h.enclosed
    small := fun ε hε => by
      obtain ⟨t, h0, hlt⟩ := exists_between (lt_min hc hε)
      have ht : t ∈ a '' (W \ C) := by
        rw [h.label.image_eq]
        exact ⟨h0, (lt_min_iff.mp hlt).1⟩
      obtain ⟨x, hx, rfl⟩ := ht
      exact ⟨x, hx, (lt_min_iff.mp hlt).2⟩
    shrinking := fun N hN hC => by
      obtain ⟨t, ht, hsub⟩ := h.shrinking N hN hC
      exact ⟨t, ht.1, fun x hx hlt => hsub (Or.inr ⟨hx, hlt.le⟩)⟩ }
  have e := h.equilibrium
  refine ⟨h.solid, ⟨e.isOpen, e.field_smooth, e.pressure_smooth, e.solenoidal, e.balance⟩,
    e.nonzero, h.axis, hlabel, fun t ht => ?_⟩
  rw [h.label.image_eq] at ht
  obtain ⟨X, M, N, b, hr⟩ := h.angular t ht
  exact ⟨X, M, N, b, hr.1, hr.2.1, smoothExampleProfile h ht hr, hr.2.2.1, hr.2.2.2.2⟩

end QS
