module

public import QS.Proofs.RankOneDiskWitnessJets
public import QS.Proofs.CoreExampleControls
import QS.Lib.RankDiskReconstructForce
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

/-! The strength equation and the signed area give the linear part of the meridian.
In the radial example the two components of the primitive derivative vanish to
first order in the y direction, so the pure y² term of squared radius also vanishes. -/

@[expose] public section

namespace QS.RankOneDiskWitness

open RankDisk RankDisk.Gauge CoreExample FillingExample RotationExample Filter Topology
open BoozerDisk (jet)
open scoped ContDiff

noncomputable section

structure Meridian (A : Axi) (S : Plane → E3) : Prop where
  good : A.Good
  d0 : A.d0 1 = 0
  smooth : Smooth S
  center : S 0 ∈ Γ
  strength : ∀ᶠ p in 𝓝 0, ‖rankOneField A.psi (S p)‖ = 1 + p.1
  area : inner ℝ (cross north (S 0)) (cross (fderiv ℝ S 0 X) (fderiv ℝ S 0 Y)) = 1

def t (S : Plane → E3) (p : Plane) := q (S p)
def z (S : Plane → E3) (p : Plane) := S p 2
def u (S : Plane → E3) (p : Plane) := t S p - 1

theorem field_strength {A : Axi} (hA : A.Good) {x : E3} (hx : 0 < q x) :
    ‖rankOneField A.psi x‖ ^ 2 * q x =
      1 + 4 * (q x * (A.P x * A.P x)) + A.Z x * A.Z x := by
  rw [Axi.rankOneField_eq hA hx, norm_sq_eq3]
  simp only [Axi.field, vec3_apply0, vec3_apply1, vec3_apply2]
  field_simp
  unfold q
  ring

private theorem strength_coeff {t P Z : Plane → ℝ} (ht : Smooth t) (hP : Smooth P)
    (hZ : Smooth Z) (ht0 : t 0 = 1) (hP0 : P 0 = 0) (hZ0 : Z 0 = 0)
    (he : ∀ᶠ p in 𝓝 0, (1 + p.1)^2 * t p =
      1 + 4 * (t p * (P p * P p)) + Z p * Z p) :
    jet t 1 0 = -2 ∧ jet t 0 1 = 0 ∧ jet t 0 2 = 4 * jet P 0 1 ^ 2 + jet Z 0 1 ^ 2 := by
  have hF : Smooth (fun p : Plane => (1 + p.1)^2) :=
    Eventually.of_forall fun _ => by fun_prop
  have hC (r : ℝ) : Smooth (fun _ : Plane => r) := Eventually.of_forall fun _ => contDiffAt_const
  have hA := smul (hC 4) (smul ht (smul hP hP))
  have hB : Smooth (fun p => 1 + 4 * (t p * (P p * P p))) := by
    filter_upwards [hA] with p hp
    exact contDiffAt_const.add hp
  have eq (i j : ℕ) := coeff_eq (f := fun p => (1 + p.1)^2 * t p)
    (g := fun p => 1 + 4 * (t p * (P p * P p)) + Z p * Z p) he i j
  have h1 := eq 1 0
  have h2 := eq 0 1
  have h3 := eq 0 2
  norm_num [coeff_mul hF ht, coeff_add hB (smul hZ hZ), coeff_add (hC 1) hA,
    jet_const_mul, coeff_mul ht (smul hP hP), coeff_mul hP hP, coeff_mul hZ hZ,
    jet_sq_strength, jet_const, Finset.sum_range_succ, coeff₀, ht0, hP0, hZ0] at h1 h2 h3
  exact ⟨by linarith, h2, by rw [h3]; ring⟩

namespace Meridian

variable {A : Axi} {S : Plane → E3} (h : Meridian A S)

include h

theorem st : Smooth (t S) := Filter.Eventually.mono h.smooth fun p hp =>
  (contDiff_q ∞).contDiffAt.comp p hp

theorem su : Smooth (u S) := Filter.Eventually.mono h.st fun _ hp => hp.sub contDiffAt_const

theorem sz : Smooth (z S) := Filter.Eventually.mono h.smooth fun p hp =>
  (contDiff_coord ∞ 2).contDiffAt.comp p hp

theorem t0 : t S 0 = 1 := h.center.1
theorem u0 : u S 0 = 0 := sub_eq_zero.mpr h.t0
theorem z0 : z S 0 = 0 := h.center.2

theorem jets : jet (t S) 1 0 = -2 ∧ jet (t S) 0 1 = 0 ∧
    jet (t S) 0 2 = 4 * jet (A.P ∘ S) 0 1 ^ 2 + jet (A.Z ∘ S) 0 1 ^ 2 := by
  have hp : ∀ᶠ p in 𝓝 0, 0 < q (S p) :=
    h.st.zero.continuousAt.eventually (lt_mem_nhds (show 0 < t S 0 by rw [h.t0]; norm_num))
  refine strength_coeff h.st ?_ ?_ h.t0 (Axi.P_on_Γ h.d0 h.center) (Axi.Z_on_Γ h.center) ?_
  · filter_upwards [hp,h.smooth] with p hn hs
    exact ((Axi.contDiffOn_P h.good).contDiffAt (Axi.isOpen_qpos.mem_nhds hn)).comp p hs
  · filter_upwards [hp,h.smooth] with p hn hs
    exact ((Axi.contDiffOn_Z h.good).contDiffAt (Axi.isOpen_qpos.mem_nhds hn)).comp p hs
  · filter_upwards [hp,h.strength] with p hn he
    rw [← he]
    exact field_strength h.good hn

theorem dt (v : Plane) : part v (t S) 0 =
    2 * (S 0 0 * fderiv ℝ S 0 v 0 + S 0 1 * fderiv ℝ S 0 v 1) := by
  change fderiv ℝ (q ∘ S) 0 v = _
  rw [((hasFDerivAt_q _).comp 0 h.smooth.diff.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, lin3_apply]
  ring

theorem radial_X : inner ℝ (fderiv ℝ S 0 X) (S 0) = -1 := by
  have he := h.jets.1
  rw [coeffX h.st, h.dt] at he
  rw [inner_eq3, show S 0 2 = 0 from h.z0]
  linarith

theorem height_Y : part Y (z S) 0 = 1 := by
  have hx := h.jets.1
  have hy := h.jets.2.1
  rw [coeffX h.st, h.dt] at hx
  rw [coeffY h.st, h.dt] at hy
  have ha := h.area
  rw [inner_eq3,cross_north_apply,vec3_apply0,vec3_apply1,vec3_apply2,
    cross_apply0,cross_apply1] at ha
  change fderiv ℝ (fun p => S p 2) 0 Y = _
  rw [← fderiv_apply_coord h.smooth.diff]
  linear_combination ha + (fderiv ℝ S 0 Y 2 / 2) * hx - (fderiv ℝ S 0 X 2 / 2) * hy

theorem displacement (i j : ℕ) (hij : i ≠ 0 ∨ j ≠ 0) :
    jet (u S) i j = jet (t S) i j := by
  have he : t S =ᶠ[𝓝 0] fun p => u S p + 1 := Eventually.of_forall fun _ => (sub_add_cancel _ _).symm
  have hc : Smooth (fun _ : Plane => (1:ℝ)) := Eventually.of_forall fun _ => contDiffAt_const
  conv_rhs => rw [coeff_eq he, coeff_add h.su hc, jet_const, ite_eq_right (not_and_or.mpr hij), add_zero]

/-- At a point with vanishing `Ψ_zz`, the y derivative of both `Ψ_t` and
`Ψ_z` vanishes. Hence `t(0,y)-1` has no quadratic term either. -/
theorem radial_yy (hc : A.c1 1 = 0) : jet (u S) 0 2 = 0 := by
  have hp : 0 < q (S 0) := by rw [show q (S 0) = 1 from h.t0]; norm_num
  have hpos := h.smooth.zero.continuousAt.eventually (Axi.isOpen_qpos.eventually_mem hp)
  have hsP : Smooth (A.P ∘ S) := by
    filter_upwards [hpos,h.smooth] with p hn hs
    exact ((Axi.contDiffOn_P h.good).contDiffAt (Axi.isOpen_qpos.mem_nhds hn)).comp p hs
  have hsZ : Smooth (A.Z ∘ S) := by
    filter_upwards [hpos,h.smooth] with p hn hs
    exact ((Axi.contDiffOn_Z h.good).contDiffAt (Axi.isOpen_qpos.mem_nhds hn)).comp p hs
  have hy := h.jets.2.1
  rw [coeffY h.st, h.dt] at hy
  have hpz : A.Pz (S 0) = 0 := by simp [Axi.Pz, show S 0 2 = 0 from h.z0]
  have hzz : A.Zz (S 0) = 0 := by
    simp [Axi.Zz, show S 0 2 = 0 from h.z0, show q (S 0) = 1 from h.t0,hc]
  have hP : jet (A.P ∘ S) 0 1 = 0 := by
    rw [coeffY hsP,part,((Axi.hasFDerivAt_P h.good hp).comp 0 h.smooth.diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,lin3_apply,hpz]
    linear_combination A.Pt (S 0) * hy
  have hZ : jet (A.Z ∘ S) 0 1 = 0 := by
    rw [coeffY hsZ,part,((Axi.hasFDerivAt_Z h.good hp).comp 0 h.smooth.diff.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply,lin3_apply,hpz,hzz]
    simp
  rw [h.displacement 0 2 (by decide), h.jets.2.2, hP, hZ]
  norm_num

end Meridian

end
end QS.RankOneDiskWitness
