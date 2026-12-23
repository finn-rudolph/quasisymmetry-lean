module

public import QS.Statements.RankOneDisk_witness
import QS.Lib.RankDiskFrameAxis
import QS.Proofs.RotationExampleAction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Frenet data and slopes for a unit disk around the equatorial circle. -/

namespace QS.RankOneDiskWitness

open RankDisk RankOne FillingExample RotationExample Filter Topology
open scoped ContDiff

private theorem circle {γ : ℝ → E3} (hm : ∀ l, γ l ∈ Γ)
    (hd : ∀ l, HasDerivAt γ (cross north (γ l)) l) (l : ℝ) :
    Frenet.curvature γ l = 1 ∧ Frenet.torsion γ l = 0 ∧ Frenet.binormal γ l = north := by
  have h₁ : deriv γ = (cross north) ∘ γ := funext fun a => (hd a).deriv
  have h₂ (a : ℝ) : deriv (deriv γ) a = -γ a := by
    rw [h₁, (((contDiff_cross_north.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt a
      (hd a)).deriv, fderiv_cross_north]
    apply ext3 <;> simp [cross_north_apply, (hm a).2]
  have hk (a : ℝ) : Frenet.curvature γ a = 1 := by
    have hq : γ a 0 ^ 2 + γ a 1 ^ 2 = 1 := (hm a).1
    rw [Frenet.curvature,h₂,norm_neg,norm_eq3,hq,(hm a).2]
    norm_num
  have hn : Frenet.normal γ = -γ := by
    funext a
    rw [Frenet.normal,hk,h₂,inv_one,one_smul,Pi.neg_apply]
  have hb : Frenet.binormal γ l = north := by
    have hq : γ l 0 ^ 2 + γ l 1 ^ 2 = 1 := (hm l).1
    rw [Frenet.binormal,(hd l).deriv,hn,cross_north_apply]
    apply ext3 <;> simp [north, cross_apply0,cross_apply1,cross_apply2,(hm l).2]
    nlinarith
  refine ⟨hk l,?_,hb⟩
  rw [Frenet.torsion,hn,((hd l).neg).deriv,hb,inner_eq3,cross_north_apply]
  simp [north]

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : Disk}

private theorem x_height (hd : IsStrengthDisk V B p d) (l : ℝ)
    (hx : ∀ᶠ x : ℝ in 𝓝 0, d.X (l,x,0) 2 = 0) : d.Xx (l,0) 2 = 0 := by
  have hl : HasDerivAt (fun x : ℝ => (l,x,(0:ℝ))) (0,1,0) 0 :=
    (hasDerivAt_const _ l).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have he : HasDerivAt (fun x : ℝ => d.X (l,x,0)) (d.Xx (l,0)) 0 :=
    (hasFDerivAt_X hd (center_mem hd l)).comp_hasDerivAt 0 hl
  have hf := (hasFDerivAt_coord2 _).comp_hasDerivAt 0 he
  have h0 : HasDerivAt (fun x : ℝ => d.X (l,x,0) 2) 0 0 :=
    (hasDerivAt_const _ _).congr_of_eventuallyEq hx
  simpa [lin3_apply] using hf.unique h0

public theorem frame_data {Φ : ℝ → E3 → E3} {Ψ : E3 → ℝ}
    (hc : Covers V Γ B p Φ (cross north) Ψ 1 1 0 1 ⟨1,1⟩ d)
    (hx : ∀ l, ∀ᶠ x : ℝ in 𝓝 0, d.X (l,x,0) 2 = 0) (l : ℝ) :
    d.data.k l = 1 ∧ d.data.τ l = 0 ∧ d.data.s l = 0 := by
  have hg : d.g = 1 := by simpa using hc.speed
  have hm (a : ℝ) : d.axis a ∈ Γ := by
    have h := hc.core
    have hu : spatial ⟨1,1⟩ 1 = id := by
      funext x
      simp [spatial,DiskScale.dilate]
    rw [hu,Set.image_id] at h
    rw [← h]
    exact Set.mem_range_self _
  have ha (a : ℝ) : HasDerivAt d.axis (cross north (d.axis a)) a := by
    have h := hc.generator _ (center_mem hc.disk a)
    simp only [hg,one_smul,spatial,original,DiskScale.dilate,DiskScale.original,inv_one] at h
    exact (hasDerivAt_axis hc.disk a).congr_deriv h
  obtain ⟨hk,ht,hb⟩ := circle hm ha l
  refine ⟨hk,ht,?_⟩
  change d.tilt l = 0
  rw [Disk.tilt,hk,hb,inner_eq3,x_height hc.disk l (hx l)]
  simp [north]

public theorem profiles {p₀ : ℝ} (hr : d.HasRows)
    (ha : d.a = fun _ => 1) (hp : d.p = fun t => p₀ - t) :
    d.data.c.I = 1 / 2 ∧ d.data.c.P = -1 := by
  have hP : d.data.c.P = -1 := by
    change BoozerDisk.slope d.p 0 = -1
    rw [hp]
    exact ((hasDerivAt_id' (0:ℝ)).const_sub p₀).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici _)
  have hA : BoozerDisk.slope d.a 0 = 0 := by
    rw [ha]
    exact (hasDerivAt_const _ _).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
  refine ⟨?_, hP⟩
  linarith [hr.central]

end QS.RankOneDiskWitness
