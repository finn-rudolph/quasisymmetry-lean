module

public import QS.Proofs.RankOneDiskWitnessMeridian
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankProfile
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The two gauges and the distinguished quartic coefficients, before the
longitude shift. The logarithmic coefficients in the radial example are
divisible by the square of the displacement in squared radius. -/

@[expose] public section

namespace QS.RankOneDiskWitness

open RankDisk.Gauge CoreExample FillingExample RotationExample Set Filter Topology
open BoozerDisk (jet)
open scoped ContDiff

noncomputable section

private theorem factor {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hf0 : f 1 = 0)
    (hd : HasDerivAt f 0 1) :
    ∃ a : ℝ → ℝ, Smooth a ∧ ∀ᶠ r in 𝓝 0, f (1 + r) = r^2 * a r := by
  let V := Ioo (-(1:ℝ)) 1
  have hV : V ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds ⟨neg_one_lt_zero,one_pos⟩
  have hs : ContDiffOn ℝ ∞ (fun r : ℝ => f (1+r)) V :=
    hf.comp (contDiffOn_const.add contDiffOn_id) fun r hr => by
      change 0 < 1 + r
      linarith [hr.1]
  have hder : HasDerivAt (fun r : ℝ => f (1+r)) 0 0 := by
    have hd' : HasDerivAt f 0 (1 + (0:ℝ)) := by simpa
    exact (hd'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)).congr_deriv (zero_mul _)
  obtain ⟨g, hg, hg0, he⟩ := PrimitiveRank.hadamard hs (by simpa using hf0)
  obtain ⟨a, ha, _, ha'⟩ := PrimitiveRank.hadamard hg (hg0.trans hder.deriv)
  refine ⟨a, eventually_of_mem hV fun _ hr => ha.contDiffAt (isOpen_Ioo.mem_nhds hr), ?_⟩
  filter_upwards [hV] with r hr
  rw [he r hr, ha' r hr, pow_two, mul_assoc]

namespace Meridian

variable {S : Plane → E3}

/-- The vertical control has no pure x jets of the physical height at y = 0. -/
theorem vertical (h : Meridian vertAxi S) (hm : ∀ᶠ x : ℝ in 𝓝 0, S (x,0) 2 = 0) :
    let H := vertAxi.psi ∘ S
    Gauged H ∧ 2 * jet H 2 0 = 0 ∧ jet H 4 0 = 16 := by
  intro H
  let a := fun p => t S p / 2 - 24 * t S p * u S p ^ 2 +
    (48 * t S p ^ 2 - 32 * t S p) * z S p ^ 2 - 64 * t S p * z S p ^ 4 / 5
  have ha : Smooth a := by
    filter_upwards [h.st,h.su,h.sz] with p ht hu hz
    unfold a
    fun_prop
  have hz (i : ℕ) : jet (z S) i 0 = 0 := by
    have he : along X (z S) =ᶠ[𝓝 0] fun _ => 0 := by rw [along_X]; exact hm
    rw [jet_x, he.iteratedDeriv_eq i]
    simp
  refine vertical_jets h.su h.sz ha h.u0
    ((h.displacement 1 0 (by decide)).trans h.jets.1)
    ((h.displacement 0 1 (by decide)).trans h.jets.2.1) hz
    ((coeffY h.sz).trans h.height_Y) ?_ ?_
  · norm_num [a, h.t0, h.z0, h.u0]
  · apply Eventually.of_forall
    intro p
    simp only [H, Function.comp_apply, vertAxi_psi, verticalPrimitive, a, u, t, z]
    ring

private theorem radial_xx (h : Meridian radAxi S) : 2 * jet (radAxi.psi ∘ S) 2 0 = 1 := by
  have hq : 0 < q (S 0) := by rw [h.center.1]; exact one_pos
  have hs := Axi.contDiffOn_psi h.good
  have ho := Axi.isOpen_qpos
  have hd : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ radAxi.psi (S p) :=
    (h.smooth.zero.continuousAt.eventually (ho.eventually_mem hq)).mono fun _ hp =>
      hs.contDiffAt (ho.mem_nhds hp)
  have hH : Smooth (radAxi.psi ∘ S) := by
    filter_upwards [hd,h.smooth] with p h1 h2
    exact h1.comp p h2
  have hc := fderiv_eq_zero_of_gradient (Axi.gradient_psi_on_Γ h.good h.d0 h.center)
  have hg := ((contDiffOn_gradient hs ho).contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
  have hf := (hd.self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have he := second_comp hd h.smooth hc 1 X X
  rw [← PrimitiveRank.inner_hessian hg hf,radAxi_psi,(radial_hessian h.center).2,
    id_eq,real_inner_smul_right,h.radial_X] at he
  rw [(diag_jets hH).2.1]
  simpa [Function.comp_def, radAxi_psi] using he

theorem radial (h : Meridian radAxi S) :
    let H := radAxi.psi ∘ S
    Gauged H ∧ 2 * jet H 2 0 = 1 ∧ 2 * jet H 1 2 = 0 ∧ jet H 0 4 = 1 := by
  intro H
  obtain ⟨a,ha,he⟩ := factor h.good.c_smooth.1 (by norm_num [radAxi])
    (by simpa [h.d0] using (h.good.c_deriv 1 one_pos).1)
  obtain ⟨b,hb,hb'⟩ := factor h.good.c_smooth.2.1 (by norm_num [radAxi])
    (by simpa [show radAxi.d1 1 = 0 by simp [radAxi]] using (h.good.c_deriv 1 one_pos).2.1)
  let c := fun p => a (u S p) + b (u S p) * z S p ^ 2
  have hs : Smooth c := by
    filter_upwards [ha.comp h.su h.u0,hb.comp h.su h.u0,h.sz] with p h1 h2 h3
    exact h1.add (h2.mul (h3.pow 2))
  refine radial_jets h.su h.sz hs h.u0 ((h.displacement 0 1 (by decide)).trans h.jets.2.1)
    (h.radial_yy (by norm_num [radAxi])) h.z0 ((coeffY h.sz).trans h.height_Y)
    (radial_xx h) ?_
  have ht := h.su.tend h.u0
  filter_upwards [ht.eventually he,ht.eventually hb'] with p h1 h2
  have ht' : 1 + u S p = q (S p) := by simp [u,t]
  rw [ht'] at h1 h2
  simp only [H, Function.comp_apply,Axi.psi,h1,h2,c,z,show radAxi.c2 = fun _ => 1 from rfl,
    show radAxi.c3 = fun _ => 0 from rfl]
  ring

end Meridian

end
end QS.RankOneDiskWitness
