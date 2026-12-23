module

public import QS.Proofs.BinormalMixedRigidityWitnessExpansion
public import QS.Proofs.RankOneDiskWitnessMeridian
import QS.Lib.RankDiskReconstructForce
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Mixed cubic jets in the strength and area chart. In addition to the vanishing pure y and y²
terms of u, we need the xy term to vanish. This follows from the same strength equation, since
both components of the primitive derivative have zero y derivative. -/

public section

namespace QS.BinormalMixedRigidityWitness

open RankDisk RankDisk.Gauge CoreExample FillingExample RankOneDiskWitness Filter Topology
open BoozerDisk (jet)
open scoped ContDiff

private theorem cross_strength {t P Z : Plane → ℝ} (ht : Smooth t) (hP : Smooth P)
    (hZ : Smooth Z) (hP0 : P 0 = 0) (hZ0 : Z 0 = 0)
    (hy : jet t 0 1 = 0) (hPy : jet P 0 1 = 0) (hZy : jet Z 0 1 = 0)
    (he : ∀ᶠ p in 𝓝 0, (1 + p.1)^2 * t p =
      1 + 4 * (t p * (P p * P p)) + Z p * Z p) : jet t 1 1 = 0 := by
  have hF : Smooth (fun p : Plane => (1 + p.1)^2) :=
    Eventually.of_forall fun _ => by fun_prop
  have hC (r : ℝ) : Smooth (fun _ : Plane => r) := Eventually.of_forall fun _ => contDiffAt_const
  have hA := smul (hC 4) (smul ht (smul hP hP))
  have hB : Smooth (fun p => 1 + 4 * (t p * (P p * P p))) := by
    filter_upwards [hA] with p hp
    exact contDiffAt_const.add hp
  have eq := coeff_eq (f := fun p => (1 + p.1)^2 * t p)
    (g := fun p => 1 + 4 * (t p * (P p * P p)) + Z p * Z p) he 1 1
  norm_num [coeff_mul hF ht, coeff_add hB (smul hZ hZ), coeff_add (hC 1) hA,
    jet_const_mul, coeff_mul ht (smul hP hP), coeff_mul hP hP, coeff_mul hZ hZ,
    jet_sq_strength, jet_const, Finset.sum_range_succ, coeff₀, hP0, hZ0, hy,hPy,hZy] at eq
  exact eq

private theorem radial_xy {A : Axi} {S : Plane → E3} (h : Meridian A S) (hc : A.c1 1 = 0) :
    jet (u S) 1 1 = 0 := by
  have hp : 0 < q (S 0) := by rw [show q (S 0) = 1 from h.t0]; norm_num
  have hpos := h.smooth.zero.continuousAt.eventually (Axi.isOpen_qpos.eventually_mem hp)
  have hsP : Smooth (A.P ∘ S) := by
    filter_upwards [hpos,h.smooth] with p hn hs
    exact ((Axi.contDiffOn_P h.good).contDiffAt (Axi.isOpen_qpos.mem_nhds hn)).comp p hs
  have hsZ : Smooth (A.Z ∘ S) := by
    filter_upwards [hpos,h.smooth] with p hn hs
    exact ((Axi.contDiffOn_Z h.good).contDiffAt (Axi.isOpen_qpos.mem_nhds hn)).comp p hs
  have hyy := h.radial_yy hc
  rw [h.displacement 0 2 (by decide),h.jets.2.2] at hyy
  have hPy : jet (A.P ∘ S) 0 1 = 0 := by nlinarith [sq_nonneg (jet (A.Z ∘ S) 0 1)]
  have hZy : jet (A.Z ∘ S) 0 1 = 0 := by nlinarith [sq_nonneg (jet (A.P ∘ S) 0 1)]
  rw [h.displacement 1 1 (by decide)]
  refine cross_strength h.st hsP hsZ (Axi.P_on_Γ h.d0 h.center) (Axi.Z_on_Γ h.center)
    h.jets.2.1 hPy hZy ?_
  filter_upwards [hpos,h.strength] with p hn he
  rw [← he]
  exact field_strength h.good hn

-- The seven bivariate coefficients require nested product rule sums through degree four.
set_option maxHeartbeats 650000 in
private theorem mixed_jets {u z a b c H : Plane → ℝ}
    (hu : Smooth u) (hz : Smooth z) (ha : Smooth a) (hb : Smooth b) (hc : Smooth c)
    (hu0 : u 0 = 0) (hux : jet u 1 0 = -2) (huy : jet u 0 1 = 0)
    (huyy : jet u 0 2 = 0) (huxy : jet u 1 1 = 0)
    (hz0 : z 0 = 0) (hzx : jet z 1 0 = 0) (hzy : jet z 0 1 = 1)
    (ha0 : a 0 = 1/8) (hay : jet a 0 1 = 0) (hb0 : b 0 = 1/2) (hc0 : c 0 = 1/2)
    (he : H =ᶠ[𝓝 0] fun p => square u p * a p + u p * (square z p * b p)
      + square (square z) p * c p) :
    Gauged H ∧ 2 * jet H 2 0 = 1 ∧ 2 * jet H 1 2 = -2 ∧ jet H 0 4 = 1/2 := by
  have h0 := smul (ssq hu) ha
  have h1 := smul hu (smul (ssq hz) hb)
  have h2 := smul (ssq (ssq hz)) hc
  have h01 : Smooth (fun p => square u p * a p + u p * (square z p * b p)) := by
    filter_upwards [h0,h1] with p hp hq
    exact hp.add hq
  have hj : jet H 1 1 = 0 ∧ jet H 2 0 = 1/2 ∧ jet H 0 2 = 0 ∧ jet H 0 3 = 0 ∧
      jet H 2 1 = 0 ∧ jet H 1 2 = -1 ∧ jet H 0 4 = 1/2 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [coeff_eq he,coeff_add h01 h2,coeff_add h0 h1,
        coeff_mul (ssq hu) ha,coeff_mul hu (smul (ssq hz) hb),coeff_mul (ssq hz) hb,
        coeff_mul (ssq (ssq hz)) hc,sq_coeff (ssq hz),sq_coeff hu,sq_coeff hz,
        Finset.sum_range_succ,coeff₀,hu0,hux,huy,huyy,huxy,hz0,hzx,hzy,ha0,hay,hb0,hc0]
  obtain ⟨h11,h20,h02,h03,h21,h12,h04⟩ := hj
  refine ⟨⟨h11,Or.inr ?_⟩,?_,?_,h04⟩ <;> norm_num [h20,h02,h03,h21,h12,h04]

theorem gauge {S : Plane → E3} (h : Meridian mix S)
    (hm : ∀ᶠ x : ℝ in 𝓝 0, S (x,0) 2 = 0) :
    let H := mix.psi ∘ S
    Gauged H ∧ 2 * jet H 2 0 = 1 ∧ 2 * jet H 1 2 = -2 ∧ jet H 0 4 = 1/2 := by
  intro H
  obtain ⟨a,ha,ha0,ea⟩ := c0_expansion
  obtain ⟨b,hb,_,eb⟩ := c1_expansion
  let B := fun p => 1/2 + u S p * b (u S p)
  let C := fun p => 1/2 - 15 * u S p ^ 2 + 4 * t S p * z S p ^ 2
  have sA := ha.comp h.su h.u0
  have sB : Smooth B := by
    filter_upwards [h.su,hb.comp h.su h.u0] with p hu hb'
    exact contDiffAt_const.add (hu.mul hb')
  have sC : Smooth C := by
    filter_upwards [h.su,h.st,h.sz] with p hu ht hz
    unfold C
    fun_prop
  have hzx : jet (z S) 1 0 = 0 := by
    have he : along X (z S) =ᶠ[𝓝 0] fun _ => 0 := by rw [along_X]; exact hm
    rw [jet_x,he.iteratedDeriv_eq]
    simp
  have huy := (h.displacement 0 1 (by decide)).trans h.jets.2.1
  have hay : jet (a ∘ u S) 0 1 = 0 := by
    rw [coeffY h.su,part] at huy
    have had : DifferentiableAt ℝ a (u S 0) := by rw [h.u0]; exact ha.diff
    rw [coeffY sA,part,fderiv_comp _ had h.su.diff,ContinuousLinearMap.comp_apply,huy,map_zero]
  refine mixed_jets h.su h.sz sA sB sC h.u0 ((h.displacement 1 0 (by decide)).trans h.jets.1)
    huy (h.radial_yy c1) (radial_xy h c1) h.z0 hzx ((coeffY h.sz).trans h.height_Y)
    (by simp [h.u0,ha0]) hay (by simp [B,h.u0]) (by simp [C,h.u0,h.z0]) ?_
  have ht := h.su.tend h.u0
  filter_upwards [ht.eventually ea,ht.eventually eb] with p h1 h2
  have ht' : 1 + u S p = q (S p) := by simp [u,t]
  rw [ht'] at h1 h2
  simp only [H,Function.comp_apply,Axi.psi,h1,h2,B,C,square,
    show mix.c2 = fun t => 1/2 - 15 * (t-1)^2 from rfl,
    show mix.c3 = fun t => 4*t from rfl,u,t,z]
  ring

end QS.BinormalMixedRigidityWitness
