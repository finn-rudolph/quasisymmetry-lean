module

public import QS.Proofs.FlatFrontierTrack
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Change from P to the meridional clock used for the high modes. -/

public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FrontierSeq
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {R : Kernel} (h : Regular R d ε) (hc : Cancellation R ε)

include hv hG

theorem step_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] {f : Plane → F} (hf : SmoothPeriod ε d.L f) (n : ℤ)
    {y : Plane} (hy : y.1 ∈ Icc 0 ε) : ContDiffAt ℝ ∞ (stepP d n f) y := by
  have ht := (twist_period hv hG.width hG.le_width).smooth _ hy
  have hm : ContDiffAt ℝ ∞ (paramM d n) y := contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.mul ht))
  exact ((hf.lift.partialM hG.width).smooth _ hy).sub (hm.smul (hf.smooth _ hy))

omit hv hG in
theorem Kernel.row_bundle (R : Kernel) (d : FlatCollar) (G : E3 → E3)
    (n : ℤ) (y : Plane) (j : Fin 6) :
    (R.bundle d).row d G n y j = R.E d G j.val n y := by
  rw [Full.row,Pi.add_apply,Pi.smul_apply,R.bundle_h,smul_eq_mul,mul_comm (slow _ _ _ _)]
  rfl

omit hv in
theorem high_congr {f g : Modes} {N : ℕ} {a : ℝ}
    (hf : Err d (highZone N) a (fun _ => f))
    (he : ∀ n : ℤ, ∀ y : Plane, y.1 ∈ Icc 0 ε → g n y = f n y)
    (hs : ∀ n : ℤ, n ≠ 0 → ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ (g n) y) :
    Err d (tailZone N) a (fun _ => g) := by
  apply Err.close _ hG.width hs
  apply hf.congr
  filter_upwards [Ioo_mem_nhdsGT hG.width] with τ hτ r n hn y hy hx
  have hy' : y.1 ∈ Ioo 0 ε := ⟨hy.1,hx.2.trans_lt hτ.2⟩
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy')] with z hz
  exact he n z (Ioo_subset_Icc_self hz)

include h hc

theorem forcing {N : ℕ} {a : ℝ} (ha : 1 < a) (hs : FullBase R d G N a) :
    Forcing (R.bundle d) d G := by
  intro q _ m
  have hu := U_period hv hG
  have hw := W_period hv hG
  have hb := FlatFixed.reg_scale hv hG.width hG.le_width
  refine ⟨a,ha,fun j => ?_,?_,fun j => ?_⟩
  · refine Err.jet (N := N) (f := fun n y => (R.bundle d).fast d G n y j) ha ?_ q m
    apply high_congr hG ((hs.fast j).period hG.width hv.length hb)
    · intro n y hy
      rw [Full.fast,vector_step hv hG.le_width hy ((hu n).smooth _ hy)]
      simp only [Kernel.bundle,Kernel.EU,Pi.sub_apply,Pi.smul_apply,
        smul_apply,smul_eq_mul,FlatFixed.scale]
      ring
    · intro n hn y hy
      exact (contDiffAt_pi.mp (step_smooth hv hG (hu n) n hy) j).sub
        (contDiffAt_const.mul ((hb.smooth _ hy).mul
          (smooth_dot ((h.A.eval j).slice (freq_disk hn) hy) ((hu n).smooth _ hy))))
  · apply Err.jet (N := N) ha
    apply high_congr hG (hs.slow.period hG.width hv.length hb)
    · intro n y hy
      rw [Full.slowEq,step_eq hv hG.le_width hy]
      simp only [Kernel.bundle,Kernel.EW,smul_apply,
        smul_eq_mul,FlatFixed.scale]
      change _ - ((d.scaleT y : ℂ) * (R.b (freq n,y) ⬝ᵥ d.obsU G n y) + _) = _
      ring
    · intro n hn y hy
      exact (step_smooth hv hG (hw n hn) n hy).sub
        (((hb.smooth _ hy).mul (smooth_dot (h.b.slice (freq_disk hn) hy)
          ((hu n).smooth _ hy))).add (((hb.smooth _ hy).mul (h.p.smooth _ hy)).mul
            ((hw n hn).smooth _ hy)))
  · simp only [Kernel.row_bundle]
    apply Err.jet ha
    apply (track_full hv hG h hc hs j.val).close hG.width
    intro n hn y hy
    exact (smooth_dot ((h.row hv true j.val).slice (freq_disk hn) hy)
      ((hu n).smooth _ hy)).add (((h.weight hv j.val).slice (freq_disk hn) hy).mul
        ((hw n hn).smooth _ hy))

end QS.FrontierRows
