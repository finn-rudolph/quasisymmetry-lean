module

public import QS.Lib.RankGaugePair
import QS.Lib.Vector3
import QS.Lib.RankDiskReconstructComp
import QS.Proofs.DiskRadialPhysics
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

/-! Contract the actual pullback curl with the magnetic velocity. The transported
term cancels before division by dH. At the core take the continuous extension. -/

@[expose] public section

namespace QS.RankDisk.Gauge.Shift

open Filter Topology Set RankOne
open scoped ContDiff

noncomputable section

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ} {u : Cover}

theorem open_base (d : Disk) : IsOpen d.base := isOpen_lt (by fun_prop) continuous_const

theorem open_domain (d : Disk) : IsOpen d.domain := isOpen_univ.prod (open_base d)

def form (C : Shift D) (r : ℝ) (v u : Cover) : ℝ :=
  (C.disk r).a (D.H u.2)*v.1 + C.lambda u.2*det u.2 v.2 +
    C.rho u * fderiv ℝ D.H u.2 v.2

theorem Valid.sLambda (h : C.Valid u.2) : ContDiffAt ℝ ∞ C.lambda u.2 :=
  contDiffAt_const.mul h.hb

theorem Local.profile_deriv (h : C.Local r) (hu : u ∈ (C.disk r).domain)
    (hn : u.2 ≠ 0) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 (C.disk r).δ)) :
    HasFDerivAt (fun y : Cover => f (D.H y.2))
      (BoozerDisk.slope f (D.H u.2) • ((fderiv ℝ D.H u.2).comp
        (ContinuousLinearMap.snd ℝ ℝ Plane))) u := by
  have hv := h.valid _ hu.2
  have hp := (h.strict hu.2 hn).1
  have hd := DiskRadial.profile_differentiableAt hf hp (hv.range r).2
  rw [DiskRadial.slope_eq_deriv hp]
  have hDH := (hv.hH.differentiableAt (by simp)).hasFDerivAt.comp u
    (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have hc := hd.hasFDerivAt.comp u hDH
  convert hc using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp [fderiv_eq_smul_deriv, mul_comm]

theorem Local.dform (h : C.Local r) (hu : u ∈ (C.disk r).domain) (hn : u.2 ≠ 0)
    (v w : Cover) :
    fderiv ℝ (C.form r w) u v =
      (BoozerDisk.slope (C.disk r).a (D.H u.2) * fderiv ℝ D.H u.2 v.2)*w.1 +
      (fderiv ℝ C.lambda u.2 v.2 * det u.2 w.2 + C.lambda u.2 * det v.2 w.2) +
      (fderiv ℝ C.rho u v * fderiv ℝ D.H u.2 w.2 +
        C.rho u * fderiv ℝ (fderiv ℝ D.H) u.2 v.2 w.2) := by
  have hv := h.valid _ hu.2
  have hd := hasFDerivAt_snd (𝕜 := ℝ) (p := u)
  have ha := (h.profile_deriv hu hn (C.a_smooth r)).mul_const w.1
  have hl := ((Valid.sLambda (u := u) hv).differentiableAt (by simp)).hasFDerivAt.comp u hd
  have hdet := ((hasFDerivAt_fst (𝕜 := ℝ) (p := u.2)).mul_const w.2.2).sub
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := u.2)).mul_const w.2.1)
  have hr := ((Valid.rho_smooth (u := u) hv).differentiableAt (by simp)).hasFDerivAt
  have hDH := (((hv.hH.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp u hd).clm_apply (hasFDerivAt_const w.2 u)
  have he : HasFDerivAt (C.form r w) _ u :=
    (ha.add (hl.mul (hdet.comp u hd))).add (hr.mul hDH)
  rw [he.fderiv]
  simp [det]
  ring

/-- The two terms involving dρ and the second differential of H vanish for
different reasons. The first uses transport, the second symmetry. -/
theorem Local.contract (h : C.Local r) (hu : u ∈ (C.disk r).domain) (hn : u.2 ≠ 0)
    (w : Cover) :
    let v : Cover := (C.speed u.2,D.transverse u.2)
    fderiv ℝ (C.form r w) u v - fderiv ℝ (C.form r v) u w =
      -(C.speed u.2 * BoozerDisk.slope (C.disk r).a (D.H u.2) +
        (2*C.lambda u.2 + fderiv ℝ C.lambda u.2 u.2)) * fderiv ℝ D.H u.2 w.2 := by
  intro v
  have hv := h.valid _ hu.2
  have ht : fderiv ℝ C.rho u v = 0 := Valid.transport (u := u) hv
  have hz : fderiv ℝ D.H u.2 v.2 = 0 := by
    rw [dir D.H]
    simp [v,Plan.transverse,mul_comm]
  have hs := hv.hH.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) v.2 w.2
  rw [h.dform hu hn,h.dform hu hn,hs,ht,hz]
  simp only [dir C.lambda,dir D.H,v,det,Plan.transverse]
  ring

theorem Local.curl (h : C.Local r) (hu : u ∈ (C.disk r).domain) (hn : u.2 ≠ 0)
    (w : Cover) :
    let v : Cover := (C.speed u.2,D.transverse u.2)
    (1+u.2.1)^2 * (fderiv ℝ (C.form r w) u v - fderiv ℝ (C.form r v) u w) =
      BoozerDisk.slope (C.disk r).p (D.H u.2) * fderiv ℝ D.H u.2 w.2 := by
  intro v
  let B := field D.units i.ε i.B
  let p := pressure D.units i.ε i.p
  have hv := h.valid _ hu.2
  have he := i.scale D.pos
  have hm : C.position u ∈ spatial D.units i.ε '' i.U :=
    ⟨C.point u,Valid.inU (u := u) hv,rfl⟩
  have hb : DifferentiableAt ℝ B (C.position u) :=
    (he.field_smooth.contDiffAt (he.isOpen.mem_nhds hm)).differentiableAt (by simp)
  have hp : DifferentiableAt ℝ p (C.position u) :=
    (he.pressure_smooth.contDiffAt (he.isOpen.mem_nhds hm)).differentiableAt (by simp)
  have hx := Valid.position_smooth (u := u) hv
  have hc := DiskRadial.pullback_curl (hx.of_le (by simp)) hb v w
  have hf (a : Cover) : C.form r a =ᶠ[𝓝 u]
      fun y => inner ℝ (B (C.position y)) (fderiv ℝ C.position y a) := by
    filter_upwards [(open_domain _).mem_nhds hu] with y hy
    exact (Valid.form (u := y) (h.valid _ hy.2) r a).symm
  have hpe : p ∘ C.position =ᶠ[𝓝 u] fun y => (C.disk r).p (D.H y.2) := by
    filter_upwards [(open_domain _).mem_nhds hu] with y hy
    exact Valid.pressure_eq (u := y) (h.valid _ hy.2) _
  have hg := hpe.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hp (hx.differentiableAt (by simp)),
    (h.profile_deriv hu hn (C.p_smooth r)).fderiv] at hg
  have hvel : B (C.position u) = (1+u.2.1)^2 • fderiv ℝ C.position u v :=
    Valid.velocity (u := u) hv
  rw [(hf w).fderiv_eq,(hf v).fderiv_eq,hc,← real_inner_smul_left,
    ← cross_smul_right,← hvel]
  erw [he.balance _ hm,← fderiv_eq_inner_gradient]
  exact DFunLike.congr_fun hg w

theorem Local.force_off (h : C.Local r) {z : Plane} (hz : z ∈ (C.disk r).base) (hn : z ≠ 0) :
    2*C.lambda z + fderiv ℝ C.lambda z z =
      -BoozerDisk.slope (C.disk r).p (D.H z) / (1+z.1)^2 -
        C.speed z * BoozerDisk.slope (C.disk r).a (D.H z) := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp (show (⇑(fderiv ℝ D.H z)) ≠ fun _ => 0 from
    fun he => (h.strict hz hn).2 (ContinuousLinearMap.ext (congrFun he)))
  have hu : ((0,z) : Cover) ∈ (C.disk r).domain := ⟨trivial,hz⟩
  have hc := h.curl hu hn (0,w)
  dsimp only at hc
  have hct := h.contract hu hn (0,w)
  dsimp only at hct
  rw [hct] at hc
  have hh := mul_right_cancel₀ (show fderiv ℝ D.H z w ≠ 0 from hw)
    ((mul_assoc _ _ _).trans hc)
  have hp := Valid.strength_pos (u := (0,z)) (h.valid _ hz)
  have hne : 1+z.1 ≠ 0 := hp.ne'
  field_simp
  linear_combination -hh

theorem Local.force (h : C.Local r) (z : Plane) (hz : z ∈ (C.disk r).base) :
    2*C.lambda z + fderiv ℝ C.lambda z z =
      -BoozerDisk.slope (C.disk r).p (D.H z) / (1+z.1)^2 -
        C.speed z * BoozerDisk.slope (C.disk r).a (D.H z) := by
  have hv := h.valid z hz
  have ht := (open_base _).mem_nhds hz
  have hl := Valid.sLambda (u := (0,z)) hv
  have h1 : ContinuousAt (fun y => 2*C.lambda y + fderiv ℝ C.lambda y y) z :=
    (continuousAt_const.mul hl.continuousAt).add
      ((hl.continuousAt_fderiv (by simp)).clm_apply continuousAt_id)
  have hm : MapsTo D.H (C.disk r).base (Ico 0 (C.disk r).δ) :=
    fun _ hy => (h.valid _ hy).range r
  have hh : ContinuousOn D.H (C.disk r).base :=
    fun _ hy => (h.valid _ hy).hH.continuousAt.continuousWithinAt
  have ha := ((slope_smooth (C.a_smooth r)).continuousOn.comp hh hm).continuousAt ht
  have hp := ((slope_smooth (C.p_smooth r)).continuousOn.comp hh hm).continuousAt ht
  have hn : 1+z.1 ≠ 0 := (Valid.strength_pos (u := (0,z)) hv).ne'
  have h2 : ContinuousAt (fun y =>
      -BoozerDisk.slope (C.disk r).p (D.H y) / (1+y.1)^2 -
        C.speed y * BoozerDisk.slope (C.disk r).a (D.H y)) z :=
    (hp.neg.div ((continuousAt_const.add continuousAt_fst).pow 2)
      (pow_ne_zero 2 hn)).sub (hv.hq.continuousAt.mul ha)
  by_cases hz0 : z = 0
  · subst z
    have he : (fun y => 2*C.lambda y + fderiv ℝ C.lambda y y) =ᶠ[𝓝[≠] 0]
        fun y => -BoozerDisk.slope (C.disk r).p (D.H y) / (1+y.1)^2 -
          C.speed y * BoozerDisk.slope (C.disk r).a (D.H y) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with y hy hyt
      exact h.force_off hyt hy
    exact tendsto_nhds_unique ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
      (h2.tendsto.mono_left nhdsWithin_le_nhds)
  exact h.force_off hz hz0

end
end QS.RankDisk.Gauge.Shift
