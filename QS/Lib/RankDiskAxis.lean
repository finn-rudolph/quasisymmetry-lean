module

public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskFrenet
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Periodicity and smoothness of the axial data of an actual strength disk: the Frenet data, the
tilt `s` and the binormal coefficients `f m`. One turn of the axis is a period of the chart on
the domain (`fibers`), so every quantity read off near the axis is periodic. -/

@[expose] public section

namespace QS.RankDisk

open QS.RankOne Filter Topology
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

theorem base_isOpen (d : RankOne.Disk) : IsOpen d.base := by
  show IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < d.radius ^ 2}
  exact isOpen_lt (by fun_prop) continuous_const

theorem domain_isOpen (d : RankOne.Disk) : IsOpen d.domain :=
  isOpen_univ.prod (base_isOpen d)

theorem zero_mem_base' (hd : IsStrengthDisk V B p d) : (0 : ℝ × ℝ) ∈ d.base := by
  show (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 < d.radius ^ 2
  simpa using pow_pos hd.radius_pos 2

theorem axis_periodic (hd : IsStrengthDisk V B p d) : Function.Periodic d.axis d.period :=
  hd.closed_axis.periodic

/-- One turn of the axis is a period of the chart on the domain. -/
theorem X_shift (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.domain) :
    d.X (u.1 + d.period, u.2) = d.X u := by
  have hu' : (u.1 + d.period, u.2) ∈ d.domain := ⟨trivial, hu.2⟩
  exact (hd.fibers _ hu' u hu).2 ⟨rfl, 1, by push_cast; ring⟩

theorem fderiv_X_shift (hd : IsStrengthDisk V B p d) {u : ℝ × ℝ × ℝ} (hu : u ∈ d.domain) :
    fderiv ℝ d.X (u.1 + d.period, u.2) = fderiv ℝ d.X u := by
  have h : (fun y => d.X (y + (d.period, (0 : ℝ × ℝ)))) =ᶠ[𝓝 u] d.X := by
    filter_upwards [(domain_isOpen d).mem_nhds hu] with y hy
    have e : y + (d.period, (0 : ℝ × ℝ)) = (y.1 + d.period, y.2) := by
      ext <;> simp
    rw [e, X_shift hd hy]
  have e : (u.1 + d.period, u.2) = u + (d.period, (0 : ℝ × ℝ)) := by
    ext <;> simp
  rw [e, ← fderiv_comp_add_right, h.fderiv_eq]

theorem Xx_shift (hd : IsStrengthDisk V B p d) (l : ℝ) {z : ℝ × ℝ} (hz : z ∈ d.base) :
    d.Xx (l + d.period, z) = d.Xx (l, z) := by
  simp only [Disk.Xx]
  rw [fderiv_X_shift hd (u := (l, z)) ⟨trivial, hz⟩]

theorem tilt_periodic (hd : IsStrengthDisk V B p d) : Function.Periodic d.tilt d.period :=
  fun l => by
    simp only [Disk.tilt, Xx_shift hd l (zero_mem_base' hd),
      binormal_periodic (axis_periodic hd) l, curvature_periodic (axis_periodic hd) l]

theorem binormal_shift (hd : IsStrengthDisk V B p d) (l : ℝ) (z : ℝ × ℝ)
    (hz : d.unshear (l, z) ∈ d.base) :
    d.binormal (l + d.period, z) = d.binormal (l, z) := by
  have hu : d.unshear (l + d.period, z) = d.unshear (l, z) := by
    simp only [Disk.unshear, tilt_periodic hd l]
  have hX : d.X (l + d.period, d.unshear (l, z)) = d.X (l, d.unshear (l, z)) :=
    X_shift hd (u := (l, d.unshear (l, z))) ⟨trivial, hz⟩
  simp only [Disk.binormal, Disk.displacement, hu, hX, axis_periodic hd l,
    binormal_periodic (axis_periodic hd) l, curvature_periodic (axis_periodic hd) l]

/-- The binormal coefficients are periodic. -/
theorem free_periodic (hd : IsStrengthDisk V B p d) (m : ℕ) :
    Function.Periodic (d.data.f m) d.period := fun l => by
  have hc : Continuous fun u : ℝ => d.unshear (l, (u, (0 : ℝ))) := by
    show Continuous fun u : ℝ => (u, (0 : ℝ) - d.tilt l * u)
    fun_prop
  have hmem : d.unshear (l, ((0 : ℝ), (0 : ℝ))) ∈ d.base := by
    have e : d.unshear (l, ((0 : ℝ), (0 : ℝ))) = 0 := by
      simp [Disk.unshear]
    rw [e]
    exact zero_mem_base' hd
  have hev : (fun u : ℝ => d.binormal (l + d.period, (u, (0 : ℝ)))) =ᶠ[𝓝 0]
      (fun u : ℝ => d.binormal (l, (u, (0 : ℝ)))) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds ((base_isOpen d).mem_nhds hmem)] with u hu
    exact binormal_shift hd l (u, 0) hu
  show BoozerDisk.jet (fun z => d.binormal (l + d.period, z)) m 0 =
    BoozerDisk.jet (fun z => d.binormal (l, z)) m 0
  simp only [BoozerDisk.jet, iteratedDeriv_zero]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (hev.iteratedFDeriv ℝ m).eq_of_nhds]

theorem tilt_contDiff (hd : IsStrengthDisk V B p d) : ContDiff ℝ ∞ d.tilt := by
  have hD : ContDiffOn ℝ ∞ (fun y => fderiv ℝ d.X y) d.domain :=
    hd.smooth.fderiv_of_isOpen (domain_isOpen d) (by simp)
  have hι : ContDiff ℝ ∞ fun l : ℝ => ((l, (0 : ℝ × ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
  have hXx : ContDiff ℝ ∞ fun l : ℝ => d.Xx (l, 0) := by
    rw [← contDiffOn_univ]
    have h1 : ContDiffOn ℝ ∞ (fun l : ℝ => fderiv ℝ d.X (l, (0 : ℝ × ℝ))) Set.univ :=
      hD.comp hι.contDiffOn fun l _ => ⟨trivial, zero_mem_base' hd⟩
    exact h1.clm_apply contDiffOn_const
  have hk := curvature_contDiff hd.smooth_axis hd.curvature_pos
  exact (hXx.inner ℝ (binormal_contDiff hd.smooth_axis hd.curvature_pos)).div hk
    fun l => (hd.curvature_pos l).ne'

/-! ### Parametric partial derivatives -/

section param

variable {G : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}

/-- Iterated partial derivatives in the second variable. -/
noncomputable def partialIter (G : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => G
  | k + 1 => fun q => fderiv ℝ (partialIter G k) q (0, 1)

theorem partialIter_contDiffOn (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (partialIter G k) W
  | 0 => hG
  | k + 1 =>
    ((partialIter_contDiffOn hW hG k).fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem iteratedDeriv_eq_partialIter (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W) (l : ℝ) :
    ∀ k : ℕ, ∀ u : ℝ, (l, u) ∈ W →
      iteratedDeriv k (fun u => G (l, u)) u = partialIter G k (l, u)
  | 0, u, _ => by simp [partialIter]
  | k + 1, u, hu => by
    rw [iteratedDeriv_succ]
    have hslice : IsOpen {v : ℝ | (l, v) ∈ W} := hW.preimage (by fun_prop)
    have hev : iteratedDeriv k (fun u => G (l, u)) =ᶠ[𝓝 u] fun v => partialIter G k (l, v) := by
      filter_upwards [hslice.mem_nhds hu] with v hv
      exact iteratedDeriv_eq_partialIter hW hG l k v hv
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (partialIter G k) (l, u) :=
      ((partialIter_contDiffOn hW hG k).differentiableOn (by simp)).differentiableAt
        (hW.mem_nhds hu)
    have hp : HasDerivAt (fun v : ℝ => ((l, v) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) u :=
      (hasDerivAt_const u l).prodMk (hasDerivAt_id u)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt u hp).deriv

/-- The `m`-th partial derivative at `u = 0` of a function `C^∞` on an open set containing
`ℝ × {0}` is `C^∞` in the parameter. -/
theorem contDiff_iteratedDeriv_param (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    (h0 : ∀ l, (l, (0 : ℝ)) ∈ W) (m : ℕ) :
    ContDiff ℝ ∞ fun l => iteratedDeriv m (fun u => G (l, u)) 0 := by
  have e : (fun l => iteratedDeriv m (fun u => G (l, u)) 0) = fun l => partialIter G m (l, 0) :=
    funext fun l => iteratedDeriv_eq_partialIter hW hG l m 0 (h0 l)
  rw [e, ← contDiffOn_univ]
  exact (partialIter_contDiffOn hW hG m).comp
    (by fun_prop : ContDiff ℝ ∞ fun l : ℝ => ((l, 0) : ℝ × ℝ)).contDiffOn fun l _ => h0 l

end param

/-- The binormal coefficients are smooth. -/
theorem free_contDiff (hd : IsStrengthDisk V B p d) (m : ℕ) : ContDiff ℝ ∞ (d.data.f m) := by
  have hts := tilt_contDiff hd
  have hshear : ContDiff ℝ ∞ fun q : ℝ × ℝ => d.unshear (q.1, (q.2, (0 : ℝ))) := by
    show ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, (0 : ℝ) - d.tilt q.1 * q.2)
    exact contDiff_snd.prodMk (contDiff_const.sub ((hts.comp contDiff_fst).mul contDiff_snd))
  set W : Set (ℝ × ℝ) := {q | d.unshear (q.1, (q.2, (0 : ℝ))) ∈ d.base} with hWdef
  have hW : IsOpen W := (base_isOpen d).preimage hshear.continuous
  have h0 : ∀ l, (l, (0 : ℝ)) ∈ W := fun l => by
    show d.unshear (l, ((0 : ℝ), (0 : ℝ))) ∈ d.base
    have e : d.unshear (l, ((0 : ℝ), (0 : ℝ))) = 0 := by simp [Disk.unshear]
    rw [e]
    exact zero_mem_base' hd
  have hXc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => d.X (q.1, d.unshear (q.1, (q.2, (0 : ℝ))))) W :=
    hd.smooth.comp (contDiff_fst.prodMk hshear).contDiffOn fun q hq => ⟨trivial, hq⟩
  have hax : ContDiff ℝ ∞ fun q : ℝ × ℝ => d.axis q.1 := hd.smooth_axis.comp contDiff_fst
  have hBn : ContDiff ℝ ∞ fun q : ℝ × ℝ => Frenet.binormal d.axis q.1 :=
    (binormal_contDiff hd.smooth_axis hd.curvature_pos).comp contDiff_fst
  have hk : ContDiff ℝ ∞ fun q : ℝ × ℝ => Frenet.curvature d.axis q.1 :=
    (curvature_contDiff hd.smooth_axis hd.curvature_pos).comp contDiff_fst
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => d.binormal (q.1, (q.2, (0 : ℝ)))) W :=
    ((hXc.sub hax.contDiffOn).inner ℝ hBn.contDiffOn).div hk.contDiffOn
      fun q _ => (hd.curvature_pos q.1).ne'
  have h := (contDiff_iteratedDeriv_param hW hG h0 m).div_const
    ((m.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))
  convert h using 1
  funext l
  show BoozerDisk.jet (fun z => d.binormal (l, z)) m 0 = _
  simp only [BoozerDisk.jet, iteratedDeriv_zero]

end QS.RankDisk
