module

public import QS.Lib.RankGaugeMean
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The final chart and one common radius for the geometric and profile equations. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Set Filter Topology DefiniteDisk.Chart PrimitiveRank
open scoped ContDiff

noncomputable section

variable {i : Input} {R : Product i} {D : Plan R}

theorem small_radius {P : Plane → Prop} (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Plane, z.1^2 + z.2^2 < r^2 → P z := by
  obtain ⟨δ,hδ,hh⟩ := small_disc h
  refine ⟨Real.sqrt (2*δ), by positivity, fun z hz => hh z ?_⟩
  rw [Real.sq_sqrt (by positivity)] at hz
  change (z.1^2 + z.2^2)/2 < δ
  linarith

theorem bij {T : Plane → Plane} {z : Plane} (hj : jac T z ≠ 0) :
    Function.Bijective (fderiv ℝ T z) :=
  let hinj := det_inj (L := fderiv ℝ T z) hj
  ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ T z).toLinearMap) hinj⟩

theorem Plan.inj_near (D : Plan R) :
    ∃ V ∈ 𝓝 (0 : Plane), InjOn D.T V := by
  have hh := D.area.self_of_nhds
  have hb := bij (T := D.T) (z := 0) (right_ne_zero_of_mul (by rw [hh]; norm_num))
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ D.T 0)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt D.T (e : Plane →L[ℝ] Plane) 0 := D.smooth.diff.hasFDerivAt
  let P := D.smooth.zero.toOpenPartialHomeomorph D.T hd (by simp)
  have hz : (0 : Plane) ∈ P.source := D.smooth.zero.mem_toOpenPartialHomeomorph_source _ _
  exact ⟨P.source, P.open_source.mem_nhds hz,P.injOn⟩

theorem Plan.critical (D : Plan R) : fderiv ℝ D.H 0 = 0 := by
  have hs : DifferentiableAt ℝ R.height (D.T 0) := by rw [D.zero]; exact R.height_smooth.diff
  have hh : fderiv ℝ D.H 0 = _ :=
    ((hs.hasFDerivAt.comp 0 D.smooth.diff.hasFDerivAt).const_mul D.d).fderiv
  rw [hh,D.zero,R.critical]
  simp

def Plan.transverse (D : Plan R) (z : Plane) : Plane := (-part Y D.H z,part X D.H z)

theorem Plan.transverse_zero (D : Plan R) : D.transverse 0 = 0 := by
  simp [transverse,part,D.critical]

namespace Shift

variable (C : Shift D)

def phase (u : Cover) := u.1 / D.g - C.f u.2
def coord (u : Cover) : Cover := (C.phase u, D.T u.2)
def point (u : Cover) := R.W (C.coord u)
def position (u : Cover) := RankOne.spatial D.units i.ε (C.point u)
def rho (u : Cover) := i.ε * i.A₀ / i.b * i.potential (C.point u)
def speed (z : Plane) := i.A₀ * R.q (D.T z) + D.g * fderiv ℝ C.f z (D.transverse z)
def lambda (z : Plane) := D.d / i.b * C.b z

def disk (r : ℝ) : RankOne.Disk where
  radius := r
  δ := R.δ / (i.A₀ / D.d)
  g := D.g
  X := C.position
  H := D.H
  q := C.speed
  Λ := C.lambda
  a := fun t => R.G (i.A₀ / D.d * t) / i.A₀
  p := fun t => R.P (i.A₀ / D.d * t) / i.b^2
  ρ := C.rho

theorem speed_zero : C.speed 0 = 1 := by
  simp [speed, D.zero,R.speed,D.transverse_zero,i.ap.ne']

theorem speed_smooth : Smooth C.speed := by
  filter_upwards [D.to_disk,D.smooth,C.sf.der,D.sH.dp X,D.sH.dp Y] with z hh ht hf hx hy
  have hq := R.ham.speed_smooth.contDiffAt (isOpen_orbitDisk.mem_nhds hh)
  exact (contDiffAt_const.mul (hq.comp z ht)).add
    (contDiffAt_const.mul (hf.clm_apply (hy.neg.prodMk hx)))

/-- All conditions that need a shrink are independent of the action time. -/
structure Valid (z : Plane) : Prop where
  hT : ContDiffAt ℝ ∞ D.T z
  hf : ContDiffAt ℝ ∞ C.f z
  hb : ContDiffAt ℝ ∞ C.b z
  hq : ContDiffAt ℝ ∞ C.speed z
  hH : ContDiffAt ℝ ∞ D.H z
  ht : ContDiffAt ℝ ∞ R.height (D.T z)
  mem : D.T z ∈ orbitDisk
  area : D.d^2 * R.density (D.T z) * jac D.T z = 1
  strength : R.abscissa (D.T z) = z.1
  radial : D.β X z - D.pair z * part X C.f z = -z.2*C.b z ∧
    D.β Y z - D.pair z * part Y C.f z = z.1*C.b z
  pair : 0 < D.pair z
  speed : 0 < C.speed z

theorem valid_near : ∀ᶠ z in 𝓝 0, C.Valid z := by
  have hp := D.sp.zero.continuousAt.eventually (lt_mem_nhds (show 0 < D.pair 0 by
    rw [D.pair0]; exact i.ap))
  have hq := C.speed_smooth.zero.continuousAt.eventually (lt_mem_nhds (show 0 < C.speed 0 by
    rw [C.speed_zero]; norm_num))
  filter_upwards [D.smooth,C.sf,C.sb,C.speed_smooth,D.sH,
    (D.smooth.tend D.zero).eventually R.height_smooth,D.to_disk,D.area,D.strength,
    C.radial,hp,hq] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩

structure Local (r : ℝ) : Prop where
  pos : 0 < r
  inj : InjOn D.T (C.disk r).base
  valid : ∀ z ∈ (C.disk r).base, C.Valid z

theorem radius : ∃ r, C.Local r := by
  obtain ⟨V,hV,h⟩ := D.inj_near
  obtain ⟨r,hr,hh⟩ := small_radius ((eventually_mem_set.mpr hV).and C.valid_near)
  exact ⟨r,hr,h.mono (fun _ hz => (hh _ hz).1),fun _ hz => (hh _ hz).2⟩

variable {C : Shift D} {r : ℝ} {z : Plane}

theorem Valid.bijective (h : C.Valid z) : Function.Bijective (fderiv ℝ D.T z) := by
  apply bij
  intro he
  have := h.area
  rw [he,mul_zero] at this
  exact zero_ne_one this

theorem Local.zero (h : C.Local r) : (0 : Plane) ∈ (C.disk r).base := by
  change (0:Plane).1^2 + (0:Plane).2^2 < r^2
  simpa using pow_pos h.pos 2

theorem Local.strict (h : C.Local r) (hz : z ∈ (C.disk r).base) (hn : z ≠ 0) :
    0 < D.H z ∧ fderiv ℝ D.H z ≠ 0 := by
  have v := h.valid z hz
  have hne : D.T z ≠ 0 := fun he => hn (h.inj hz h.zero (he.trans D.zero.symm))
  have hf := v.ht.differentiableAt (by simp)
  obtain ⟨hp,hd⟩ := R.regular v.mem hne hf
  refine ⟨mul_pos D.pos hp,fun he => hd ?_⟩
  have hh : fderiv ℝ D.H z = _ :=
    ((hf.hasFDerivAt.comp z (v.hT.differentiableAt (by simp)).hasFDerivAt).const_mul D.d).fderiv
  rw [hh] at he
  have hh' := (smul_eq_zero.mp he).resolve_left D.pos.ne'
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨v',rfl⟩ := v.bijective.2 w
  exact DFunLike.congr_fun hh' v'

end Shift

end
end QS.RankDisk.Gauge
