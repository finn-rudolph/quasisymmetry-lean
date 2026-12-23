module

public import QS.Proofs.FillingExampleSolid
public import QS.Proofs.CoreExampleStar
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Solids of revolution about `north` from their meridian sections.

A set `S` of meridian points `(t, z) = (R², z)` with `t > 0` revolves to
`revolve S = {x | (q x, x 2) ∈ S}`. If a smooth map `D` of the open unit disk onto `S` is
injective with bijective derivative (`IsMeridianChart`), then
`(φ, y) ↦ (√(D y).1 cos φ, √(D y).1 sin φ, (D y).2)` makes `revolve S` an open solid torus
(`isOpenSolidTorus_revolve`). This generalizes `solidChart`. The solid of an axisymmetric
primitive is the revolution of its meridian section (`Axi.starSolid_eq`). -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample
open scoped ContDiff

noncomputable section

/-- The open unit disk, the meridian factor of `solidCover`. -/
def unitDisk : Set (ℝ × ℝ) := {y | y.1 ^ 2 + y.2 ^ 2 < 1}

/-- A diffeomorphism of the open unit disk onto a meridian section `S` in the coordinates
`(t, z) = (R², z)`. -/
structure IsMeridianChart (D : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) : Prop where
  smooth : ContDiffOn ℝ ∞ D unitDisk
  image_eq : D '' unitDisk = S
  injOn : Set.InjOn D unitDisk
  bijective : ∀ y ∈ unitDisk, Function.Bijective (fderiv ℝ D y)

/-- The solid of revolution of a meridian section. -/
def revolve (S : Set (ℝ × ℝ)) : Set E3 := {x | (q x, x 2) ∈ S}

/-- The chart of the solid of revolution. -/
def revolveChart (D : ℝ × ℝ → ℝ × ℝ) (u : ℝ × ℝ × ℝ) : E3 :=
  frame u.1 (√(D u.2).1) 0 (D u.2).2

theorem isOpen_unitDisk : IsOpen unitDisk := isOpen_lt (by fun_prop) continuous_const

namespace IsMeridianChart

variable {D : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}

theorem mem (h : IsMeridianChart D S) {y : ℝ × ℝ} (hy : y ∈ unitDisk) : D y ∈ S :=
  h.image_eq ▸ Set.mem_image_of_mem D hy

theorem pos (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) {y : ℝ × ℝ} (hy : y ∈ unitDisk) :
    0 < (D y).1 :=
  hS _ (h.mem hy)

theorem contDiffOn_snd (h : IsMeridianChart D S) :
    ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => D u.2) solidCover :=
  h.smooth.comp contDiff_snd.contDiffOn fun _ hu => hu

theorem contDiffOn_chart (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) :
    ContDiffOn ℝ ∞ (revolveChart D) solidCover := by
  have h1 : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => (D u.2).1) solidCover :=
    contDiff_fst.comp_contDiffOn h.contDiffOn_snd
  have h2 : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => (D u.2).2) solidCover :=
    contDiff_snd.comp_contDiffOn h.contDiffOn_snd
  have hR : ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => √(D u.2).1) solidCover :=
    h1.sqrt fun u hu => (h.pos hS hu).ne'
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => √(D u.2).1 * cos u.1 - 0 * sin u.1) solidCover
    exact (hR.mul (by fun_prop)).sub (by fun_prop)
  · show ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => √(D u.2).1 * sin u.1 + 0 * cos u.1) solidCover
    exact (hR.mul (by fun_prop)).add (by fun_prop)
  · show ContDiffOn ℝ ∞ (fun u : ℝ × ℝ × ℝ => (D u.2).2) solidCover
    exact h2

theorem q_chart (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ solidCover) : q (revolveChart D u) = (D u.2).1 := by
  simp only [revolveChart, q_frame]
  rw [Real.sq_sqrt (h.pos hS hu).le]; ring

theorem chart_apply2 (u : ℝ × ℝ × ℝ) : revolveChart D u 2 = (D u.2).2 := by
  simp only [revolveChart, frame_apply2]

theorem image_chart (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) :
    revolveChart D '' solidCover = revolve S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    show (q (revolveChart D u), revolveChart D u 2) ∈ S
    rw [h.q_chart hS hu, chart_apply2]
    exact h.mem hu
  · intro x hx
    have hx' : (q x, x 2) ∈ D '' unitDisk := h.image_eq.symm ▸ hx
    obtain ⟨y, hy, hDy⟩ := hx'
    have hq : 0 < q x := hS _ hx
    have hxx : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := hq.ne'
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_polar hxx
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = √(q x) := rfl
    rw [hsq] at hψ0 hψ1
    refine ⟨(ψ, y), hy, ?_⟩
    simp only [revolveChart, hDy]
    apply ext3
    · rw [frame_apply0, hψ0]; ring
    · rw [frame_apply1, hψ1]; ring
    · rw [frame_apply2]

theorem chart_eq_iff (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) {u v : ℝ × ℝ × ℝ}
    (hu : u ∈ solidCover) (hv : v ∈ solidCover) :
    revolveChart D u = revolveChart D v ↔ u.2 = v.2 ∧ SameAngle u.1 v.1 := by
  constructor
  · intro huv
    have hq := congrArg q huv
    rw [h.q_chart hS hu, h.q_chart hS hv] at hq
    have hz := congrArg (fun x : E3 => x 2) huv
    simp only [chart_apply2] at hz
    have h2 : u.2 = v.2 := h.injOn hu hv (Prod.ext hq hz)
    have hR : √(D u.2).1 = √(D v.2).1 := by rw [h2]
    have hRv : 0 < √(D v.2).1 := Real.sqrt_pos.2 (h.pos hS hv)
    have h0 := congrArg (fun x : E3 => x 0) huv
    have h1 := congrArg (fun x : E3 => x 1) huv
    simp only [revolveChart, frame_apply0, frame_apply1, hR, zero_mul, sub_zero, add_zero] at h0 h1
    exact ⟨h2, sameAngle_of_cos_sin (mul_left_cancel₀ hRv.ne' h0)
      (mul_left_cancel₀ hRv.ne' h1)⟩
  · rintro ⟨h2, h1⟩
    unfold revolveChart
    rw [h2, show frame u.1 = frame v.1 from by
      funext a b c; simp only [frame, cos_eq_of_sameAngle h1, sin_eq_of_sameAngle h1]]

theorem hasDerivAt_chart_line (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) (v : ℝ × ℝ × ℝ) :
    HasDerivAt (fun τ : ℝ => revolveChart D (u + τ • v))
      (frame u.1 ((fderiv ℝ D u.2 v.2).1 / (2 * √(D u.2).1)) (√(D u.2).1 * v.1)
        (fderiv ℝ D u.2 v.2).2) 0 := by
  have hpos := h.pos hS hu
  have hD : HasFDerivAt D (fderiv ℝ D u.2) u.2 :=
    ((h.smooth.contDiffAt (isOpen_unitDisk.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun τ : ℝ => u.2 + τ • v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add u.2
  have hDl : HasDerivAt (fun τ : ℝ => D (u.2 + τ • v.2)) (fderiv ℝ D u.2 v.2) 0 :=
    hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hP0 : HasDerivAt (fun τ : ℝ => (D (u.2 + τ • v.2)).1) (fderiv ℝ D u.2 v.2).1 0 := by
    have := hDl.hasFDerivAt.fst.hasDerivAt
    simpa using this
  have hZ : HasDerivAt (fun τ : ℝ => (D (u.2 + τ • v.2)).2) (fderiv ℝ D u.2 v.2).2 0 := by
    have := hDl.hasFDerivAt.snd.hasDerivAt
    simpa using this
  have hP : HasDerivAt (fun τ : ℝ => √(D (u.2 + τ • v.2)).1)
      ((fderiv ℝ D u.2 v.2).1 / (2 * √(D u.2).1)) 0 := by
    have := hP0.sqrt (by simpa using hpos.ne')
    simpa using this
  have hψ : HasDerivAt (fun τ : ℝ => u.1 + τ * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add u.1
  have hfun : (fun τ : ℝ => revolveChart D (u + τ • v)) = fun τ =>
      frame (u.1 + τ * v.1) (√(D (u.2 + τ • v.2)).1) 0 (D (u.2 + τ • v.2)).2 := by
    funext τ; simp [revolveChart]
  rw [hfun]
  have := hasDerivAt_frame hψ hP hZ
  simpa using this

theorem fderiv_chart (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ solidCover) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (revolveChart D) u v =
      frame u.1 ((fderiv ℝ D u.2 v.2).1 / (2 * √(D u.2).1)) (√(D u.2).1 * v.1)
        (fderiv ℝ D u.2 v.2).2 := by
  have hdiff : DifferentiableAt ℝ (revolveChart D) u :=
    ((h.contDiffOn_chart hS).contDiffAt (isOpen_solidCover.mem_nhds hu)).differentiableAt
      (by simp)
  have hl : HasDerivAt (fun τ : ℝ => u + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h1 : HasFDerivAt (revolveChart D) (fderiv ℝ (revolveChart D) u)
      ((fun τ : ℝ => u + τ • v) 0) := by
    simpa using hdiff.hasFDerivAt
  have := h1.comp_hasDerivAt (0 : ℝ) hl
  exact this.unique (h.hasDerivAt_chart_line hS hu v)

theorem bijective_fderiv_chart (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    Function.Bijective (fderiv ℝ (revolveChart D) u) := by
  have hR : 0 < √(D u.2).1 := Real.sqrt_pos.2 (h.pos hS hu)
  have hinj : Function.Injective (fderiv ℝ (revolveChart D) u) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [h.fderiv_chart hS hu, frame_eq_zero_iff] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have e1 : (fderiv ℝ D u.2 v.2).1 = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact h
      · exact absurd h (by positivity)
    have e2 : v.1 = 0 := (mul_eq_zero.1 h2).resolve_left hR.ne'
    have e3 : v.2 = 0 := by
      have hD0 : fderiv ℝ D u.2 v.2 = fderiv ℝ D u.2 0 := by
        rw [map_zero]; exact Prod.ext e1 h3
      exact (h.bijective u.2 hu).1 hD0
    exact Prod.ext e2 e3
  have hfin : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (fderiv ℝ (revolveChart D) u).toLinearMap)).1 hinj⟩

end IsMeridianChart

/-- A solid of revolution whose meridian section is a smooth disk is an open solid torus. -/
theorem isOpenSolidTorus_revolve {D : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (h : IsMeridianChart D S) (hS : ∀ p ∈ S, 0 < p.1) : IsOpenSolidTorus (revolve S) :=
  ⟨revolveChart D, h.contDiffOn_chart hS, h.image_chart hS,
    fun _ hu => h.bijective_fderiv_chart hS hu, fun _ hu _ hv => h.chart_eq_iff hS hu hv⟩

namespace Axi

/-- The meridian section of `starSolid r b` in the coordinates `(t, z) = (R², z)`. -/
def meridianSection (A : Axi) (r b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (p.1 - 1) ^ 2 + p.2 ^ 2 < r ^ 2 ∧ A.g p.1 p.2 < b}

theorem starSolid_eq (A : Axi) (r b : ℝ) : A.starSolid r b = revolve (A.meridianSection r b) := by
  ext x
  show (0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2 ∧ A.psi x < b) ↔
    (0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2 ∧ A.g (q x) (x 2) < b)
  rw [psi_eq_g, add_sub_cancel]

/-- The solid of `rankOneGeometry_of_star` is an open solid torus once its meridian section is a
smooth disk. -/
theorem isOpenSolidTorus_starSolid {A : Axi} {r b : ℝ} {D : ℝ × ℝ → ℝ × ℝ}
    (h : IsMeridianChart D (A.meridianSection r b)) : IsOpenSolidTorus (A.starSolid r b) := by
  rw [starSolid_eq]
  exact isOpenSolidTorus_revolve h fun _ hp => hp.1

end Axi

end

end QS.CoreExample
