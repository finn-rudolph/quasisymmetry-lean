module

public import QS.Lib.ClockQuadraticExample
public import QS.Proofs.ClockQuadraticExampleRoot
public import QS.Proofs.QuarticExampleGeometry
public import QS.Proofs.QuarticExampleModes
public import QS.Defs.PressureClock
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The example before and after the unit quartic pairs are added.
The conic orbit (ξ, η) is (K-A, -Kσ). A quarter turn and scaling by V
give the required quadratic transport everywhere, including at a turn. -/

@[expose] public section

namespace QS.ClockQuadraticExample

open Quartic
open QuarticExample (conic K S K_pos conic_form conic_regular conic_moves conic_riccati
  conic_Gc activate activate_regular activate_unit)
open scoped ContDiff

noncomputable section

def A (t : ℝ) := QuarticExample.read Input.amp t
def V (t : ℝ) := QuarticExample.read Input.V t

/-- I₆ is unused at P5. Choosing its value to equal V gives V a
constant slot of its own in the existing differential chart. -/
def profile (t : ℝ) : PressureProfiles where
  b i j := QuarticExample.read (strengthAt i j) t
  g := 1 / (2*t)
  n := t
  I₂ := QuarticExample.read Input.current t
  I₄ := QuarticExample.read Input.I4 t
  I₆ := V t
  j₂ := 0
  j₄ := 0
  pp := 0
  pp2 := QuarticExample.read Input.pp2 t
  pp4 := 0

def base (t : ℝ) := conic (profile t) 1 (A t) t

def forced (t : ℝ) : PressureData :=
  { base t with modes := {
    a := fun j m => if j = 2 ∧ m = 2 then fun l => -V t * η (base t) t l else 0
    b := fun j m => if j = 2 ∧ m = 2 then fun l => V t * ξ (base t) (A t) l else 0 } }

def exampleData (t : ℝ) := activate (forced t)

structure Parameters (t : ℝ) : Prop where
  pos : 0 < t
  eq : equation t = 0
  large : 1 < A t
  amplitude : 0 < V t
  pressure : (profile t).pp2 < 0

theorem parameters : ∃ t, Parameters t := by
  obtain ⟨t, h, h₁, h₂, h₃, h₄⟩ := root
  exact ⟨t, h, h₁, h₂, h₃, h₄⟩

namespace Parameters

variable {t : ℝ} (p : Parameters t)
include p

theorem regular : (base t).RegularOn Set.univ :=
  conic_regular p.large p.pos.ne' 1 t

theorem form : (base t).HasConicOn Set.univ 1 (A t) t 0 :=
  conic_form (.inl rfl) p.large p.pos.ne' (one_mul _).symm

theorem path : Orbit (base t) Set.univ (A t) t := orbit p.regular p.form

theorem riccati : (forced t).RiccatiOn Set.univ :=
  conic_riccati (r := profile t) (a := 1) p.large (one_mul t).symm

theorem moving : (exampleData t).MovesOn Set.univ :=
  conic_moves p.large p.pos.ne' (profile t) 1

theorem zero_norm (l : ℝ) : (exampleData t).Gc l = 0 := by
  change (conic (profile t) 1 (A t) t).Gc l = 0
  rw [conic_Gc p.large (one_mul t).symm]
  ring

theorem turn : deriv (exampleData t).k 0 = 0 := by
  have hs := (p.form.2.2.2.2 0 (Set.mem_univ _)).2.1
  rw [show (base t).σ 0 = 0 by simp [base, conic, S]] at hs
  have hk := (p.regular.positive 0 (Set.mem_univ _)).ne'
  have ht := p.pos.ne'
  field_simp at hs
  change deriv (base t).k 0 = 0
  simpa only [zero_mul] using hs.symm

theorem analytic : (exampleData t).AnalyticOn Set.univ := by
  have hK : ContDiff ℝ ω (K (A t) t) := by unfold K; fun_prop
  have hS : ContDiff ℝ ω (S (A t) t) := by unfold S; fun_prop
  have hn (l : ℝ) := (K_pos p.large t l).ne'
  refine ⟨fun l _ => (hK.sqrt hn).contDiffAt.analyticAt, ?_,
    fun l _ => (hS.neg.div hK hn).contDiffAt.analyticAt⟩
  have hτ : ContDiff ℝ ω (base t).τ :=
    contDiff_const.sub (contDiff_const.div hK hn)
  exact fun l _ => hτ.contDiffAt.analyticAt

theorem forced_regular : (forced t).RegularOn Set.univ := by
  have h := p.regular
  refine ⟨h.isOpen, h.transverse, h.positive, h.curvature, h.torsion, h.tilt, ?_⟩
  intro j m _ _
  by_cases he : j = 2 ∧ m = 2
  · obtain ⟨rfl,rfl⟩ := he
    have hk := contDiffOn_univ.mp h.curvature
    have hd : ContDiff ℝ ∞ (deriv (base t).k) := hk.deriv' (n := ∞)
    have hη : ContDiff ℝ ∞ (η (base t) t) := (hk.mul hd).neg.div_const t
    have hξ : ContDiff ℝ ∞ (ξ (base t) (A t)) := (hk.pow 2).sub contDiff_const
    simp only [TransportPairs.OscillatesOn, forced, ite_true, and_self]
    refine ⟨(contDiff_const.mul hη).contDiffOn, (contDiff_const.mul hξ).contDiffOn, fun l hl => ?_⟩
    obtain ⟨dx, dy⟩ := p.path.spin l hl
    rw [(dy.const_mul (-V t)).deriv, (dx.const_mul (V t)).deriv]
    change _ = -(↑(2 : ℕ) : ℝ) * t * _ ∧ _ = (↑(2 : ℕ) : ℝ) * t * _
    push_cast
    constructor <;> ring
  · simp only [TransportPairs.OscillatesOn, forced, he, ite_false]
    exact ⟨contDiffOn_const, contDiffOn_const, fun l _ => by simp⟩

theorem active (l : ℝ) : (exampleData t).modes.ActiveAt l 2 2 := by
  change 0 < (-V t * η (base t) t l)^2 + (V t * ξ (base t) (A t) l)^2
  rw [mul_pow, mul_pow, neg_sq, ← mul_add, add_comm, p.path.norm l (Set.mem_univ _)]
  exact mul_pos (pow_pos p.amplitude _) (by nlinarith [p.large])

theorem speed : (exampleData t).profiles.g * (exampleData t).profiles.n = 1 / 2 := by
  change 1 / (2*t) * t = 1 / 2
  have := p.pos.ne'
  field_simp

theorem reduced : IsReducedSpeed ((exampleData t).profiles.g * (exampleData t).profiles.n) 1 2 := by
  rw [p.speed]
  norm_num [IsReducedSpeed]

theorem compatible : (exampleData t).CompatibleOn Set.univ := by
  refine ⟨one_div_pos.mpr (mul_pos two_pos p.pos), ?_, .inr ⟨rfl, rfl, 1, 2, p.reduced, ?_⟩⟩
  · change QuarticExample.read ⟨1, []⟩ t = 0
    simp [QuarticExample.read, QuarticExample.polynomial]
  · intro j m _ _ hm l _
    have h2 : m ≠ 2 := by omega
    have h4 : m ≠ 4 := by omega
    simp [exampleData, activate, forced, h2, h4]

end Parameters
end
end QS.ClockQuadraticExample
