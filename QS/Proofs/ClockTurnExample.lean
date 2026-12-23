module

public import QS.Proofs.CubicExampleGeometry
public import QS.Proofs.QuarticRigidityPhases
public import QS.Lib.ActiveClockFieldModes
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Full-speed quadratic example at A = 2, with negative frequency and solved strengths. The
rotating pair (K − 2, −Kσ) lets us prove transport and test the curvature at a turn without
dividing by Dk. The transported sine coefficient recovers k² in the clock field. -/

@[expose] public section

namespace QS.ClockTurnExample

open Quartic QuarticExample ActiveClock Pressure
open scoped ContDiff

noncomputable section

def n : ℝ := -Real.sqrt 8
def V : ℝ := n / 36

def profiles : PressureProfiles where
  b i j := match i, j with
    | 2, 0 => 19 / 36
    | 0, 2 => 1 / 36
    | 3, 0 => 11 / 27
    | 1, 2 => 13 / 54
    | _, _ => 0
  g := -1 / (2 * n)
  n := n
  I₂ := n / 6
  I₄ := -n / 72
  I₆ := 0
  j₂ := 0
  j₄ := 0
  pp := 0
  pp2 := 0
  pp4 := 0

def base := conic profiles 1 2 n

/-- (ξ, η) = (K-2, -Kσ). Only the pair (-Vη, Vξ) is present. -/
def d : PressureData :=
  { base with modes := {
    a := fun j m => if j = 2 ∧ m = 2 then fun l => -V * η base n l else 0
    b := fun j m => if j = 2 ∧ m = 2 then fun l => V * ξ base 2 l else 0 } }

theorem negative : n < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr (by norm_num))
theorem square : n ^ 2 = 8 := by rw [n, neg_sq, Real.sq_sqrt (by norm_num)]

theorem speed : d.profiles.g * d.profiles.n = -1 / 2 := by
  change -1 / (2 * n) * n = -1 / 2
  have hn := negative.ne
  field_simp

theorem compatible : d.CompatibleOn Set.univ := by
  have hs : IsReducedSpeed (d.profiles.g * d.profiles.n) (-1) 2 := by
    rw [speed]
    norm_num [IsReducedSpeed]
  refine ⟨div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0)
    (mul_neg_of_pos_of_neg two_pos negative), rfl, .inr ⟨rfl, rfl, -1, 2, hs, ?_⟩⟩
  intro j m _ _ hm l _
  have h2 : m ≠ 2 := by omega
  simp [d, h2]

theorem form : d.HasConicOn Set.univ 1 2 n 0 :=
  conic_form (r := profiles) (.inl rfl) one_lt_two negative.ne (one_mul n).symm

theorem riccati : d.RiccatiOn Set.univ :=
  conic_riccati (r := profiles) (a := 1) one_lt_two (one_mul n).symm

theorem zero_norm (l : ℝ) : d.Gc l = 0 := CubicExample.full_zero form l

private theorem smooth : base.RegularOn Set.univ :=
  conic_regular (r := profiles) one_lt_two negative.ne 1 n

theorem path : Orbit base Set.univ 2 n := orbit smooth (a := 1) (l₀ := 0) form

theorem regular : d.RegularOn Set.univ := by
  refine ⟨smooth.isOpen, smooth.transverse, smooth.positive, smooth.curvature,
    smooth.torsion, smooth.tilt, ?_⟩
  intro j m _ _
  by_cases he : j = 2 ∧ m = 2
  · obtain ⟨rfl,rfl⟩ := he
    have hk := contDiffOn_univ.mp smooth.curvature
    have hd : ContDiff ℝ ∞ (deriv base.k) := hk.deriv' (n := ∞)
    have hη : ContDiff ℝ ∞ (η base n) := (hk.mul hd).neg.div_const n
    have hξ : ContDiff ℝ ∞ (ξ base 2) := (hk.pow 2).sub contDiff_const
    simp only [TransportPairs.OscillatesOn, d, ite_true, and_self]
    refine ⟨(contDiff_const.mul hη).contDiffOn, (contDiff_const.mul hξ).contDiffOn, fun l hl => ?_⟩
    obtain ⟨dx, dy⟩ := path.spin l hl
    rw [(dy.const_mul (-V)).deriv, (dx.const_mul V).deriv]
    change _ = -(↑(2 : ℕ) : ℝ) * n * _ ∧ _ = (↑(2 : ℕ) : ℝ) * n * _
    push_cast
    constructor <;> ring
  · simp only [TransportPairs.OscillatesOn, d, he, ite_false]
    exact ⟨contDiffOn_const, contDiffOn_const, fun l _ => by simp⟩

theorem analytic : d.AnalyticOn Set.univ := CubicExample.analytic regular form

theorem amplitude (l : ℝ) : d.modes.a 2 2 l ^ 2 + d.modes.b 2 2 l ^ 2 = 1 / 54 := by
  change (-V * η base n l)^2 + (V * ξ base 2 l)^2 = _
  rw [mul_pow, mul_pow, neg_sq, ← mul_add, add_comm, path.norm l (Set.mem_univ _),
    V, div_pow, square]
  norm_num

theorem turn : deriv d.k 0 = 0 := by
  have hs := (form.2.2.2.2 0 (Set.mem_univ _)).2.1
  rw [show d.σ 0 = 0 by simp [d, base, conic, S]] at hs
  have hk := (regular.positive 0 (Set.mem_univ _)).ne'
  have hn := negative.ne
  field_simp at hs
  simpa only [zero_mul] using hs.symm

theorem cosine_zero : d.modes.a 2 2 0 = 0 := by
  change -V * η d n 0 = 0
  simp [η, turn]

/-- At the turn η' = 2nξ is nonzero. Since η = -k k'/n, the second
derivative of k cannot vanish there. -/
theorem acceleration : iteratedDeriv 2 d.k 0 ≠ 0 := by
  have hξ : ξ base 2 0 ≠ 0 := by
    have he := path.norm 0 (Set.mem_univ _)
    have hy : η base n 0 = 0 := by change η d n 0 = 0; simp [η, turn]
    intro hx
    norm_num [hy, hx] at he
  have hk := contDiffOn_univ.mp regular.curvature
  have hd : ContDiff ℝ ∞ (deriv d.k) := hk.deriv' (n := ∞)
  have he : HasDerivAt (η d n) (2 * n * ξ base 2 0) 0 :=
    (path.spin 0 (Set.mem_univ _)).2
  have h₁ := (hk.differentiable (by simp) 0).hasDerivAt
  have h₂ := (hd.differentiable (by simp) 0).hasDerivAt
  have h := ((h₁.mul h₂).neg.div_const n).unique he
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  intro hz
  rw [hz, turn] at h
  exact mul_ne_zero (mul_ne_zero two_ne_zero negative.ne) hξ (by simpa using h.symm)

/-- Membership of the square holds for the actual arclength clock at
every center, with signed frequency handled by the transport law. -/
theorem square_mem (s : ℝ) : taylorAt d.k s ^ 2 ∈ d.clockField s := by
  have hk := (contDiffOn_univ.mp regular.curvature).contDiffAt (x := s)
  have ht : TransportPairs.slot 2 2 := by unfold TransportPairs.slot; decide
  have hm := (modes_mem regular compatible (Set.mem_univ s) (by decide : 2 ≤ 4) ht).2
  have hb : (fun l => d.k l ^ 2) = fun l => 2 + V⁻¹ * d.modes.b 2 2 l := by
    funext l
    change d.k l ^ 2 = 2 + V⁻¹ * (V * (d.k l ^ 2 - 2))
    have hv : V ≠ 0 := div_ne_zero negative.ne (by norm_num)
    rw [inv_mul_cancel_left₀ hv, add_sub_cancel]
  have hs := (contDiffOn_univ.mp (regular.modes 2 2 (by decide) ht).2.1).contDiffAt (x := s)
  rw [← taylor_pow hk, hb, taylor_add contDiffAt_const (contDiffAt_const.mul hs),
    taylor_const, taylor_const_mul]
  exact add_mem (C_mem _ _) (mul_mem (C_mem _ _) hm)

theorem algebraic (s : ℝ) : IsAlgebraic (d.clockField s) (taylorAt d.k s) :=
  IsAlgebraic.of_pow (by decide : 0 < 2) (algebraic_of_mem (square_mem s))

end
end QS.ClockTurnExample
