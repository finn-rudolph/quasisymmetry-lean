module

public import QS.Lib.ClockLinearExample
public import QS.Proofs.QuarticExampleGeometry
public import QS.Defs.IndependentClock
import QS.Proofs.IndependentClockDimensionClock
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The signed conic for the two first-pair examples. The angular speed of
the geometric orbit is -n. Interchanging its coordinates produces
the required oscillator of speed n for both transported pairs. -/

@[expose] public section

namespace QS.ClockLinearExample

open Quartic
open QuarticExample (conic K S K_pos conic_form conic_regular conic_moves conic_riccati conic_Gc)
open scoped ContDiff

noncomputable section

def A (b : Bool) := Real.sqrt (radiusSq b : ℝ)
def n (b : Bool) := Real.sqrt (56 / (243 * A b))
def w (b : Bool) := -(n b)/2
def V (b : Bool) := (linear (radiusSq b) : ℝ) * n b
def W (b : Bool) := (cubic b : ℝ) * n b

variable (b : Bool)

theorem radius_large : (1 : ℝ) < radiusSq b := by
  exact_mod_cast (show (1 : ℚ) < radiusSq b by cases b <;> decide +kernel)

theorem square : A b ^ 2 = (radiusSq b : ℝ) :=
  Real.sq_sqrt (by linarith [radius_large b])

theorem large : 1 < A b := by
  nlinarith [square b, radius_large b, show 0 ≤ A b from Real.sqrt_nonneg _]

theorem pos : 0 < n b := by
  have ha : 0 < A b := by linarith [large b]
  unfold n
  positivity

theorem w_ne : w b ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pos b).ne') two_ne_zero

theorem n_sq : n b ^ 2 = 56 / (243 * A b) := by
  have ha : 0 < A b := by linarith [large b]
  exact Real.sq_sqrt (by positivity)

theorem n_fourth : n b ^ 4 = (fourthPower (radiusSq b) : ℝ) := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, n_sq, fourthPower]
  push_cast
  rw [← square]
  ring

theorem A_eq : A b = (alpha (radiusSq b) : ℝ) * n b ^ 2 := by
  have ha : 0 < A b := by linarith [large b]
  rw [n_sq, alpha]
  push_cast
  rw [← square]
  field_simp

theorem V_pos : 0 < V b := by
  apply mul_pos _ (pos b)
  exact_mod_cast (show 0 < linear (radiusSq b) by cases b <;> decide +kernel)

theorem W_ne : W true ≠ 0 :=
  mul_ne_zero (Rat.cast_ne_zero.mpr (by decide +kernel)) (pos true).ne'

def profile : PressureProfiles where
  b i j := strength (radiusSq b) i j
  g := 1 / n b
  n := n b
  I₂ := 3/2 * A b * n b
  I₄ := (current (radiusSq b) : ℝ) * A b * n b
  I₆ := 0
  j₂ := 0
  j₄ := 0
  pp := slope (radiusSq b)
  pp2 := 0
  pp4 := 0

/-- Auxiliary data with the same k and σ. Use only its conic chart.
Two unused constant coordinates store the multipliers V and W. -/
def base : PressureData :=
  conic { profile b with n := -n b, I₆ := V b, pp4 := W b } 2 (A b) (w b)

def multiplier (j : ℕ) := if j = 1 then V b else if j = 3 then W b else 0

/-- Actual data have positive n and the signed ratio n/w = -2. -/
def exampleData : PressureData :=
  { conic (profile b) (-2) (A b) (w b) with modes := {
    a := fun j m => if m = 1 then fun l => multiplier b j * η (base b) (w b) l else 0
    b := fun j m => if m = 1 then fun l => multiplier b j * ξ (base b) (A b) l else 0 } }

theorem base_regular : (base b).RegularOn Set.univ :=
  conic_regular (large b) (neg_ne_zero.mpr (pos b).ne') _ _

theorem form : (base b).HasConicOn Set.univ 2 (A b) (w b) 0 :=
  conic_form (.inr rfl) (large b) (w_ne b) (by change -n b = 2 * w b; unfold w; ring)

theorem path : Orbit (base b) Set.univ (A b) (w b) := orbit (base_regular b) (form b)

theorem ratio : (profile b).n = -2 * w b := by
  change n b = -2 * w b
  unfold w
  ring

theorem riccati : (exampleData b).RiccatiOn Set.univ :=
  conic_riccati (large b) (ratio b)

theorem moving : (exampleData b).MovesOn Set.univ :=
  conic_moves (large b) (w_ne b) (profile b) (-2)

theorem gc_pos (l : ℝ) : 0 < (exampleData b).Gc l := by
  change 0 < (conic (profile b) (-2) (A b) (w b)).Gc l
  rw [conic_Gc (large b) (ratio b)]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero (by norm_num)) (by nlinarith [large b]))
    (sq_pos_of_ne_zero (w_ne b))

theorem analytic : (exampleData b).AnalyticOn Set.univ := by
  have hK : ContDiff ℝ ω (K (A b) (w b)) := by unfold K; fun_prop
  have hS : ContDiff ℝ ω (S (A b) (w b)) := by unfold S; fun_prop
  have hn (l : ℝ) := (K_pos (large b) (w b) l).ne'
  have hτ : ContDiff ℝ ω (exampleData b).τ :=
    contDiff_const.sub (contDiff_const.div hK hn)
  exact ⟨fun l _ => (hK.sqrt hn).contDiffAt.analyticAt, fun l _ => hτ.contDiffAt.analyticAt,
    fun l _ => (hS.neg.div hK hn).contDiffAt.analyticAt⟩

theorem regular : (exampleData b).RegularOn Set.univ := by
  have h := conic_regular (r := profile b) (large b) (pos b).ne' (-2) (w b)
  refine ⟨h.isOpen, h.transverse, h.positive, h.curvature, h.torsion, h.tilt, ?_⟩
  intro j m _ _
  by_cases hm : m = 1
  · subst m
    have hk := contDiffOn_univ.mp (base_regular b).curvature
    have hd : ContDiff ℝ ∞ (deriv (base b).k) := hk.deriv' (n := ∞)
    have hη : ContDiff ℝ ∞ (η (base b) (w b)) := (hk.mul hd).neg.div_const _
    have hξ : ContDiff ℝ ∞ (ξ (base b) (A b)) := (hk.pow 2).sub contDiff_const
    simp only [TransportPairs.OscillatesOn, exampleData, ite_true]
    refine ⟨(contDiff_const.mul hη).contDiffOn, (contDiff_const.mul hξ).contDiffOn,
      fun l hl => ?_⟩
    obtain ⟨dx, dy⟩ := (path b).spin l hl
    rw [(dy.const_mul (multiplier b j)).deriv, (dx.const_mul (multiplier b j)).deriv]
    simp only [conic, ratio, Nat.cast_one]
    constructor <;> ring
  · simp only [TransportPairs.OscillatesOn, exampleData, hm, ite_false]
    exact ⟨contDiffOn_const, contDiffOn_const, fun l _ => by simp⟩

theorem active (j : ℕ) (h : multiplier b j ≠ 0) (l : ℝ) :
    (exampleData b).modes.ActiveAt l j 1 := by
  change 0 < (multiplier b j * η (base b) (w b) l)^2 +
    (multiplier b j * ξ (base b) (A b) l)^2
  rw [mul_pow, mul_pow, ← mul_add, add_comm, (path b).norm l (Set.mem_univ _)]
  exact mul_pos (sq_pos_of_ne_zero h) (by nlinarith [large b])

theorem turn : (exampleData b).modes.a 1 1 0 = 0 := by
  have h := (path b).norm 0 (Set.mem_univ _)
  have he : ξ (base b) (A b) 0 = Real.sqrt (A b ^ 2 - 1) := by
    rw [ξ, ((form b).2.2.2.2 _ (Set.mem_univ _)).1]
    simp
  rw [he, Real.sq_sqrt (by nlinarith [large b])] at h
  have hz : η (base b) (w b) 0 = 0 := by nlinarith
  change multiplier b 1 * η (base b) (w b) 0 = 0
  rw [hz, mul_zero]

theorem speed : (exampleData b).profiles.g * (exampleData b).profiles.n = 1 :=
  one_div_mul_cancel (pos b).ne'

theorem reduced : IsReducedSpeed ((exampleData b).profiles.g * (exampleData b).profiles.n) 1 1 := by
  rw [speed]
  norm_num [IsReducedSpeed]

theorem compatible : (exampleData b).CompatibleOn Set.univ := by
  refine ⟨one_div_pos.mpr (pos b), ?_, .inr ⟨rfl, rfl, 1, 1, reduced b, ?_⟩⟩
  · exact Rat.cast_zero
  · exact fun _ m _ _ hm => (hm (one_dvd m)).elim

/-- In the lifted example k² sweeps across [1/2,1], which contains
4n². Both failed rows will be certified at this same point. -/
theorem sample_exists : ∃ l, (exampleData true).k l = 2 * n true := by
  have hr := square true
  norm_num [radiusSq] at hr
  have hlarge := large true
  have ha : 5/4 < A true ∧ A true < 3/2 := by constructor <;> nlinarith
  have hden : 0 < 243 * A true := by linarith
  have hn : 1/8 < n true ^ 2 ∧ n true ^ 2 < 1/4 := by
    rw [n_sq, lt_div_iff₀ hden, div_lt_iff₀ hden]
    constructor <;> linarith
  have hs := Real.sq_sqrt (show 0 ≤ A true ^ 2 - 1 by nlinarith)
  have ht := Real.sqrt_nonneg (A true ^ 2 - 1)
  have hm : A true - Real.sqrt (A true ^ 2 - 1) ≤ 1/2 := by nlinarith
  have hc : Continuous (K (A true) (w true)) := by unfold K; fun_prop
  have he : (2 * n true)^2 ∈ Set.Icc (K (A true) (w true) (Real.pi / (2 * w true)))
      (K (A true) (w true) 0) := by
    rw [K, K, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (w_ne true)), Real.cos_pi,
      mul_zero, Real.cos_zero]
    constructor <;> nlinarith
  obtain ⟨l,hl⟩ := intermediate_value_univ _ _ hc he
  refine ⟨l, ?_⟩
  change Real.sqrt (K (A true) (w true) l) = _
  rw [hl, Real.sqrt_sq (mul_pos two_pos (pos true)).le]

open ActiveClock IndependentClock Pressure IntermediateField

/-- The first cosine gives k² = A + b₁₁/V. This identity recovers the
square from the clock at every center, even when the sine vanishes. -/
theorem square_mem (s : ℝ) :
    taylorAt (exampleData b).k s ^ 2 ∈ (exampleData b).clockField s := by
  let d := exampleData b
  have hk := (contDiffOn_univ.mp (regular b).curvature).contDiffAt (x := s)
  have hm := (modes_mem (regular b) (compatible b) (Set.mem_univ s)
    (j := 1) (m := 1) (by decide) (by unfold TransportPairs.slot; decide)).2
  have hb : (fun l => d.k l ^ 2) = fun l => A b + (V b)⁻¹ * d.modes.b 1 1 l := by
    funext l
    change d.k l ^ 2 = A b + (V b)⁻¹ * (V b * (d.k l ^ 2 - A b))
    rw [inv_mul_cancel_left₀ (V_pos b).ne', add_sub_cancel]
  have hs := (contDiffOn_univ.mp
    ((regular b).modes 1 1 (by decide) (by unfold TransportPairs.slot; decide)).2.1).contDiffAt
    (x := s)
  rw [← taylor_pow hk, hb, taylor_add contDiffAt_const (contDiffAt_const.mul hs),
    taylor_const, taylor_const_mul]
  exact add_mem (C_mem _ _) (mul_mem (C_mem _ _) hm)

theorem clocks (s : ℝ) :
    IsAlgebraic ((exampleData b).pairClockField s) (taylorAt (exampleData b).k s) ∧
    IsAlgebraic ((exampleData b).clockField s) (taylorAt (exampleData b).k s) := by
  have he := common_power (compatible b).1 (reduced b) s
  rw [show (1 : ℤ).natAbs = 1 by rfl, pow_one, pow_one] at he
  have hu := IsAlgebraic.of_pow (by decide : 0 < 2) (algebraic_of_mem (square_mem b s))
  refine ⟨?_, hu⟩
  rw [PressureData.pairClockField, he]
  exact hu

end
end QS.ClockLinearExample
