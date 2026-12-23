module

public import QS.Lib.ConicOrbit
public import QS.Lib.QuarticRigidityTables
import QS.Lib.PressureRowModelVars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A chart for all three conics. Differentiate just k, 1/k and z = -Dk/ω.
The other coordinates, including both wave amplitudes, are constant.
Slots 2 and 3 are ω and 1/ω at every speed. -/

@[expose] public section

namespace QS.Conic

open QS.Cert Quartic.Tables PressureInput
open scoped ContDiff

noncomputable section

inductive Speed
  | full | half | third

def Speed.num : Speed → ℕ
  | .full => 1
  | .half => 2
  | .third => 4

def Speed.den : Speed → ℕ
  | .third => 3
  | _ => 1

def Speed.ratio (s : Speed) : ℝ := s.num / (s.den : ℝ)

/-- The hypotheses used up to and including degree four. -/
structure Arc (d : PressureData) (J : Set ℝ) (s : Speed) (A w l₀ U V : ℝ) : Prop where
  regular : d.RegularOn J
  conic : d.HasConicTypeOn J s.ratio A w l₀
  wave : d.HasLowerWaveOn J s.ratio A w U V

def z (d : PressureData) (w l : ℝ) := -(deriv d.k l) / w

def vars (d : PressureData) (A w U V : ℝ) (i : ℕ) (l : ℝ) :=
  if i = 0 then d.k l else if i = 1 then (d.k l)⁻¹ else if i = 6 then z d w l
  else if i < 12 then
    match i with
    | 2 => w
    | 3 => w⁻¹
    | 4 => d.profiles.I₂
    | 5 => A
    | 7 => U
    | 8 => V
    | 9 => d.profiles.n⁻¹
    | 10 => d.profiles.n
    | _ => 0
  else value d.profiles i

def rates : List (ℕ × CPoly) :=
  [(0, [(-1, 256 ^ 2 + 256 ^ 6)]),
   (1, [(1, 256 ^ 1 + 256 ^ 1 + 256 ^ 2 + 256 ^ 6)]),
   (6, [(1, 256 ^ 0 + 256 ^ 2), (-1, 256 ^ 1 + 256 ^ 1 + 256 ^ 1 + 256 ^ 2)])]

def consts : List ℕ := [2, 3, 4, 5] ++ (List.range 57).map (7 + ·)

def sig : CPoly := [(-1, 256 ^ 1 + 256 ^ 6)]

/-- Omit the Aω term at full speed. A literal zero term can survive
the sparse polynomial operations and prevent the final zero check. -/
def tau (s : Speed) : OTab :=
  cstO s.den ((-(s.den : ℤ), 256 ^ 1 + 256 ^ 1 + 256 ^ 2) :: (s.den, 256 ^ 4) ::
    if s.den = s.num then [] else [((s.den : ℤ) - s.num, 256 ^ 2 + 256 ^ 5)])

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A w l₀ U V : ℝ}

theorem eta_eq (d : PressureData) (w l : ℝ) : η d w l = d.k l * z d w l := by
  unfold η z
  ring

theorem relation (h : Arc d J s A w l₀ U V) {l : ℝ} (hl : l ∈ J) :
    z d w l ^ 2 + d.k l ^ 2 + (d.k l)⁻¹ ^ 2 = 2 * A := by
  have hs := (orbit h.regular h.conic).sq hl
  rw [eta_eq, mul_pow, PressureData.kSq] at hs
  have hk := (h.regular.positive l hl).ne'
  field_simp
  linear_combination hs

theorem z_smooth (h : Arc d J s A w l₀ U V) : ContDiffOn ℝ ∞ (z d w) J :=
  (PressureRowModel.contDiffOn_iterate_deriv h.regular.isOpen h.regular.curvature 1).neg.div_const w

theorem dk (d : PressureData) {w : ℝ} (hw : w ≠ 0) (l : ℝ) :
    deriv d.k l = -(w * z d w l) := by
  unfold z
  field_simp

theorem dz (h : Arc d J s A w l₀ U V) {l : ℝ} (hl : l ∈ J) :
    deriv (z d w) l = w * (d.k l - (d.k l)⁻¹ ^ 3) := by
  have hk := ((h.regular.curvature.differentiableOn (by simp)) l hl).differentiableAt
    (h.regular.isOpen.mem_nhds hl)
  have hz := (((z_smooth h).differentiableOn (by simp)) l hl).differentiableAt
    (h.regular.isOpen.mem_nhds hl)
  have he := ((orbit h.regular h.conic).spin l hl).2
  rw [show η d w = fun l => d.k l * z d w l from funext (eta_eq d w)] at he
  have hder := (hk.hasDerivAt.mul hz.hasDerivAt).unique he
  rw [dk d h.conic.2.2.1, ξ, PressureData.kSq] at hder
  have hp := (h.regular.positive l hl).ne'
  apply mul_left_cancel₀ hp
  calc
    _ = 2 * w * (d.k l ^ 2 - A) + w * z d w l ^ 2 := by linear_combination hder
    _ = d.k l * (w * (d.k l ^ 2 - (d.k l)⁻¹ ^ 2) / d.k l) := by
      rw [mul_div_cancel₀ _ hp]
      linear_combination w * relation h hl
    _ = _ := by field_simp

theorem env (h : Arc d J s A w l₀ U V) : Env (vars d A w U V) J rates consts where
  isOpen := h.regular.isOpen
  smooth := by
    intro i
    by_cases hi : i = 0
    · subst i; exact h.regular.curvature
    by_cases hj : i = 1
    · subst i; exact h.regular.curvature.inv fun l hl => (h.regular.positive l hl).ne'
    by_cases hz : i = 6
    · subst i; exact z_smooth h
    unfold vars
    simp only [hi, hj, hz, ite_false]
    exact contDiffOn_const
  rates := by
    intro c hc l hl
    have h0 : vars d A w U V 0 l = d.k l := rfl
    have h1 : vars d A w U V 1 l = (d.k l)⁻¹ := rfl
    have h2 : vars d A w U V 2 l = w := rfl
    have h6 : vars d A w U V 6 l = z d w l := rfl
    simp only [rates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 2) 6 (by decide),
        mono_unit, h2, h6, Int.cast_neg, Int.cast_one, neg_one_mul, add_zero]
      exact dk d h.conic.2.2.1 l
    · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 2) 6 (by decide),
        mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide), mono_add_unit _ (256 ^ 1) 1 (by decide),
        mono_unit, h1, h2, h6, Int.cast_one, one_mul, add_zero]
      have hk := ((h.regular.curvature.differentiableOn (by simp)) l hl).differentiableAt
        (h.regular.isOpen.mem_nhds hl)
      change deriv (d.k)⁻¹ l = _
      rw [(hk.hasDerivAt.inv (h.regular.positive l hl).ne').deriv, dk d h.conic.2.2.1]
      simp only [div_eq_mul_inv, ← inv_pow]
      ring
    · simp only [val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 0) 2 (by decide),
        mono_add_unit _ (256 ^ 1 + 256 ^ 1 + 256 ^ 1) 2 (by decide),
        mono_add_unit _ (256 ^ 1 + 256 ^ 1) 1 (by decide), mono_add_unit _ (256 ^ 1) 1 (by decide),
        mono_unit, h0, h1, h2, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul, add_zero]
      change deriv (z d w) l = _
      rw [dz h hl]
      ring
  consts := by
    intro i hi l hl
    simp only [consts, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hi
    have hle : 2 ≤ i ∧ i ≠ 6 := by
      rcases hi with (rfl | rfl | rfl | rfl) | ⟨j, _, rfl⟩ <;> omega
    unfold vars
    simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, hle.2, ite_false]
    exact deriv_const _ _
  guards := fun l hl => ⟨mul_inv_cancel₀ (h.regular.positive l hl).ne', mul_inv_cancel₀ h.conic.2.2.1⟩

theorem rep_sig (h : Arc d J s A w l₀ U V) (m : ℕ) :
    Rep (vars d A w U V) J m (Pressure.axial d.σ) (cO sig) := by
  apply rep_axial
  intro l hl
  simp only [val, sig, eval_cons, eval_nil, mono_add_unit _ (256 ^ 1) 6 (by decide), mono_unit,
    Nat.cast_one, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul, add_zero]
  change d.σ l = -((d.k l)⁻¹ * z d w l)
  rw [(h.conic.2.2.2.2 l hl).2.1, z]
  ring

theorem rep_tau (h : Arc d J s A w l₀ U V) (m : ℕ) :
    Rep (vars d A w U V) J m (Pressure.axial d.τ) (tau s) := by
  apply rep_axial
  intro l hl
  rw [(h.conic.2.2.2.2 l hl).2.2]
  split <;>
    simp only [val, eval_cons, eval_nil,
      mono_add_unit _ (256 ^ 1 + 256 ^ 1) 2 (by decide), mono_add_unit _ (256 ^ 1) 1 (by decide),
      mono_add_unit _ (256 ^ 2) 5 (by decide), mono_unit]
  all_goals
    cases s <;> norm_num [Speed.ratio, Speed.den, Speed.num, vars, PressureData.kSq,
      div_eq_mul_inv, ← inv_pow] at * <;> ring

end

end QS.Conic
