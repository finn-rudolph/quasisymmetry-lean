module

public import QS.Lib.ClockRationalProjectionCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Quadratic orbit, scalar chart. The slots are v, m, w, u, δ, c, i
where u=1/g and δ=u(1−2D). Here 4mw is u nI₂+4v+8vm.
The last two slots are c₁₂u² and nI₄u³. Homogenize with 36u³. -/

@[expose] public section

namespace QS.ClockCurve.Rational.Projection.Quad

open ActiveClock Packed Cert

noncomputable section

def W := collect [prod [const 4,v 1,v 2],sm (-4) (v 0),prod [const (-8),v 0,v 1]]

def pp := collect [
  prod [const (-24),minus (const 2) (v 3),Packed.plus (const 1) (v 3),minus (const 1) (v 0)],
  prod [Packed.plus (const (-45)) (sm (-9) (v 3)),minus (v 3) (v 4)],
  const (-212),sm 68 (v 3),sm (-8) (sq (v 3)),
  prod [const 72,Packed.plus (const 1) (v 3),W]]

def unitH := Packed.plus (sm 4 (v 1)) (const 1)
def unitJ := minus (v 0) (const 1)
def unitS := minus (sm 24 (v 0)) (const 7)
def unitA := collect [sm 4 (sq (v 0)),sm (-5) (v 0),sq (v 2),sm (-2) (v 2),const 2]
def unitB := minus (prod [const 4,v 0,unitA]) (sq (v 2))

def pivotM := neg (Packed.plus (times (v 0) unitA) (times (v 1) unitB))

def chart : Change where
  allowed := [2,3,4,5,16,17,18,19,20]
  den := sm 36 (raised (v 3) 3)
  deg := 16
  img
    | 2 | 3 => sm 36 (sq (v 3))
    | 4 => prod [const 36,sq (v 3),minus (const 1) (sm 2 (v 0))]
    | 5 => prod [const 36,raised (v 3) 3,unitH]
    | 16 => prod [const 36,v 3,v 5]
    | 17 => prod [const 36,sq (v 3),W]
    | 18 => sm 36 (v 6)
    | 19 => times (v 3) pp
    | 20 => prod [const 18,sq (v 3),Packed.plus (minus (v 3) (v 4)) (const 6)]
    | _ => const 0

def atScalars (V m w u δ c i : ℂ) : ℕ → ℂ
  | 0 => V
  | 1 => m
  | 2 => w
  | 3 => u
  | 4 => δ
  | 5 => c
  | 6 => i
  | _ => 0

structure Cols (x : ℕ → ℂ) : Prop where
  q2 : regular x (chart.apply Tables.Q2)
  q3 : regular x (chart.apply Tables.Q3)
  q4 : regular x (chart.apply Tables.Q4)
  c2 : regular x (chart.apply Tables.C2)
  c3 : regular x (chart.apply Tables.C3)
  m2 : regular x (chart.apply Tables.M2)
  m3 : regular x (chart.apply Tables.M3)
  m4 : regular x (chart.apply Tables.M4)

theorem cols {x y : ℕ → ℂ} {b : ℂ} (hm : chart.Models x y b)
    (h : Last y) : Cols x :=
  ⟨hm.zero h.q2,hm.zero h.q3,hm.zero h.q4,hm.zero h.c2,hm.zero h.c3,
    hm.zero h.m2,hm.zero h.m3,hm.zero h.m4⟩

structure Guards (x : ℕ → ℂ) : Prop where
  v : unitAt x (Packed.v 0)
  m : unitAt x (Packed.v 1)
  j : unitAt x unitJ
  h : unitAt x unitH
  u : unitAt x (Packed.v 3)
  s : unitAt x unitS

theorem guards {V m w u δ c i : ℂ} (hv : V ≠ 0) (hm : m ≠ 0)
    (hj : V-1 ≠ 0) (hh : 4*m+1 ≠ 0) (hu : u ≠ 0) (hs : 24*V-7 ≠ 0) :
    Guards (atScalars V m w u δ c i) := by
  refine ⟨unit_var hv,unit_var hm,?_,?_,unit_var hu,?_⟩
  all_goals
    intro _
    simp (disch := decide +kernel) only [unitJ,unitH,unitS,sm,minus,val_neg,val_plus,val_times,
      fun k => var (atScalars V m w u δ c i) k rfl,fun k => num (atScalars V m w u δ c i) k rfl]
    norm_num [atScalars,← sub_eq_add_neg]
  · exact hj
  · exact hh
  · exact hs

/-- Neither coefficient of v A + m B can vanish on the patch w ≠ 0. -/
theorem patch {x : ℕ → ℂ} (h : Guards x) (hw : unitAt x (v 2))
    (hf : regular x pivotM) : unitAt x unitA ∧ unitAt x unitB := by
  have he := hf (by decide +kernel)
  have he' : val x unitB = 4*x 0*val x unitA - x 2*x 2 := by
    simp (disch := decide +kernel) only [unitB,minus,prod,Packed.sq,val_neg,val_plus,val_times,
      fun k => var x k rfl,fun k => num x k rfl]
    norm_num
    ring
  simp (disch := decide +kernel) only [pivotM,val_neg,val_plus,val_times,
    fun k => var x k rfl,neg_eq_zero] at he
  have hv := h.v rfl
  have hm := h.m rfl
  have hw' := hw rfl
  rw [var _ _ rfl] at hv hm hw'
  have hb : val x unitB ≠ 0 := by
    intro h0
    rw [h0,mul_zero,add_zero] at he
    have ha := (mul_eq_zero.mp he).resolve_left hv
    rw [h0,ha,mul_zero,zero_sub,eq_comm,neg_eq_zero] at he'
    exact mul_ne_zero hw' hw' he'
  refine ⟨?_,fun _ => hb⟩
  intro _ ha
  rw [ha,mul_zero,zero_add] at he
  exact mul_ne_zero hm hb he

end
end QS.ClockCurve.Rational.Projection.Quad
