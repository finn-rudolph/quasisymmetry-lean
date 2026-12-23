module

public import QS.Lib.ActiveClockFieldProjective
public import QS.Lib.ActiveClockFieldPolarSound
public import QS.Lib.ActiveClockFieldRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Solve the Q₂ row for 8D²Y by the nonzero pivot Y. The first
derivative of this solve gives the required third jet. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Packed RowLift Cert

noncomputable section

/-- Additional slots 40..43 hold P and three derivatives. The next
three hold H,U,V. -/
structure Frame {K : Type*} [Field K] (x : ℕ → K) (δ : Derivation ℤ K K) : Prop where
  model : Model x δ
  rows : Reduced x
  p : x 40 = P x
  p1 : δ (x 40) = x 41
  p2 : δ (x 41) = x 42
  p3 : δ (x 42) = x 43
  h : x 44 = H x
  u : x 45 = U x
  vel : x 46 = V x
  ne : x 12 ≠ 0

namespace Frame

def flow : List (ℕ × Packed) :=
  [(0, times (v 0) (v 40)), (1, neg (times (v 1) (v 40))), (4, raw rate_x),
   (12, v 13), (13, v 14), (19, raw rate_a), (20, raw rate_b),
   (21, raw rate_c), (22, raw rate_d),
   (40, v 41), (41, v 42), (42, v 43), (44, neg (times (sq (v 44)) (v 13)))]

def t0 := plus (v 4) (v 40)
def t1 := t0.diff flow consts
def t2 := t1.diff flow consts
def t3 := t2.diff flow consts

def plugs := [(5,t0), (6,t1), (7,t2), (8,t3)]
def q := (raw jet_Q2_0).substs plugs
def r := q.subst 14 (raw [])
def y2 := neg (times (v 44) r)
def y3 := y2.diff flow consts

theorem pivot : check q (plus r (prod [const 8, v 12, v 14])) = true := by
  decide +kernel

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} (f : Frame x δ)
include f

theorem rate : ∀ c ∈ flow, Gives x c.2 (δ (x c.1)) := by
  intro c hc
  simp only [flow, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Gives x _ (δ (x 0))
    rw [show δ (x 0) = x 0 * x 40 by rw [f.model.d_k, f.p, P]; ring]
    exact (var x 0).mul (var x 40)
  · change Gives x _ (δ (x 1))
    rw [show δ (x 1) = -(x 1 * x 40) by rw [f.model.d_ki, f.p, P]; ring]
    exact ((var x 1).mul (var x 40)).neg
  · intro _; exact (eval_rate_x x).trans f.model.d_x.symm
  · exact f.model.d_T0.symm ▸ var x 13
  · exact f.model.d_T1.symm ▸ var x 14
  · intro _; exact (eval_rate_a x).trans f.model.d_a.symm
  · intro _; exact (eval_rate_b x).trans f.model.d_b.symm
  · intro _; exact (eval_rate_c x).trans f.model.d_c.symm
  · intro _; exact (eval_rate_d x).trans f.model.d_d.symm
  · exact f.p1.symm ▸ var x 41
  · exact f.p2.symm ▸ var x 42
  · exact f.p3.symm ▸ var x 43
  · change Gives x _ (δ (x 44))
    rw [show δ (x 44) = -(x 44 ^ 2 * x 13) by rw [f.h, H_deriv f.model, V]]
    exact ((var x 44).square.mul (var x 13)).neg

theorem plugs_val : ∀ c ∈ plugs, Gives x c.2 (x c.1) := by
  have h₀ : Gives x t0 (x 5) := by
    have he : x 4 + x 40 = x 5 := by rw [f.p,P]; ring
    exact he ▸ (var x 4).add (var x 40)
  have h₁ : Gives x t1 (x 6) := by
    rw [← f.model.d_P0]; exact h₀.diff f.rate f.model.consts_ok
  have h₂ : Gives x t2 (x 7) := by
    rw [← f.model.d_P1]; exact h₁.diff f.rate f.model.consts_ok
  intro c hc
  simp only [plugs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact f.model.d_P2 ▸ h₂.diff f.rate f.model.consts_ok

theorem guard : x 44 * x 12 = 1 := by rw [f.h, H, inv_mul_cancel₀ f.ne]

theorem y2_val : Gives x y2 (8 * x 14) := by
  have hr : Gives x r (val x r) := fun _ => rfl
  have he := (substs_val (raw jet_Q2_0) f.plugs_val).checked
    (hr.add ((num x 8).mul ((var x 12).mul (var x 14)))) pivot
  change eval x jet_Q2_0 = _ at he
  rw [f.rows.q] at he
  push_cast at he
  have hh : -(x 44 * val x r) = 8 * x 14 := by
    linear_combination x 44 * he + 8*x 14 * f.guard
  rw [← hh]
  exact ((var x 44).mul hr).neg

theorem y3_val : Gives x y3 (8 * x 15) := by
  have he := f.y2_val.diff f.rate f.model.consts_ok
  rw [Derivation.leibniz, show δ 8 = 0 by simpa using δ.map_natCast 8,
    f.model.d_T2, smul_eq_mul, smul_zero, add_zero] at he
  exact he

end Frame

end

end QS.ActiveClock.Torsion
