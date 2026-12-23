module

public import QS.Lib.ClockSquareSource
public import QS.Lib.ClockSquareCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two zero-spin pivots at a linear coefficient. They apply both
to the forced second mode and to potential complementary orders. -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site hiding scalar
open Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

variable [CharZero M] {h : Bool} {A B : ℂ} {s : Probe i n}

def pulse (a : p.Pair M) (i : ℕ) (n : ℤ) (k : ℕ) (A : M) :=
  if i = 3*a.e ∧ n = a.b ∧ k = 0 then 12*A else 0

omit [CharZero M] in
theorem read_cSource (c : Chart a) (hn : 2*n ≤ 3*a.b) (i k : ℕ) (U V : M) :
    entry (cSource c U V) i n k = -pulse a i n k U := by
  have hb := a.bp
  rw [cSource,entry_add,read_scale,read_scale,read_move,read_move,← map_one scalar]
  simp only [read_scalar,pulse]
  split_ifs <;> first | omega | ring

structure Linear (c : Chart a) (h : Bool) (s : Probe i n) : Prop where
  lead : Leading c s (rate h) 0
  H : s.P a.e a.b
  clock : 2*n ≤ 3*a.b
  x : Vanishes (c.y 4) i n

namespace Linear

def test (l : Linear c h s) (k : ℕ) (off : i ≠ a.e ∨ n ≠ a.b ∨ k ≠ 0) : ReadAt c i n k :=
  simple l.lead l.H (by
    have hh : entry (param c) i n k =
        if i = a.e ∧ n = a.b ∧ k = 0 then 1 else 0 := by
      rw [show param c = move c 1 1 1 by simp [param,move],read_move,← map_one scalar]
      simp only [read_scalar]
      split_ifs <;> first | omega | rfl
    rw [hh,ite_eq_right (by omega)]) (l.x k)

theorem speed (l : Linear c h s) (g : Data c ep h A B) (k : ℕ)
    (off : i ≠ a.e ∨ n ≠ a.b ∨ k ≠ 0) :
    (freq a (rate h) i n-3)*entry (c.y 5) i n k + entry (c.y 5) i n (k+1) = 0 := by
  let R : M := rate h
  have hx : Var s k (c.y 5) (1-R) (entry (c.y 5) i n k) := ⟨l.lead.v,rfl⟩
  have hd : Var s k (c.y 6) 0 (freq a (rate h) i n*entry (c.y 5) i n k +
      entry (c.y 5) i n (k+1)) := by
    rw [show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm]
    exact ⟨l.lead.act l.lead.v,l.lead.read l.lead.v k⟩
  have hy : Var s k (c.y 12) 0 (entry (c.y 12) i n k) := ⟨l.lead.spin,rfl⟩
  have hv : Var s k (c.y 13) _ (entry (c.y 13) i n k) := ⟨l.lead.jet₁,rfl⟩
  have hw : Var s k (c.y 14) _ (entry (c.y 14) i n k) := ⟨l.lead.jet₂,rfl⟩
  have he := g.q (l.test k off)
  rw [Data.stress,Core.read_q hx hd hy.sq (hy.mul hv) (hy.mul hw) hv.sq] at he
  unfold Core.dq at he
  linear_combination he/2

theorem spin (l : Linear c h s) (g : Data c ep h A B) (k : ℕ)
    (off : i ≠ a.e ∨ n ≠ a.b ∨ k ≠ 0) :
    -6*(entry (c.y 14) i n k + if h then 0 else entry (c.y 13) i n k) =
      pulse a i n k (incl a A) := by
  have hx : Var s k (c.y 5) _ (entry (c.y 5) i n k) := ⟨l.lead.v,rfl⟩
  have hd : Var s k (c.y 6) 0 (entry (c.y 6) i n k) := by
    rw [show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm]
    exact ⟨l.lead.act l.lead.v,rfl⟩
  have hy : Var s k (c.y 12) 0 (entry (c.y 12) i n k) := ⟨l.lead.spin,rfl⟩
  have hv : Var s k (c.y 13) _ (entry (c.y 13) i n k) := ⟨l.lead.jet₁,rfl⟩
  have hw : Var s k (c.y 14) _ (entry (c.y 14) i n k) := ⟨l.lead.jet₂,rfl⟩
  have he := g.cRow (l.test k off)
  rw [Data.curl,Core.read_c hx hd hy hv hw,read_cSource c l.clock] at he
  have hh := g.givenAt.chi
  rw [g.limit,g.spin,map_zero] at hh
  unfold Core.dc at he
  cases h <;> simp only [rate,Bool.false_eq_true,↓reduceIte] at hh he ⊢ <;>
    linear_combination he - 54*entry (c.y 12) i n k*hh

theorem jets (l : Linear c h s) (k : ℕ) :
    entry (c.y 13) i n k = (freq a (rate h) i n-rate h)*entry (c.y 12) i n k +
      entry (c.y 12) i n (k+1) ∧
    entry (c.y 14) i n k = (freq a (rate h) i n-rate h)*entry (c.y 13) i n k +
      entry (c.y 13) i n (k+1) := by
  constructor
  · rw [show c.y 13 = _ from c.equations.spin 0 (by decide),l.lead.spin_read l.lead.spin,
      zero_mul,add_zero]
  rw [show c.y 14 = _ from c.equations.spin 1 (by decide),l.lead.spin_read l.lead.jet₁,
    mul_zero,zero_mul,add_zero]

end Linear

end
end QS.ClockExclusion.ClockSquare
