module

public import QS.Lib.ClockColumnLower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two nonzero-spin speeds below one. A multiple of Q eliminates
r in the M row of both the homogeneous matrix and the source. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Support.Core Corner

noncomputable section

variable {M : Type} [Field M] {z : Base M} {d : Axis} {δ : ℕ → ℕ → M} {L : M}

def Base.short (z : Base M) (k q c m : M) : Col M :=
  ⟨q/3,c/24,m/12+(k-9/8)*z.r*(q/3),0⟩

def Base.left (z : Base M) (d : Axis) (k : M) :=
  let S := d.speed z.R
  z.short k (qu (z.T^2) S) (z.T*cu z.R (z.T^2) S) (mu z.R (z.T^2) S z.r)

def Base.right (z : Base M) (d : Axis) (k : M) :=
  let S := d.speed z.R
  z.short k (z.T*qv z.R S) (cv z.R (z.T^2) S) (z.T*mv z.R (z.T^2) S z.r)

def Base.forcing (z : Base M) (d : Axis) (k : M) :=
  z.short k (z.source d).q (z.source d).c (z.source d).m

variable [CharZero M]

theorem Logs.short (h : Logs z d L δ) (hl : L ≠ 0) (hx : z.x d = 0) (k : M) :
    Col.Response (z.left d k) (z.right d k) (z.forcing d k) := by
  apply h.respond hl
  intro y w ht
  have he := ht.three h.valid hx
  constructor <;> simp only [Col.equation,Base.left,Base.right,Base.forcing,Base.short]
  · linear_combination he.q/3
  · linear_combination he.curl/24
  · linear_combination he.m/12 + ((k-9/8)*z.r/3)*he.q
  ring

omit [CharZero M] in
private theorem fix (z : Base M) :
    z.fixM .first = -12/(2-z.R)*z.T^2*(2*z.R^2-7*z.R+3) := by
  rw [Base.fixM,Base.tilt]
  ring

theorem Logs.thirdsFirst (h : Logs z .first L δ) (hl : L ≠ 0)
    (hr : z.R = 2/3) (hg : z.T^2 = -1) : thirdsFirst z.T := by
  unfold Corner.thirdsFirst
  convert h.short hl rfl (9/32) using 1 <;>
    simp only [Base.left,Base.right,Base.forcing,Base.short,qu,qv,cu,cv,mu,mv,Axis.speed,
      Base.source,Base.seed,fix,h.valid.chi,hr,hg,Col.mk.injEq] <;>
    repeat' first | constructor | ring1

theorem Logs.thirdsSecond (h : Logs z .second L δ) (hl : L ≠ 0)
    (hr : z.R = 2/3) (hg : z.T^2 = -1) : thirdsSecond z.T := by
  unfold Corner.thirdsSecond
  convert h.short hl rfl (3/8) using 1 <;>
    simp only [Base.left,Base.right,Base.forcing,Base.short,qu,qv,cu,cv,mu,mv,Axis.speed,
      Base.source,Base.seed,Base.fixM,hr,hg,Col.mk.injEq] <;>
    repeat' first | constructor | ring1

theorem Logs.lastFirst (h : Logs z .first L δ) (hl : L ≠ 0)
    (hr : z.R = 7/16) (hg : z.T^2 = 1/32) : lastFirst z.T := by
  unfold Corner.lastFirst
  convert h.short hl rfl (81/200) using 1 <;>
    simp only [Base.left,Base.right,Base.forcing,Base.short,qu,qv,cu,cv,mu,mv,Axis.speed,
      Base.source,Base.seed,fix,h.valid.chi,hr,hg,Col.mk.injEq] <;>
    repeat' first | constructor | ring1

theorem Logs.lastSecond (h : Logs z .second L δ) (hl : L ≠ 0)
    (hr : z.R = 7/16) (hg : z.T^2 = 1/32) : lastSecond z.T := by
  unfold Corner.lastSecond
  convert h.short hl rfl (243/472) using 1 <;>
    simp only [Base.left,Base.right,Base.forcing,Base.short,qu,qv,cu,cv,mu,mv,Axis.speed,
      Base.source,Base.seed,Base.fixM,hr,hg,Col.mk.injEq] <;>
    repeat' first | constructor | ring1

end
end QS.ClockExclusion.Column
