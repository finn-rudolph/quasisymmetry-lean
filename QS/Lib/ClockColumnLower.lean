module

public import QS.Lib.ClockColumnTop
public import QS.Lib.IndependentClockExclusionTests
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Forced Q,C,M at general speed. Apply the same indicial matrix
as in the subunit support proof. The two-row test does not use a
highest derivative of the spin. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Support.Core PressurePlace PressurePlace.Face Corner

noncomputable section

variable {M : Type} [Field M] {z : Base M} {d : Axis} {y : ℕ → M} {w : M}

structure Three (z : Base M) (d : Axis) (u v w : M) : Prop where
  q : qu (z.T^2) (d.speed z.R)*u + z.T*qv z.R (d.speed z.R)*v +
    w*(z.source d).q = 0
  curl : z.T*cu z.R (z.T^2) (d.speed z.R)*u + cv z.R (z.T^2) (d.speed z.R)*v +
    w*(z.source d).c = 0
  m : mu z.R (z.T^2) (d.speed z.R) z.r*u + z.T*mv z.R (z.T^2) (d.speed z.R) z.r*v +
    w*(z.source d).m = 0

theorem Top.three [CharZero M] (h : Top z d y w) (hz : Valid z) (hx : z.x d = 0) :
    Three z d (y 5) (y 12) w := by
  have h₀ : y 4 = 0 := by rw [h.tilt,hx,zero_mul]
  constructor
  · have hh := h.eq.q
    simp only [Base.variation,Taylor.q,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
      Taylor.r,Taylor.R,Station.g,Station.R,Station.T,Station.B,Edge.sum,Edge.prod,Formula.val,
      val_power,Base.sample,h.du,h.a,h.v,h₀] at hh
    push_cast at hh
    unfold qu qv
    linear_combination hh
  · have hh := h.eq.curl
    simp only [Base.variation,Taylor.curl,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
      Taylor.r,Taylor.R,Station.g,Station.R,Station.T,Station.B,Station.e,Edge.sum,Edge.prod,
      Formula.val,val_power,Base.sample,h.du,h.a,h.v,h₀,hz.chi] at hh
    push_cast at hh
    unfold cu cv
    linear_combination hh
  have hh := h.eq.m
  simp only [Base.variation,Taylor.m,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
    Taylor.r,Taylor.R,Station.chi,Station.g,Station.R,Station.T,Station.B,Station.e,Station.q₀,
    Edge.sum,Edge.prod,Formula.val,val_power,Base.sample,h.du,h.a,h.v,h₀,hz.chi] at hh
  push_cast at hh
  unfold mu mv Base.r
  linear_combination hh

/-- At zero spin, no bound on y 12, 13 or 14 is needed. -/
theorem Equation.two (h : Equation z .first y w) (ht : z.T = 0)
    (hx : y 4 = z.x .first * w) (hu : y 6 = Axis.first.speed z.R * y 5) :
    (4*z.R-8)*y 5 + w*(-2*(z.R-2)) = 0 ∧
    (-72*z.R-18*z.r+84)*y 5 + w*(3*(4*z.E*z.R-12*z.E+16*z.R+3*z.r-28)) = 0 := by
  have h₀ : y 4 = 0 := by rw [hx,show z.x .first = 0 by rfl,zero_mul]
  constructor
  · have hh := h.q
    simp only [Base.variation,Taylor.q,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
      Taylor.r,Taylor.R,Station.g,Station.R,Station.T,Station.B,Edge.sum,Edge.prod,Formula.val,
      val_power,Base.sample,hu,h₀,Base.source,Base.seed,Axis.speed,ht] at hh
    push_cast at hh
    linear_combination hh
  have hh := h.m
  simp only [Base.variation,Taylor.m,Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,
    Taylor.r,Taylor.R,Station.chi,Station.g,Station.R,Station.T,Station.B,Station.e,Station.q₀,
    Edge.sum,Edge.prod,Formula.val,val_power,Base.sample,hu,h₀,Base.source,Base.seed,Axis.speed,
    Base.fixM,ht,Base.r] at hh
  push_cast at hh
  unfold Base.r
  linear_combination hh

variable [CharZero M] {L : M} {δ : ℕ → ℕ → M}

theorem Logs.zero_first (h : Logs z .first L δ) (hl : L ≠ 0) (ht : z.T = 0)
    (half : Bool) (hr : z.R = if half then 1/2 else 1) : zeroFirst half := by
  refine ⟨M,‹Field M›,‹CharZero M›,?_⟩
  have he := h.valid.chi
  cases half <;> simp only [Bool.false_eq_true,↓reduceIte] at hr ⊢ <;>
    apply h.speed_only hl <;> intro y w h' hx hu <;>
    obtain ⟨hq,hm⟩ := h'.two ht hx hu <;>
    rw [hr] at hq <;> rw [he,hr,ht] at hm <;>
    constructor <;> simp only [Col.equation]
  · linear_combination hq/3
  · ring
  · linear_combination hm/12 - (3*z.r/8)*hq
  · ring
  · linear_combination hq/3
  · ring
  · linear_combination hm/12 - (z.r/4)*hq
  ring

end
end QS.ClockExclusion.Column
