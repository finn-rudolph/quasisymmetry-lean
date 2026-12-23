module

public import QS.Lib.ClockColumnBorder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Join the homogeneous, direct and tilt contributions. These are
the untruncated log derivative equations on the original chart. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (entry)
open Cert RowLift PressurePlace Corner

noncomputable section

variable {M : Type} [Field M]

structure Equation (z : Base M) (d : Axis) (δ : ℕ → M) (w : M) : Prop where
  q : (z.variation δ).q + w * (z.source d).q = 0
  curl : (z.variation δ).c + w * (z.source d).c = 0
  m : (z.variation δ).m + w * (z.source d).m = 0
  n : z.R = 1 → (z.variation δ).n + w * (z.source d).n = 0

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {a : p.Pair M} {c : Chart a} {A B P Q : M}

variable [CharZero M]

private theorem compare (g : Given c ep) (d : Axis) (k w : ℕ) {l b : ℤ} {q : CPoly}
    (hb : 1 ≤ b) (hs : Harmonic.Support l b q) (he : slice c l q = 0)
    {v x y t : M}
    (hv : entry (eval (Harmonic.inputs c.y) (Fibre.face l q)) (d.deg*a.e) a.b k =
      rate a ^ (w:ℤ) * v)
    (hx : eval (rawValue c) (d.choose l q) = rate a ^ w * t * x)
    (hy : extra c d k l q = rate a ^ w * t * y * pulse M k) :
    v + (t * pulse M k) * (x+y) = 0 := by
  have hh := g.row_one hb hs (d.deg*a.e) k
  dsimp only at hh
  unfold slice at he
  unfold extra slice at hy
  rw [zpow_natCast] at hv
  rw [he,read_zero,hv,d.filter hs a.ep,hx,add_assoc (_ * v),hy] at hh
  apply mul_left_cancel₀ (pow_ne_zero w (rate_ne a))
  unfold pulse at hh ⊢
  split_ifs at hh ⊢ <;> linear_combination -hh

theorem Modes.equation (h : Modes c A B P Q) (g : Given c ep) (d : Axis)
    (hf : d = .free → (point a ep).R = 1) (k : ℕ) :
    Equation (point a ep) d (delta c (d.deg*a.e) k) (amp a d A P * pulse M k) := by
  have hs := h.sources g d hf
  have hc := c.equations
  rw [← c.tick] at hc
  have hr : Taylor.R.val (Square.insert ((point a ep).sample (delta c (d.deg*a.e) k))) =
      PowerSeries.C (incl a ep.speed) := by
    simp [Taylor.R,Station.R,Formula.val,Square.insert,Base.sample,point]
  constructor
  · have hh := compare g d k 2 (by decide : (1:ℤ) ≤ 2) Harmonic.q_support hc.q
      (variation g (d.pos a.ep) k hr Station.q_check Taylor.check_q) hs.q
      (y := 0) (by rw [no_extra _ _ _ Harmonic.q_support,mul_zero,zero_mul])
    rw [add_zero] at hh
    exact hh
  · have hh := compare g d k 2 (by decide : (1:ℤ) ≤ 2) Harmonic.c_support hc.c
      (variation g (d.pos a.ep) k hr Station.c_check Taylor.check_c) hs.curl
      (y := 0) (by rw [no_extra _ _ _ Harmonic.c_support,mul_zero,zero_mul])
    rw [add_zero] at hh
    exact hh
  · exact compare g d k 2 le_rfl Harmonic.m_support hc.m
      (variation g (d.pos a.ep) k hr Station.m_check Taylor.check_m) hs.m (h.border_m g d k)
  intro hR
  have hr' : (Formula.c 1).val (Square.insert ((point a ep).sample (delta c (d.deg*a.e) k))) =
      PowerSeries.C (incl a ep.speed) := by
    change incl a ep.speed = 1 at hR
    rw [Formula.val,Int.cast_one,hR,map_one]
  exact compare g d k 3 le_rfl Harmonic.n_support hc.n
    (variation g (d.pos a.ep) k hr' Station.n_check Taylor.check_n) (hs.n hR)
    (h.border_n g d k hR)

end
end QS.ClockExclusion.Column
