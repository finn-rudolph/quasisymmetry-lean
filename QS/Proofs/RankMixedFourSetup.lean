module

public import QS.Proofs.RankMixedLowThreeOne
public import QS.Lib.RankRowsRing4
import Mathlib.Tactic.Ring

/-! `BinormalMixedRigidity`. Keep the hypotheses for the row reduction together. On the open set
we can impose the two derivative prescriptions as soon as the corresponding pivot
is reached, including when differentiating coefficients of the triangular solves. -/

@[expose] public section

namespace QS.RankMixed.Four

open QS.PressureRowModel QS.RankRows QS.RankDisk

noncomputable section

structure On (d : RankOne.Data) (J : Set ℝ) : Prop where
  reg : d.RegularOn J
  ric : d.RiccatiOn J
  hL : d.c.InL
  he : d.c.e ≠ 0
  h20 : ∀ l ∈ J, d.row 2 0 l = 0
  h30 : ∀ l ∈ J, d.row 3 0 l = 0

variable {d : RankOne.Data} {J : Set ℝ} (H : On d J)

theorem On.hh (H : On d J) : d.c.h = 1 := H.hL.1
theorem On.hb (H : On d J) : d.c.b = 0 := H.hL.2.1
theorem On.hj (H : On d J) : d.c.j = 0 := H.hL.2.2.1
theorem On.hd (H : On d J) : d.c.d₃ = 0 := H.hL.2.2.2.2 H.he


theorem On.common (H : On d J) : LFrame d J := ⟨H.reg, H.ric, H.hL, H.hd⟩

theorem On.prescribe (H : On d J) (n : ℕ) :
    gF d H.reg.isOpen (n + 1) = (δ H.reg.isOpen)^[n] (efd2 d H.reg.isOpen) :=
  gF_eq_iter H.reg H.ric H.hb H.hL H.he H.h20 n

include H

theorem On.unit (p : J) : d.K p * (d.K p)⁻¹ = 1 := mul_inv_cancel₀ (K_ne H.reg p)

theorem On.tau (p : J) : d.τ p = ev p (gy d H.reg.isOpen 0) + d.c.I := H.common.tau p

theorem On.tilt (p : J) :
    deriv d.s p = -1 - 2 * ev p (gy d H.reg.isOpen 0) * (d.K p)⁻¹ := H.common.tilt p

theorem On.df (p : J) : deriv (d.f 2) p = ev p (efd2 d H.reg.isOpen) := by
  rw [← ev_gF1 H.reg H.hb p, gF_eq_iter H.reg H.ric H.hb H.hL H.he H.h20 0]
  rfl

end

end QS.RankMixed.Four
