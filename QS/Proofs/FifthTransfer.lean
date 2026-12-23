module

public import QS.Data.FifthStencil
public import QS.Statements.ConicFifthSlots
import Mathlib.Tactic.Ring

/-! Apply the transposed linear step to the three tests of `ConicFifthSlots`.
The odd coefficient of C₅₃ has a minus sign here because the third test uses η while the signed
shifts use b = −η. -/

@[expose] public section

namespace QS.Fifth

open Pressure Pair

noncomputable section

variable {d : PressureData} {S : Set ℝ} {A ω : ℝ} {f : Forces}

theorem read_neg (p : Polynomial ℝ) (i : ℤ) :
    read (-p) i = -read p i := by
  by_cases h : 0 ≤ i <;> simp [Pair.read, h]

namespace Represents

variable (h : Represents d S ω (shape d 4) f) (hc : Clock d S A ω)

def slots : FifthSlots d S ω :=
  ⟨h.qExp hc, h.c2Exp hc, h.c3Exp hc⟩

theorem read2 (j : ℤ) :
    read (h.slots hc).c₅₂.p j = (1/6) *
      read (f.c A ω d.profiles.n (alpha d A ω) (eps d ω) 2).p (j-2) := by
  change read (((f.c A ω d.profiles.n (alpha d A ω) (eps d ω) 2).scale (1/6)).liftK.liftK).p j = _
  simp only [Pair.liftK, Pair.scale, read_X, read_const, show j-1-1=j-2 by ring]

theorem read3 (j : ℤ) :
    read (h.slots hc).c₅₃.q j = -(1/6) *
      read (f.c A ω d.profiles.n (alpha d A ω) (eps d ω) 3).q (j-3) := by
  change read (-(((f.c A ω d.profiles.n (alpha d A ω) (eps d ω) 3).scale (1/6)).liftK.liftK.liftK).q) j = _
  rw [read_neg]
  simp only [Pair.liftK, Pair.scale, read_X, read_const, show j-1-1-1=j-3 by ring, neg_mul]

theorem full (hn : d.profiles.n = ω) :
    (h.slots hc).H = Stencil.H f A ω d.profiles.I₂ ∧
    (h.slots hc).L A = Stencil.L f A ω d.profiles.I₂ := by
  have he : eps d ω = 0 := by rw [eps, hn, sub_self]
  have ha : alpha d A ω = d.profiles.I₂ := by rw [alpha, he, mul_zero, sub_zero]
  constructor
  · rw [← Stencil.transpose_H]
    change read (f.q A ω d.profiles.n (alpha d A ω) (eps d ω)).p 8 = _
    rw [ha, he, hn]
    rfl
  · rw [← Stencil.transpose_L]
    change read (f.q A ω d.profiles.n (alpha d A ω) (eps d ω)).p 10 -
      2 * ω * read (h.slots hc).c₅₂.p 10 + 4/3*A*ω*read (h.slots hc).c₅₂.p 11 +
      4*A*ω*read (h.slots hc).c₅₃.q 10 +
      8/3*(3*A^2+1)*ω*read (h.slots hc).c₅₂.p 12 = _
    rw [h.read2 hc 10, h.read2 hc 11, h.read3 hc 10, h.read2 hc 12, ha, he, hn]
    norm_num [Stencil.L_Q]
    ring

theorem half (hn : d.profiles.n = 2*ω) :
    (h.slots hc).B A = Stencil.B f A ω d.profiles.I₂ := by
  have he : eps d ω = ω := by rw [eps, hn]; ring
  have ha : alpha d A ω = d.profiles.I₂ - A*ω := by rw [alpha, he]
  rw [← Stencil.transpose_B]
  change read (h.slots hc).c₅₂.p 12 - (5*A^2+1)*read (h.slots hc).c₅₂.p 14 = _
  rw [h.read2 hc 12, h.read2 hc 14, ha, he, hn]
  norm_num [Stencil.B_c]
  ring

end Represents

end

end QS.Fifth
