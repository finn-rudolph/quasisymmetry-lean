module

public import QS.Proofs.TransverseEndBudget
public import QS.Proofs.TransverseEndFastProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A second speed defect DW + K/4 at a fast end. Differentiation raises an upper bound by one. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {z : Jet F} {s : Scale o z.K E} {J I : F}
variable {k c : ℚ} {Y X P T L : E}
variable {Z U : E} {p : ℤ}

def Jet.force (z : Jet F) := z.defA+z.defB/4

theorem Flow.forceRule (h : Flow z) :
    z.D z.rate = z.rate^2+z.force-z.defB/4 := by rw [h.dRate,Jet.force];ring

theorem Flow.forceR (h : Flow z) : z.D z.r = -(2*z.r*z.rate) := h.dr

theorem Flow.forceB (h : Flow z) : z.D z.defB = 8*z.rate*z.force := by
  rw [Jet.force,h.dDefB]
  ring

theorem Flow.forceUnit (h : Flow z) :
    z.r*z.rate^2-z.r*z.defB/4+1/4 = 0 := by
  rw [Jet.defB]
  linear_combination -h.unit/4

theorem Weight.raiseD (g : Weight z s J p x) (d : EndJet z s J 1 Y) :
    Weight z s J (p+2) (z.D x) := by
  obtain ⟨_,a⟩ := g.top
  exact ⟨d.closed _ g.mem,_,(d.diff g.mem a).change (by push_cast;ring)⟩

theorem Weight.raiseN (g : Weight z s J p x) (d : EndJet z s J 1 Y) (i : ℕ) :
    Weight z s J (p+2*i) (z.D^[i] x) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply',show p+2*((i+1:ℕ):ℤ)=p+2*i+2 by push_cast;ring]
    exact ih.raiseD d

theorem Weight.eq (g : Weight z s J p x) (h : x=y) : Weight z s J p y := h ▸ g

theorem Weight.take (g : Weight z s J p x) (r : s.Top x a A) (l : (p:ℚ)/2 < a) : A=0 := by
  obtain ⟨_,t⟩ := g.top
  exact r.unique (t.raise l)

namespace FastSpin
variable (f : FastSpin z s J X Y T A B 0 Z)
include f

theorem wC (u : ℝ) : Weight z s J 0 (algebraMap ℝ F u) :=
  ⟨(z.curve J).algebraMap_mem _,_,(s.const u).change (by norm_num)⟩

theorem wW : Weight z s J 2 z.rate := ⟨f.rate_mem,_,f.rate.change (by norm_num)⟩
theorem wB : Weight z s J 0 z.defB := ⟨f.memB,_,f.second.change (by norm_num)⟩
theorem wX : Weight z s J (-6) z.X := ⟨f.data.X,_,f.strong.change (by norm_num)⟩
theorem wr : Weight z s J (-4) z.r := by
  have h := f.data.flow.unit
  have m : z.K ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
  have n : z.r ∈ z.curve J := by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
      (h.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h)).symm)]
    exact inv_mem m
  exact ⟨n,_,f.ordinary.r.change (by norm_num)⟩

theorem wt : Weight z s J 0 z.T := ⟨f.data.T,_,f.spin.change (by norm_num)⟩

theorem wdt : Weight z s J (-2) (z.D z.T) :=
  ⟨f.data.closed _ f.data.T,_,f.drift.change (by norm_num)⟩

theorem memForce : z.force ∈ z.curve J := add_mem f.memA (div_mem f.memB (ofNat_mem _ 4))

theorem smallForce : s.Top z.force 0 0 := by
  have g := f.toFastPoint.relation f.first f.second
  rw [Rat.cast_zero] at g
  exact (f.first.add (f.second.divNum 4)).trans (by linear_combination -g/8)

theorem w0 : Weight z s J 0 z.force := ⟨f.memForce,_,f.smallForce.change (by norm_num)⟩

theorem leadingTilt : -3*Y*X = 2*T := by
  have q := f.data.diff f.data.X f.strong
  have v := ((s.num 2).times f.ordinary.r).mul f.spin
  have r := v.addLow (f.strong.pow 2) (by norm_num)
  have t := r.sub ((f.ordinary.r.pow 2).raise (by norm_num))
  have e := q.eq_of_eq (t.change (by ring)) (by rw [f.data.flow.dX];ring)
  push_cast at e
  linear_combination e

end FastSpin

end

end QS.RankTransverse.V
