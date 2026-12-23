module

public import QS.Lib.IndependentClockExclusionTrim
import Mathlib.Tactic.Linarith

/-! The slow case with 1<b≤2. Retain the full b=2 faces for every such b.
The extra term involving Y/k² then specializes to zero for b<2. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

noncomputable section

def twice : Vertex := ⟨1,0,2⟩

def highAt (r : ℤ) (m : ℕ) := decide (r ≤ deg twice.w m)

def heavyTest (l r : ℤ) (p : CPoly) (f : Formula) :=
  good base.w twice.w l (r-1) (rest (highAt r) p) &&
    check Formula.x 39 (splitBy (highAt r) p) f

def sqI := power (x 1) 2
def sqN := power (x 2) 2
def sqX := power (x 4) 2

def heavyQ := sum [
  prod [.c (-4),x 4,x 5,y2],prod [.c (-4),x 4,x 12,x 13],
  prod [.c (-16),x 5,x 12,x 13],prod [.c 8,x 12,x 14],
  mul (.c 8) (power (x 13) 2),prod [.c (-12),sqI,x 2,x 12,y2],prod [.c 2,sqN,y2]]

def heavyC := add (prod [.c 12,x 12,heavyQ])
  (prod [.c (-12),y2,sum [prod [.c 10,sqI,x 2,y2],prod [.c 5,sqX,x 12],
    prod [.c 13,x 4,x 13],mul sqN (x 12)]])

def heavyM := prod [sqI,y2,sum [
    prod [.c (-2232),sqI,x 2,x 12,y2],prod [.c (-96),x 6,y2],
    mul (.c 2256) (power (x 13) 2),prod [.c (-3552),x 13,x 12,x 5],
    prod [.c (-1056),x 13,x 12,x 4],prod [.c 1488,x 14,x 12],
    prod [.c 348,sqN,y2],prod [.c 384,p2,y2],prod [.c (-984),x 5,x 4,y2],
    prod [.c (-252),sqX,y2]]]

theorem heavy_q : heavyTest 2 4 jet_Q2_0 heavyQ = true := by decide +kernel
theorem heavy_c : heavyTest 3 6 jet_C_0 heavyC = true := by decide +kernel
theorem heavy_m : heavyTest 2 6 jet_M_0 heavyM = true := by decide +kernel

variable {u : Site} {b : ℚ} {L R : ℤ} {p : CPoly} {f : Formula}

theorem heavy_row (h : u.Slow) (hb : 1 < b) (hu : b ≤ 2) (hy : OrdGe u.o u.Y (-b))
    (ht : heavyTest L R p f = true) (hz : eval u.jets p = 0) :
    Higher u.o (f.val u.jets) (-((2-b)*L+(b-1)*R)) := by
  have hv : OrdGe u.o u.v 0 := by
    rcases u.shape with he|he
    · rw [he.2]; exact .zero _
    rw [he.2.1]
    exact (h.loss _ u.xm _ h.tilt).mono (by norm_num)
  have hj (i : ℕ) : u.Lead (u.jets i) (u.jets i) (Weight.cost 0 b i) :=
    Site.Lead.refl (u.jet_bounds le_rfl (by rwa [neg_zero]) (by simpa using h.speed)
      (by simpa using h.tilt) hy i)
  rw [heavyTest,Bool.and_eq_true] at ht
  have he := split_eval (highAt R) p u.jets
  rw [hz] at he
  have hs : eval u.jets (splitBy (highAt R) p) = f.val u.jets := formula ht.2 u.jets
  rw [← hs,eq_neg_of_add_eq_zero_left he]
  refine Higher.neg ?_ u.ho
  rcases hu.eq_or_lt with rfl|hl
  · have h' : Between twice twice (1/2) (1/2) 0 2 := by constructor <;> norm_num [twice]
    have hc : good twice.w twice.w (R-1) (R-1) (rest (highAt R) p) = true := by
      have hh := ht.1
      simp only [good,List.all_eq_true,decide_eq_true_eq] at hh ⊢
      exact fun e hm => ⟨(hh e hm).2,(hh e hm).2⟩
    exact Higher.of_ge (h'.face hj hc).bound (by push_cast; linarith)
  have h' : Between base twice (2-b) (b-1) 0 b := by
    constructor <;> simp [base,twice] <;> linarith
  exact Higher.of_ge (h'.face hj ht.1).bound (by push_cast; linarith)

end
end QS.ClockExclusion.Edge
