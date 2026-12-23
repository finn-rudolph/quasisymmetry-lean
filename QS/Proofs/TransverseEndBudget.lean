module

public import QS.Proofs.TransverseEndGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Track the degree-four recurrence in half-integral weights. The spin T-r/2 makes the tilt derivative homogeneous. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

def Jet.adjust (z : Jet F) := z.T-z.r/2

variable {z : Jet F} {s : Scale o z.K E} {J x' y' u : F} {Y : E} {p q i : ℤ}

structure Survey (z : Jet F) (s : Scale o z.K E) (J : F) (Y : E) : Prop where
  data : EndJet z s J (-1/2) Y
  K : s.Top z.K 2 1
  tilt : ∃ X, s.Top z.X (-1/2) X
  spin : ∃ T, s.Top z.adjust 1 T
  h4 : z.c.higher 4 0 = 0
  h5 : z.c.higher 5 0 = 0

/-- Weight p is a weak upper bound in half units. -/
structure Weight (z : Jet F) (s : Scale o z.K E) (J : F) (p : ℤ) (x : F) : Prop where
  mem : x ∈ z.curve J
  top : ∃ A, s.Top x (p/2) A

/-- The approximation x' keeps the powers at and above p. -/
structure Trim (z : Jet F) (s : Scale o z.K E) (J : F) (p : ℤ) (x x' : F) : Prop where
  err : Weight z s J (p-1) (x-x')

namespace Weight

theorem add (f : Weight z s J p x) (g : Weight z s J p y) :
    Weight z s J p (x+y) := by
  obtain ⟨_,a⟩ := f.top
  obtain ⟨_,b⟩ := g.top
  exact ⟨add_mem f.mem g.mem,_,a.add b⟩

theorem mul (f : Weight z s J p x) (g : Weight z s J q y) :
    Weight z s J (p+q) (x*y) := by
  obtain ⟨_,a⟩ := f.top
  obtain ⟨_,b⟩ := g.top
  exact ⟨mul_mem f.mem g.mem,_,(a.mul b).change (by push_cast;ring)⟩

theorem pow (f : Weight z s J p x) (n : ℕ) : Weight z s J (n*p) (x^n) := by
  obtain ⟨_,a⟩ := f.top
  exact ⟨pow_mem f.mem n,_,(a.pow n).change (by push_cast;ring)⟩

theorem lift (f : Weight z s J p x) (q : ℤ) (h : p ≤ q) : Weight z s J q x := by
  rcases h.eq_or_lt with e|l
  · exact e ▸ f
  obtain ⟨_,a⟩ := f.top
  have lt : (p:ℚ)<q := by exact_mod_cast l
  exact ⟨f.mem,0,a.raise (by linarith)⟩

theorem diff (f : Weight z s J p x) (d : Survey z s J Y) :
    Weight z s J (p-1) (z.D x) := by
  obtain ⟨_,a⟩ := f.top
  exact ⟨d.data.closed _ f.mem,_,(d.data.diff f.mem a).change (by push_cast;ring)⟩

theorem drop (f : Weight z s J p x) (q : ℤ) (h : p ≤ q-1) :
    Trim z s J q x 0 := ⟨by rw [sub_zero]; exact f.lift _ h⟩

theorem keep (f : Weight z s J p x) (q : ℤ) : Trim z s J q x x :=
  ⟨by rw [sub_self];exact ⟨zero_mem _,0,s.zero _⟩⟩

end Weight

namespace Trim
theorem change (f : Trim z s J p x x') (a : x = y) (b : x' = y') :
    Trim z s J p y y' := a ▸ b ▸ f


theorem add (f : Trim z s J p x x') (g : Trim z s J p y y') :
    Trim z s J p (x+y) (x'+y') := by
  refine ⟨?_⟩
  rw [show x+y-(x'+y') = (x-x')+(y-y') by ring]
  exact f.err.add g.err

theorem left (f : Trim z s J p y y') (g : Weight z s J q x) :
    Trim z s J (q+p) (x*y) (x*y') := by
  refine ⟨?_⟩
  rw [← mul_sub,add_sub_assoc]
  exact g.mul f.err

theorem split (f : Trim z s J p (x*u) x') (g : Trim z s J p (y*u) y') :
    Trim z s J p ((x+y)*u) (x'+y') := by rw [add_mul];exact f.add g

theorem expand (f : Trim z s J p x x') (g : Weight z s J q y)
    (h : Trim z s J (p+q) (x'*y) y') : Trim z s J (p+q) (x*y) y' := by
  refine ⟨?_⟩
  rw [show x*y-y' = (x-x')*y+(x'*y-y') by ring]
  apply Weight.add _ h.err
  rw [show p+q-1 = p-1+q by ring]
  exact f.err.mul g

theorem expandAt (f : Trim z s J p x x') (g : Weight z s J q y) (r : ℤ) (a : p+q=r)
    (h : Trim z s J r (x'*y) y') : Trim z s J r (x*y) y' := by
  subst r
  exact f.expand g h

theorem diff (f : Trim z s J p x x') (d : Survey z s J Y) :
    Trim z s J (p-1) (z.D x) (z.D x') :=
  ⟨by rw [← d.data.flow.der.sub];exact f.err.diff d⟩

theorem weaken (f : Trim z s J p x x') (q : ℤ) (a : p ≤ q) :
    Trim z s J q x x' := ⟨f.err.lift _ (by linarith)⟩

theorem relax (f : Trim z s J p x x') (q : ℤ) (a : p ≤ q) (b : Weight z s J (q-1) y')
    (e : x' = u+y') : Trim z s J q x u := by
  refine ⟨?_⟩
  rw [show x-u = x-x'+y' by rw [e];ring]
  exact (f.err.lift _ (by linarith)).add b

theorem total (f : Trim z s J p x x') (g : Weight z s J q x') (h : p-1 ≤ q) :
    Weight z s J q x := by simpa using (f.err.lift _ h).add g

theorem take (f : Trim z s J p x x') (h : x=0) (t : s.Top x' b A)
    (l : ((p-1:ℤ):ℚ)/2 < b) : A=0 := by
  obtain ⟨_,v⟩ := f.err.top
  rw [h,zero_sub] at v
  have g := v.neg
  rw [neg_neg] at g
  exact t.unique (g.raise l)

end Trim

namespace Survey
variable (d : Survey z s J Y)
include d

theorem adjusted : z.D z.X = z.X^2+2*z.r*z.adjust := by
  rw [d.data.flow.dX,Jet.adjust]
  ring

theorem reassemble : z.T = z.adjust+z.r/2 := by rw [Jet.adjust,sub_add_cancel]

theorem wC (a : ℝ) : Weight z s J 0 (algebraMap ℝ F a) :=
  ⟨(z.curve J).algebraMap_mem _,_,(s.const a).change (by norm_num)⟩

theorem wK : Weight z s J 4 z.K :=
  ⟨IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states]),_,d.K.change (by norm_num)⟩

theorem wr : Weight z s J (-4) z.r := by
  have m : z.r ∈ z.curve J := by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one d.data.flow.unit)
      (d.data.flow.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one d.data.flow.unit)).symm)]
    exact inv_mem d.wK.mem
  exact ⟨m,_,(d.K.recip d.data.flow.unit).change (by norm_num)⟩

theorem wX : Weight z s J (-1) z.X := by
  obtain ⟨_,a⟩ := d.tilt
  exact ⟨d.data.X,_,a.change (by norm_num)⟩

theorem wp0 : Weight z s J (-1) z.p := by
  obtain ⟨_,a⟩ := d.tilt
  exact ⟨d.data.p,_,(d.data.plusInf d.K a).change (by norm_num)⟩

theorem wt0 : Weight z s J 2 z.adjust := by
  obtain ⟨_,a⟩ := d.spin
  exact ⟨sub_mem d.data.T (div_mem d.wr.mem (ofNat_mem _ 2)),_,a.change (by norm_num)⟩

end Survey

end

end QS.RankTransverse.V
