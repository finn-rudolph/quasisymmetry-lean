module

public import QS.Proofs.TransverseEndTop
public import QS.Proofs.TransverseInvDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! End coordinates. Normalize to weight 2 on K at infinity and weight 2 on 1/K at zero. The leading-jet multiplier absorbs the sign. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}

variable {s : Scale o K E} {z : Jet F} {J u : F} {θ σ : ℚ}

namespace Scale

def deg (s : Scale o K E) (x : F) := o x / -s.m

theorem order (s : Scale o K E) (x : F) : o x = -s.m*s.deg x :=
  (mul_div_cancel₀ _ (neg_ne_zero.mpr s.pos.ne')).symm

theorem exactTop (s : Scale o K E) (n : x ≠ 0) : ∃ X, X ≠ 0 ∧ s.Top x (s.deg x) X :=
  s.ofOrder n (s.order x)

theorem bound (s : Scale o K E) (g : OrdGe o x (-s.m*a)) : ∃ X, s.Top x a X :=
  ⟨_,s.weak g⟩

theorem split (s : Scale o K E) (x : F) (a : ℚ) :
    (∃ X, s.Top x a X) ∨ (∃ b X, a < b ∧ X ≠ 0 ∧ s.Top x b X) := by
  by_cases hx : OrdGe o x (-s.m*a)
  · exact Or.inl (s.bound hx)
  have n : x ≠ 0 := fun e => hx (Or.inl e)
  obtain ⟨X,nx,h⟩ := s.exactTop n
  refine Or.inr ⟨_,X,?_,nx,h⟩
  by_contra! e
  exact hx (h.ge.mono (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr s.pos.le)))

theorem Top.le (h : s.Top x a A) (g : s.Top x b B) (n : A ≠ 0) : a ≤ b := by
  obtain ⟨nx,ex⟩ := h.exactOrder n
  by_contra! l
  exact (mul_lt_mul_of_neg_left l (neg_neg_of_pos s.pos)).not_ge ((g.ge.resolve_left nx).trans_eq ex)

theorem Top.lt (h : s.Top x a A) (g : s.Top x b 0) (n : A ≠ 0) : a < b := by
  refine (h.le g n).lt_of_ne fun e => ?_
  exact n ((h.change e).unique g)

theorem Top.zero_ge (h : s.Top x 0 A) : OrdGe o x 0 := by simpa using h.ge

theorem Top.addLow (h : s.Top x a A) (g : s.Top y b B) (l : b < a) : s.Top (x+y) a A := by
  simpa only [add_zero] using h.add (g.raise l)

theorem Top.times (h : s.Top x 0 A) (g : s.Top y b B) : s.Top (x*y) b (A*B) :=
  (h.mul g).change (zero_add _)

theorem Top.trailing (h : s.Top x a A) (g : s.Top y 0 B) : s.Top (x*y) a (A*B) :=
  (h.mul g).change (add_zero _)

theorem Top.trans (h : s.Top x a A) (e : A = B) : s.Top x a B := e ▸ h

theorem Top.neg_one (s : Scale o K E) : s.Top (-1) 0 (-1) := s.one.neg

theorem Top.divNum (h : s.Top x a A) (n : ℕ) [n.AtLeastTwo] :
    s.Top (x / OfNat.ofNat n) a (A / OfNat.ofNat n) := by
  have m := s.const ((OfNat.ofNat n)⁻¹)
  rw [map_inv₀,map_inv₀,map_ofNat,map_ofNat] at m
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.trailing m

theorem normalized (s : Scale o K E) (n : K ≠ 0) (e : o K = -s.m*a) : s.Top K a 1 :=
  ⟨OrdGe.of_eq e,by rw [s.exactCoeff n e,s.normal]; rfl⟩

theorem Top.recip (h : s.Top x a 1) (e : x*y = 1) : s.Top y (-a) 1 := by
  obtain ⟨n,r⟩ := h.exactOrder one_ne_zero
  have m := right_ne_zero_of_mul_eq_one e
  have l := s.over.mul _ _ n m
  rw [e,s.over.one] at l
  obtain ⟨Y,_,d⟩ := s.ofOrder m (show o y = -s.m*(-a) by linarith)
  have w := (h.mul d).change (add_neg_cancel a)
  rw [e,one_mul] at w
  exact d.trans (w.unique s.one)

end Scale

/-- The bound b on differentiation can exceed the actual speed exponent.
Then the multiplier Y vanishes. -/
structure EndJet (z : Jet F) (s : Scale o z.K E) (J : F) (b : ℚ) (Y : E) : Prop where
  flow : Flow z
  closed : ∀ x ∈ z.curve J, z.D x ∈ z.curve J
  diff : ∀ {x a A}, x ∈ z.curve J → s.Top x a A → s.Top (z.D x) (a+b) (a*Y*A)

variable {t : Scale o z.K E} {Y : E} {k : ℚ}

theorem PlaceData.endJet (p : PlaceData z o J u θ σ) (t : Scale o z.K E) :
    ∃ Y, Y ≠ 0 ∧ EndJet z t J (θ/t.m) Y := by
  obtain ⟨U,nU,hU⟩ := t.ofOrder (inv_ne_zero p.u_ne) (show o u⁻¹ = -t.m*(-(θ/t.m)) by
    rw [p.tilt_ord,neg_mul_neg,mul_div_cancel₀ _ t.pos.ne'])
  have m : (t.m:E) ≠ 0 := Rat.cast_ne_zero.mpr t.pos.ne'
  refine ⟨-(t.m:E)/U,div_ne_zero (neg_ne_zero.mpr m) nU,p.flow,p.closed,?_⟩
  intro x a A mem f
  have d := t.weak (p.lower mem f.ge |>.mono (show -t.m*(a+θ/t.m) ≤ -t.m*a-θ by
    rw [mul_add,neg_mul t.m (θ/t.m),mul_div_cancel₀ _ t.pos.ne',sub_eq_add_neg]))
  have w := (hU.mul d).change (show -(θ/t.m)+(a+θ/t.m) = a by ring)
  have r := (t.rat (-t.m*a)).times f
  have e := (w.sub r).unique (t.smallTop (p.first mem f.ge))
  push_cast at e
  refine d.trans ?_
  field_simp
  linear_combination e

namespace EndJet

variable (d : EndJet z t J b Y)
include d

theorem weaken (l : b < a) : EndJet z t J a 0 := by
  refine ⟨d.flow,d.closed,?_⟩
  intro x c C m g
  rw [mul_zero,zero_mul]
  exact (d.diff m g).raise (by linarith)

theorem speed (w : t.Top z.K k 1) : t.Top (z.p-z.X) b ((k:E)*Y/2) := by
  have f := d.diff (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])) w
  have h := d.flow.dK
  have n := left_ne_zero_of_mul_eq_one d.flow.unit
  have m := (w.exactOrder one_ne_zero).2
  have g := t.over.ge_div (t.over.ge_div f.ge two_ne_zero) n
  rw [t.over.numOrd 2,m,h,show 2*z.K*(z.p-z.X)/2/z.K = z.p-z.X by field_simp] at g
  have r := t.weak (g.mono (by linarith : -t.m*b ≤ -t.m*(k+b)-0- -t.m*k))
  have e := (((t.num 2).times w).mul r).eq_of_eq f h.symm
  exact r.trans (by linear_combination e/2)

theorem X : z.X ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
theorem p : z.p ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])
theorem T : z.T ∈ z.curve J := IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])

end EndJet

end

end QS.RankTransverse.V
