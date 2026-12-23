module

public import QS.Lib.ClockSpinInput
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Justify every reduction of the coefficient comparisons. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet.Params

open ActiveClock Slice Packed

variable {u : Curve} (z : Params u)

theorem varRule (a : ℤ) (i : ℕ) (f : Form) (h : f.val z.env = a*z.env i) :
    (rule a i f).Holds z.env := by
  intro ho
  change val z.env (Lift.packed f) = (a:ℂ)*(z.env i*1)
  rw [mul_one,← h]
  change (Lift.packed f).ok = true at ho
  unfold Lift.packed at *
  split at *
  · rw [Pair.val_zero,Form.val,Int.cast_zero]
  · exact Form.eval_code _ _ ho

def Assumptions (z : Params u) := z.j^2 = -1 ∧ u.B = 0 ∧ u.C₂₁ = 0

variable {z}

theorem Assumptions.base (h : z.Assumptions) (q : Rule) (hq : q ∈ baseRules) :
    q.Holds z.env := by
  simp only [baseRules,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · apply varRule
    change ((0:ℤ):ℂ) = ((1:ℤ):ℂ)*u.B
    rw [h.2.1,Int.cast_zero,mul_zero]
  · apply varRule
    change ((0:ℤ):ℂ) = ((1:ℤ):ℂ)*u.C₂₁
    rw [h.2.2,Int.cast_zero,mul_zero]

theorem Assumptions.elem (h : z.Assumptions) (q : Rule) (hq : q ∈ Lift.elementary) :
    q.Holds z.env := by
  have he : q = Lift.rn ∨ q = Lift.rj := by simpa [Lift.elementary] using hq
  rcases he with rfl | rfl
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
    exact num z.env 1
  · change Gives z.env (const (-1)) (((1:ℤ):ℂ)*(z.j*(z.j*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,h.1]
    simpa only [Int.cast_neg,Int.cast_one] using num z.env (-1)

theorem Assumptions.simpler (h : z.Assumptions)
    {p : Packed} {x : ℂ} (hp : Gives z.env p x)
    {rs : List Rule} (hr : ∀ q ∈ rs, q.Holds z.env) :
    Gives z.env (simplify p rs) ((((6^10):ℤ):ℂ)*x) := by
  apply ((num z.env _).mul hp).rewriteAll
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact h.base _ hq
    obtain ⟨qs,hqs,hq'⟩ := List.mem_flatten.mp hq
    have he := (List.mem_replicate.mp hqs).2
    subst qs
    exact hr _ hq'
  exact h.elem _ hq

theorem Assumptions.result (h : z.Assumptions)
    {p : Packed} {rs : List Rule} {a : ℤ} {f : Form}
    (hp : val z.env p = 0) (hr : ∀ q ∈ rs, q.Holds z.env)
    (hc : SpinJet.compare a p rs f = true) : f.val z.env = 0 := by
  have h₁ : Gives z.env p 0 := fun _ => hp
  have h₂ := h.simpler ((num z.env a).mul h₁) hr
  have h₃ := h.simpler (Lift.embed z.env f) (rs := []) (by simp)
  have he := h₂.checked h₃ hc
  rw [mul_zero] at he
  exact (mul_left_cancel₀ (by norm_num : (((6^10):ℤ):ℂ) ≠ 0) he).symm

theorem full_rules (h : z.Assumptions) (hR : z.R = 1) (hX : z.X = 2)
    (hU : z.U = z.V) (ht : z.t^2 = u.g) (q : Rule) (hq : q ∈ fullRules) :
    q.Holds z.env := by
  simp only [fullRules,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · apply varRule
    change ((1:ℤ):ℂ) = ((1:ℤ):ℂ)*z.R
    rw [hR,mul_one]
  · apply varRule
    change ((0:ℤ):ℂ) = ((1:ℤ):ℂ)*(z.R-1)
    rw [hR,sub_self,mul_zero,Int.cast_zero]
  · apply varRule
    change ((2:ℤ):ℂ) = ((1:ℤ):ℂ)*z.X
    rw [hX]; norm_num
  · apply varRule
    change z.V = ((1:ℤ):ℂ)*z.U
    rw [hU,Int.cast_one,one_mul]
  · apply varRule
    simp only [Form.sum,Form.val]
    push_cast
    change 2*(u.d.profiles.b 2 0:ℂ)+(-1 + -6*u.g) = 2*u.d.profiles.b 0 2
    have hd := u.Δ_eq
    rw [h.2.1,Curve.Δ] at hd
    linear_combination -2*hd
  · change Gives z.env (Packed.v 50) (((1:ℤ):ℂ)*(z.t*(z.t*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,ht]
    exact var z.env 50

end QS.ClockCurve.Curve.SpinJet.Params
