module

public import QS.Proofs.TransverseEndScaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Keep just the three coefficients needed by the second-order profile tests. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F E : Type*} [Field F] [Field E] [Algebra ℝ F] [CharZero F] [CharZero E]
variable {o : F → ℚ} {K x y : F} {a b : ℚ} {A B : E}
variable {s : Scale o K E} {t : F} {j : ℚ} {Z : E} {p q : Series4}
variable {n m : ℤ}

namespace Window
variable {w : Window s t j Z} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}

def Short (w : Window s t j Z) (x : F) (n : ℤ) (a b c : ℝ) : Prop :=
  ∃ d e A, w.Scaled x n ⟨a,b,c,d,e⟩ A

theorem Scaled.short (f : w.Scaled x n p A) : w.Short x n p.a p.b p.c :=
  ⟨p.d,p.e,A,f⟩

namespace Short

theorem add (f : w.Short x n a₀ a₁ a₂) (g : w.Short y n b₀ b₁ b₂) :
    w.Short (x+y) n (a₀+b₀) (a₁+b₁) (a₂+b₂) := by
  obtain ⟨_,_,_,a⟩ := f
  obtain ⟨_,_,_,b⟩ := g
  exact (a.add b).short

theorem mul (f : w.Short x n a₀ a₁ a₂) (g : w.Short y m b₀ b₁ b₂) :
    w.Short (x*y) (n+m) (a₀*b₀) (a₀*b₁+a₁*b₀) (a₀*b₂+a₁*b₁+a₂*b₀) := by
  obtain ⟨_,_,_,a⟩ := f
  obtain ⟨_,_,_,b⟩ := g
  exact (a.mul b).short

theorem square (f : w.Short x n a₀ a₁ a₂) :
    w.Short (x^2) (n+n) (a₀*a₀) (a₀*a₁+a₁*a₀) (a₀*a₂+a₁*a₁+a₂*a₀) := by
  rw [sq]; exact f.mul f

theorem more {l : ℕ} (f : w.Short (x^l) n a₀ a₁ a₂) (g : w.Short x m b₀ b₁ b₂) :
    w.Short (x^(l+1)) (n+m) (a₀*b₀) (a₀*b₁+a₁*b₀) (a₀*b₂+a₁*b₁+a₂*b₀) := by
  rw [pow_succ]; exact f.mul g

theorem higher (f : w.Short x n a₀ a₁ a₂) : w.Short x (n+1) 0 a₀ a₁ := by
  obtain ⟨_,_,_,a⟩ := f
  simpa only [Series4.prod,Series4.var,zero_mul,one_mul,zero_add,add_zero] using a.higher.short

theorem congr (f : w.Short x n a₀ a₁ a₂) (i : a₀=b₀) (k : a₁=b₁) (l : a₂=b₂) :
    w.Short x n b₀ b₁ b₂ := i ▸ k ▸ l ▸ f

theorem coefficient (f : w.Short x n a₀ a₁ a₂) (h : x = 0) (l : 2 < j) : a₂ = 0 := by
  obtain ⟨d,e,A,g⟩ := f
  let u : Series4 := ⟨a₀,a₁,a₂,d,e⟩
  have p : s.Top (t^n*x-u.val t) (-j) A := g
  rw [h,mul_zero,zero_sub] at p
  have q := p.neg
  rw [neg_neg] at q
  have i : a₀ = 0 := s.real.injective
    (by rw [map_zero];exact (u.top w.param).unique (q.raise (by linarith)))
  have m := (((s.const a₂).times (w.param.pow 2)).change (b := -2) (by norm_num))
  have r := m.addLow ((s.const d).times (w.param.pow 3)) (by norm_num)
  have r' := r.addLow ((s.const e).times (w.param.pow 4)) (by norm_num)
  have r'' := ((s.const a₁).times w.param).addLow r' (by norm_num)
  simp only [u,Series4.val,i,map_zero,zero_add,add_assoc] at q
  simp only [add_assoc] at r''
  have b := r''.unique (q.raise (by linarith))
  have h₁ : a₁ = 0 := s.real.injective (by rw [map_zero];exact (mul_eq_zero.mp b).resolve_right w.nz)
  rw [h₁,map_zero,zero_mul,zero_add,← add_assoc] at q
  have c := r'.unique (q.raise (by linarith))
  apply s.real.injective
  rw [map_zero]
  exact (mul_eq_zero.mp c).resolve_right (pow_ne_zero _ w.nz)

end Short
end Window

end

end QS.RankTransverse.V
