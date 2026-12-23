module

public import QS.Proofs.PlaceTiltLiftPencil
public import QS.Proofs.PlaceTiltLiftBothRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The simultaneous branch of linear tilt and spin. Write the limiting spin as A S.
The same indicial test works at every positive rational order. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def pp := subF (subF (sc 2 (x 27)) (sc 4 (x 25))) (sc 169 (sqF (x 0)))
def par (i : ℕ) := if i = 37 then pp else I.param i
def checks : List Rule := [⟨0,1,1,2,6⟩,⟨18,2,-119795,3711,6⟩,⟨19,2,-3711,57904,8⟩]

def spin := mul alpha (x 18)
def pencil := shape hom alpha spin prev₁ prev₂ (Bounded.elim (x 8)) par

def qLin :=
  let r := x 8
  let p := tri 4948 77144 (-24740) r
  let q := subF (sc 2474 r) (c 6185)
  add (mul p (x 10)) (mul (mul q (x 18)) (x 13))
def cLin :=
  let r := x 8
  let b := add (mul (power r 3) (subF (sc 7422 r) (c 144729)))
    (tri (-1094226) (-1366083) 1128144 r)
  let d := add (sc (-14844) (power r 3)) (tri 1129802 410175 (-9104420) r)
  add (mul (mul b (x 18)) (x 10)) (mul d (x 13))

theorem q_lin : Rule.check checks (add (sc 14476 (pencil.row 4 rowQ))
    (sc 3 (mul alpha (mul (add (x 8) (c 2)) qLin)))) = true := by decide +kernel
theorem c_lin : Rule.check checks (add (sc 838218304 (pencil.row 5 rowC))
    (sc 11133 cLin)) = true := by decide +kernel

structure Ratio (A S : ℂ) : Prop where
  a : A^2 = -3711/57904
  s : 3711*S^2 = -119795

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A S r : ℂ} {b c t : Triple ℂ}

theorem Ratio.g (l : Ratio A S) : 4*A^2 + (A*S)^2 = 29/16 := by
  rw [mul_pow,l.a]
  linear_combination -l.s/57904

theorem Ratio.params (g : Ratio A S) (l : Base h v x p Y e A (A*S)) :
    Parameters e (point e A S r b c t) par := by
  intro i hi
  unfold par
  split
  · subst i
    norm_num [pp,subF,sc,sqF,val,point]
    linear_combination l.D + 20*g.g
  exact l.parameters i hi

theorem Ratio.good (l : Ratio A S) :
    ∀ q ∈ checks, Rule.Good (point e A S r b c t) q := by
  simp [checks,Rule.Good,point,l.a]
  norm_num
  exact l.s

theorem free (g : Ratio A S) : Free h v x p Y e A (A*S) := by
  intro u w f b c t r h0 _ l
  have ha := l.src.na
  have hv : t.V = ((r:ℂ)+1)*t.X := by simpa [ha,sub_eq_zero] using l.ric
  let a := point e A S r b c t
  have hc : Model.Fit h x p Y pencil a e (Rep v u w f) := by
    refine l.fit rfl (by simp [val]) (by simp [val]) (by simp [val])
      rfl rfl rfl rfl ?_ (g.params l.src)
    simp [Triple.atC,Bounded.elim,val,a,point,← hv]
  have hq := hc.vanish I.q_bound l.src.q
  have hC := hc.vanish I.c_bound l.src.C
  have he := Rule.check_ok q_lin a l.src.inv g.good
  have he' := Rule.check_ok c_lin a l.src.inv g.good
  rw [val,val_sc,hq,mul_zero,zero_add,val_sc,val,val] at he
  rw [val,val_sc,hC,mul_zero,zero_add,val_sc] at he'
  have ht : (r:ℂ)+2 ≠ 0 := by exact_mod_cast (show r+2 ≠ 0 by linarith)
  norm_num [ha,ht,alpha,a,point,val,qLin,cLin,val_sc,val_subF,tri,val_power] at he he'
  obtain ⟨hx,hu⟩ := invert h0 g.s (X := t.X) (U := t.U)
    (by unfold P Q; linear_combination he)
    (by unfold B D; linear_combination he')
  exact ⟨hx,by rw [hv,hx,mul_zero],hu⟩

end
end QS.PressurePlace.LiftJet.Line.Both
