module

public import QS.Proofs.PlaceTiltLiftSteps
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear tilt at a pole with bounded spin. After eliminating the speed
using Riccati the homogeneous equations separate. Of the four possible
quadratic factors, only two can vanish between 0 and 3. We check the
discriminants in ℚ, since the valuation ratio is rational. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def casesY (y : ℂ) := y = -1/9 ∨ y = 5/583

def pp := subF (add (subF (c 2) (sc 4 (x 25))) (sc 2 (x 27)))
  (add (c 8) (sc 80 (sqF alpha)))

def par (i : ℕ) := if i = 37 then pp else I.param i

def elim (R : Formula) : Triple Formula :=
  ⟨x 10,mul (add R (c 1)) (x 10),x 13⟩

def pencil := shape hom alpha (c 0) prev₁ prev₂ (elim (x 8)) par

def qLin :=
  let R := x 8
  let k := subF (mul (tri 8 (-20) (-40) R) (sqF alpha)) R
  sc 2 (mul alpha (mul (x 10) (mul (add R (c 2)) k)))

def cLin :=
  let R := x 8
  let k := add (sc 8 (power R 3)) (tri (-108) 360 (-64) R)
  sc 6 (mul (sqF alpha) (mul (x 13) (add (mul (sqF alpha) k) (subF (c 29) (sqF R)))))

theorem q_lin : Rule.check [] (subF (pencil.row 4 rowQ) qLin) = true := by decide +kernel
theorem c_lin : Rule.check [] (subF (pencil.row 5 rowC) cLin) = true := by decide +kernel

private theorem quadratic (a b c : ℚ) (hd : ¬ IsSquare (b^2 - 4*a*c)) (r : ℚ) :
    a*r^2 + b*r + c ≠ 0 := by
  intro he
  exact hd ⟨2*a*r+b, by linear_combination -4*a*he⟩

private theorem quadC (a b c : ℚ) (hd : ¬ IsSquare (b^2 - 4*a*c)) (r : ℚ) :
    (a:ℂ)*r^2 + b*r + c ≠ 0 := by exact_mod_cast quadratic a b c hd r

theorem q_nonzero {r : ℚ} (h : 0 < r) (hu : r < 3) {y : ℂ} (hy : casesY y) :
    (8*(r:ℂ)^2 - 20*r - 40)*y - r ≠ 0 := by
  intro he
  rcases hy with rfl | rfl
  · have hh := quadC 8 (-11) (-40) (by decide +kernel) r
    norm_num at hh
    exact hh (by linear_combination -9*he)
  · have hh : 40*(r:ℂ)^2 - 683*r - 200 = 0 := by linear_combination 583*he
    have hh' : 40*r^2 - 683*r - 200 = 0 := by exact_mod_cast hh
    nlinarith

theorem c_nonzero {r : ℚ} (h : 0 < r) (hu : r < 3) {y : ℂ} (hy : casesY y) :
    y*(8*(r:ℂ)^3 - 108*r^2 + 360*r - 64) + (29 - (r:ℂ)^2) ≠ 0 := by
  intro he
  rcases hy with rfl | rfl
  · have hh := quadC 8 (-59) 65 (by decide +kernel) r
    norm_num at hh
    have hn : (r:ℂ) ≠ 5 := by exact_mod_cast (show r ≠ 5 by linarith)
    apply mul_ne_zero (sub_ne_zero.mpr hn) hh
    linear_combination -9*he
  · have ht : (r:ℂ)+3 ≠ 0 := by exact_mod_cast (show r + 3 ≠ 0 by linarith)
    have hh : 40*(r:ℂ)^2 - 1243*r + 5529 = 0 := by
      apply mul_left_cancel₀ ht
      linear_combination 583*he
    have hh' : 40*r^2 - 1243*r + 5529 = 0 := by exact_mod_cast hh
    nlinarith

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A S r : ℂ} {b c t : Triple ℂ}

theorem params (l : Base h v x p Y e A 0) : Parameters e (point e A S r b c t) par := by
  intro i hi
  unfold par
  split
  · subst i
    norm_num [pp,subF,sc,sqF,val,point,alpha]
    linear_combination l.D
  exact l.parameters i hi

theorem free (hy : casesY (A^2)) : Free h v x p Y e A 0 := by
  intro u w f b c t r h0 h3 l
  have ha := l.src.na
  have hv : t.V = ((r:ℂ)+1)*t.X := by
    have hh := l.ric
    simpa [ha,sub_eq_zero] using hh
  let a := point e A 0 r b c t
  have hc : Model.Fit h x p Y pencil a e (Rep v u w f) := by
    refine l.fit rfl (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by simp [val]) rfl rfl ?_ (params l.src)
    simp [Triple.atC,elim,val,a,point,← hv]
  have hq := hc.vanish I.q_bound l.src.q
  have hC := hc.vanish I.c_bound l.src.C
  have he := Rule.check_ok q_lin a l.src.inv (by simp)
  have he' := Rule.check_ok c_lin a l.src.inv (by simp)
  rw [val_subF,hq,zero_sub,neg_eq_zero] at he
  rw [val_subF,hC,zero_sub,neg_eq_zero] at he'
  have ht : (r:ℂ)+2 ≠ 0 := by exact_mod_cast (show r+2 ≠ 0 by linarith)
  have hq' := q_nonzero h0 h3 hy
  have hC' := c_nonzero h0 h3 hy
  norm_num only [qLin,cLin,val_sc,val_subF,val_sqF,tri,val_power,val,a,point,alpha] at he he'
  have eq : (8*(r:ℂ)^2 + (-(20*r) + -40))*A^2 - r ≠ 0 := by
    convert hq' using 2; ring
  have ec : A^2*(8*(r:ℂ)^3 + (-(108*(r:ℂ)^2) + (360*r + -64))) + (29 - (r:ℂ)^2) ≠ 0 := by
    convert hC' using 2; ring
  simp [ha,ht,eq] at he
  simp [ha,ec] at he'
  exact ⟨he,by rw [hv,he,mul_zero],he'⟩

end
end QS.PressurePlace.LiftJet.Line.Bounded
