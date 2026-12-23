module

public import QS.Proofs.PlaceTiltLiftBothPencil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Initial profile identities in the simultaneous case, including
the nonzero b₁₁ terms before the two real-part tests. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def m0Input (i : ℕ) :=
  if i = 37 then subF (add (subF (c 2) (sc 4 (x 25))) (sc 2 (x 27)))
    (add (c 8) (sc 20 lineG)) else
  if i = 34 then I.param 34 else lineVal i

def cm :=
  let q := tri 173712 (-1834833) 10436082 I.gap
  let l := add (sc 86856 (subF (x 30) (sqF (x 26)))) (sc 28952 (mul (x 32) (x 3)))
  add l q

def m0 := substitute m0Input 39 lineM
theorem m_zero : Rule.check [⟨4,2,-3711,57904,6⟩,⟨12,2,119795,57904,6⟩]
    (add (sc 86856 m0) (sc 108 (mul (sqF (x 4)) (subF (sc 86856 (x 28)) cm)))) = true := by
  decide +kernel

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A S r : ℂ} {b c t : Triple ℂ}

theorem m_value (g : Ratio A S) (l : Base h v x p Y e A (A*S)) :
    let E := e 27-e 25
    86856*e 28 = 86856*(e 30-e 26^2)+28952*(e 32*e 3)+
      (173712*E^2-1834833*E+10436082) := by
  let a := args e 1 Complex.I A 0 (A*S)
  have he : (fun i => (m0Input i).val a) = amplitudes e 1 A (2*A) (A*S) A A := by
    have hh : (fun i => (lineVal i).val a) = amplitudes e 1 A (2*A) (A*S) A A := line_match rfl rfl
    rw [← hh]
    funext i
    unfold m0Input
    split
    · subst i
      change _ = e 37
      norm_num [lineG,val_power,val_subF,val_sc,val,a,args]
      linear_combination l.D
    split
    · subst i
      change _ = e 34
      simp [I.param,val_sqF,val,a,args,l.slot]
    rfl
  have hm : m0.val a = 0 := by
    rw [m0,val_substitute a _ (by decide +kernel),he,l.M]
  have hs : (A*S)^2 = 119795/57904 := by linear_combination g.g - 4*g.a
  have hh := Rule.check_ok m_zero a l.inv (by
    simp [Rule.Good,a,args,g.a,hs]; norm_num)
  rw [val,val_sc,hm,mul_zero,zero_add,val_sc,val,val_sqF] at hh
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_left
    (by simp [val,a,args,l.na])
  norm_num only [val_subF,cm,val_sc,val_sqF,tri,val_power,I.gap,val,a,args] at hc
  dsimp only
  linear_combination hc

def c03 := add (Formula.x 29) (mul (Formula.x 26) (subF (sc 3 I.gap) (sc 169 (power (Formula.x 0) 4))))

def firstPar (i : ℕ) :=
  if i = 31 then c03 else if i = 28 then mul (Formula.x 20) cm else par i

def pt (e : ℕ → ℂ) (A S r : ℂ) (b c t : Triple ℂ) (i : ℕ) :=
  if i = 20 then (1:ℂ)/86856 else point e A S r b c t i

theorem Ratio.par_first (g : Ratio A S) (l : Base h v x p Y e A (A*S)) :
    Parameters e (pt e A S r b c t) firstPar := by
  intro i hi
  unfold firstPar
  split
  · subst i
    have hc := l.chief
    norm_num [chiefParam,val] at hc
    norm_num [c03,I.gap,val_subF,val_sc,val_power,val,pt,point]
    linear_combination -hc/4 + e 26*(l.D + 20*g.g)/4
  split
  · subst i
    norm_num [cm,I.gap,val_subF,val_sc,val_sqF,tri,val_power,val,pt,point]
    linear_combination -m_value g l / 86856
  unfold par
  split
  · subst i
    norm_num [pp,val_sqF,val_subF,val_sc,val,pt,point]
    linear_combination l.D + 20*g.g
  unfold I.param
  split
  · subst i; simp [val,sqF,sq,pt,point,l.slot]
  change pt e A S r b c t i = e i
  rw [pt,ite_eq_right (by omega),point_eq i hi]

end
end QS.PressurePlace.LiftJet.Line.Both
