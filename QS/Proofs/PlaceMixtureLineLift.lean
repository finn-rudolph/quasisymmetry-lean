module

public import QS.Proofs.PlaceMixtureLineFit
public import QS.Proofs.PlaceTiltLiftTrackFit
public import QS.Proofs.PlaceMixtureBoundSeries
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Higher linear tilt coefficients for the shorter K test.
Use the homogeneous pencil of PlaceTiltLiftPencil at any strictly
noninteger order. In particular no condition is imposed at the
exceptional integer order five. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Formula Cert Face Rows Taylor Line.Bounded
open scoped LaurentSeries WithZero

noncomputable section

private theorem quad (a b c : ℚ) (hd : ¬ IsSquare (b^2 - 4*a*c)) (r : ℚ) :
    (a:ℂ)*r^2 + b*r + c ≠ 0 := by
  suffices hh : a*r^2 + b*r + c ≠ 0 by exact_mod_cast hh
  intro he
  exact hd ⟨2*a*r+b, by linear_combination -4*a*he⟩

theorem qfree {r : ℚ} {y : ℂ} (hy : casesY y) :
    (8*(r:ℂ)^2 - 20*r - 40)*y - r ≠ 0 := by
  intro he
  rcases hy with rfl | rfl
  · have hh := quad 8 (-11) (-40) (by decide +kernel) r
    norm_num at hh
    exact hh (by linear_combination -9*he)
  have hh := quad 40 (-683) (-200) (by decide +kernel) r
  norm_num at hh
  exact hh (by linear_combination 583*he)

theorem cfree {r : ℚ} (h : 0 < r) (hn : (r:ℂ) ≠ 5) {y : ℂ} (hy : casesY y) :
    y*(8*(r:ℂ)^3 - 108*r^2 + 360*r - 64) + (29 - (r:ℂ)^2) ≠ 0 := by
  intro he
  rcases hy with rfl | rfl
  · have hh := quad 8 (-59) 65 (by decide +kernel) r
    norm_num at hh
    apply mul_ne_zero (sub_ne_zero.mpr hn) hh
    linear_combination -9*he
  have ht : (r:ℂ)+3 ≠ 0 := by exact_mod_cast (show r + 3 ≠ 0 by linarith)
  have hh := quad 40 (-1243) 5529 (by decide +kernel) r
  norm_num at hh
  apply mul_ne_zero ht hh
  linear_combination 583*he

def series : Plan :=
  ⟨Taylor.Bounded.formal.X,Taylor.Bounded.formal.V,Taylor.Bounded.formal.U,Taylor.Bounded.formal.param⟩

def col (L : Triple Formula) : Triple J :=
  ⟨⟨alpha,prev₁.X,prev₂.X,L.X⟩,⟨alpha,prev₁.V,prev₂.V,L.V⟩,⟨c 0,prev₁.U,prev₂.U,L.U⟩⟩

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {e : ℕ → ℂ}
  {A d : ℂ} {s : Taylor.Bounded.Series} {m : ℕ} {r : ℚ} {w : Triple ℂ}

open Taylor.Bounded (pack packed frac_err between)

structure Change (v : Valuation F ℤᵐ⁰) (k x p Y : F) (e : ℕ → ℂ)
    (s : Taylor.Bounded.Series) (m : ℕ) (f : F) (w : Triple ℂ) : Prop where
  X : HasLimit v ((k⁻¹*x-cut k⁻¹ (pack e s) series.X m)/f) w.X
  V : HasLimit v ((k⁻¹*(p-x)-cut k⁻¹ (pack e s) series.V m)/f) w.V
  U : HasLimit v ((k⁻¹*Y-cut k⁻¹ (pack e s) series.U m)/f) w.U

def state (e : ℕ → ℂ) (A r : ℂ) (w : Triple ℂ) := Line.point e A 0 r nil nil w

theorem fit (l : Base h v x p Y e A 0) (hs : s 0 = ⟨A,A,0⟩)
    (st : Step v k⁻¹ f m r d) (L : Triple Formula)
    (hx : v (k⁻¹*x-(cut k⁻¹ (pack e s) series.X (m+1)+algebraMap ℂ F w.X*f)) < v f)
    (hv : v (k⁻¹*(p-x)-(cut k⁻¹ (pack e s) series.V (m+1)+algebraMap ℂ F w.V*f)) < v f)
    (hu : v (k⁻¹*Y-(cut k⁻¹ (pack e s) series.U (m+1)+algebraMap ℂ F w.U*f)) < v f)
    (hw : Triple.atC (state e A r w) L = w) :
    Fit h v x p Y e f m r d (pack e s) (state e A r w) series (col L) par := by
  refine ⟨st,l.motion,rfl,fun i _ => (packed e s i).2.2.2,params l,
    ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [series,(packed e s 0).1,hs]; rfl
  · have hh : L.X.val (state e A r w) = w.X := congrArg Triple.X hw
    simpa only [col,hh] using hx
  · rw [series,(packed e s 0).2.1,hs]; rfl
  · have hh : L.V.val (state e A r w) = w.V := congrArg Triple.V hw
    simpa only [col,hh] using hv
  · rw [series,(packed e s 0).2.2.1,hs]; simp [col,val]
  · have hh : L.U.val (state e A r w) = w.U := congrArg Triple.U hw
    simpa only [col,hh] using hu

theorem no_frac (l : Base h v x p Y e A 0) (hy : casesY (A^2))
    (hs : s 0 = ⟨A,A,0⟩) (st : Step v k⁻¹ f m r 0)
    (hm : (m:ℚ) < r) (hr : r < m+1) (hw : Change v k x p Y e s m f w) :
    w.X = 0 ∧ w.V = 0 ∧ w.U = 0 := by
  have hx := frac_err (X := series.X) (u := pack e s) st hw.X
  have hv := frac_err (X := series.V) (u := pack e s) st hw.V
  have hu := frac_err (X := series.U) (u := pack e s) st hw.U
  have ha := l.na
  have h0 : 0 < r := lt_of_le_of_lt (by positivity) hm
  let a := state e A r w
  have hv' : w.V = ((r:ℂ)+1)*w.X := by
    have H := (fit l (w := w) hs st last hx hv hu rfl).riccati
    rw [zero_mul,zero_add] at H
    norm_num [Taylor.model,col,Model.ric,hom,spec,alpha,prev₁,prev₂,last,Spec.diff,Spec.pow,
      Spec.mul,J.const,J.eul,J.plus,J.times,J.sum,J.prod,val,state,Line.point,nil] at H
    apply mul_left_cancel₀ ha
    linear_combination H
  have hL : Triple.atC a (elim (.x 8)) = w := by
    simp [Triple.atC,elim,val,a,state,Line.point,← hv']
  have hc := fit l (w := w) hs st _ hx hv hu hL
  have hP : Taylor.model (col (elim (.x 8))) par = pencil := rfl
  have hq : (pencil.row 4 rowQ).val a = 0 := by
    have he := hc.vanish I.q_bound l.q
    rw [zero_mul,zero_add,hP] at he
    exact he
  have hC : (pencil.row 5 rowC).val a = 0 := by
    have he := hc.vanish I.c_bound l.C
    rw [zero_mul,zero_add,hP] at he
    exact he
  have he := Rule.check_ok q_lin a l.inv (by simp)
  have he' := Rule.check_ok c_lin a l.inv (by simp)
  rw [val_subF,hq,zero_sub,neg_eq_zero] at he
  rw [val_subF,hC,zero_sub,neg_eq_zero] at he'
  have ht : (r:ℂ)+2 ≠ 0 := by exact_mod_cast (show r+2 ≠ 0 by linarith)
  have hq' := qfree (r := r) hy
  have hC' := cfree h0 (by simpa using sub_ne_zero.mp (between hm hr 5)) hy
  norm_num only [qLin,cLin,val_sc,val_subF,val_sqF,tri,val_power,val,a,state,Line.point,alpha] at he he'
  have eq : (8*(r:ℂ)^2 + (-(20*r) + -40))*A^2 - r ≠ 0 := by
    convert hq' using 2; ring
  have ec : A^2*(8*(r:ℂ)^3 + (-(108*(r:ℂ)^2) + (360*r + -64))) + (29 - (r:ℂ)^2) ≠ 0 := by
    convert hC' using 2; ring
  simp [ha,ht,eq] at he
  simp [ha,ec] at he'
  exact ⟨he,by rw [hv',he,mul_zero],he'⟩

end
end QS.PressurePlace.LiftJet.Line.Mix
