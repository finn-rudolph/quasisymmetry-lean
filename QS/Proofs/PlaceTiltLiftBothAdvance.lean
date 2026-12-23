module

public import QS.Proofs.PlaceTiltLiftTrackFit
public import QS.Proofs.PlaceTiltLiftBothStart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Any proposed Taylor series solving the three evolution equations
through order j agrees with the actual series through order j.
At the first discrepancy, only the homogeneous pencil remains. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {a e : ℕ → ℂ}
  {A S d : ℂ} {m : ℕ} {r : ℚ} {t : Triple ℂ} {T : Plan}

def tangent (t : Triple Formula) : Triple J :=
  ⟨⟨alpha,prev₁.X,prev₂.X,t.X⟩,⟨alpha,prev₁.V,prev₂.V,t.V⟩,
    ⟨spin,prev₁.U,prev₂.U,t.U⟩⟩

structure Candidate (e a : ℕ → ℂ) (A S : ℂ) (T : Plan) : Prop where
  param : Parameters e a T.param
  tilt : atC a T.X 0 = A
  speed : atC a T.V 0 = A
  spin : atC a T.U 0 = A*S

structure Solves (a : ℕ → ℂ) (T : Plan) (j : ℕ) : Prop where
  ric : atC a T.ric j = 0
  q : atC a (T.row 4 rowQ) j = 0
  c : atC a (T.row 5 rowC) j = 0

structure Close (v : Valuation F ℤᵐ⁰) (k x p Y : F) (a : ℕ → ℂ) (T : Plan) (m : ℕ) : Prop where
  tilt : v (k⁻¹*x - cut k⁻¹ a T.X m) < v (k⁻¹^m)
  speed : v (k⁻¹*(p-x) - cut k⁻¹ a T.V m) < v (k⁻¹^m)
  spin : v (k⁻¹*Y - cut k⁻¹ a T.U m) < v (k⁻¹^m)

theorem discrepancy (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (hr : 0 < r) (sol : Solves a T (m+1))
    (fit : Fit h v x p Y e f m r d a (point e A S r nil nil t) T (tangent last) par) :
    t.X = 0 ∧ t.V = 0 ∧ t.U = 0 := by
  have ha := l.na
  have hv : t.V = ((r:ℂ)+1)*t.X := by
    have hh := fit.riccati
    rw [sol.ric,mul_zero,zero_add] at hh
    norm_num [Model.ric,Taylor.model,tangent,hom,spec,alpha,spin,prev₁,prev₂,last,Spec.diff,
      Spec.pow,Spec.mul,J.const,J.eul,J.plus,J.times,J.sum,J.prod,val,par,I.param,point,nil] at hh
    apply mul_left_cancel₀ ha
    linear_combination hh
  let b := point e A S r nil nil t
  have hf : Fit h v x p Y e f m r d a b T (tangent (Bounded.elim (.x 8))) par := by
    refine ⟨fit.step,l.motion,rfl,fit.param,fit.lin,fit.X,⟨fit.V.head,?_⟩,fit.U⟩
    simpa [tangent,last,Bounded.elim,val,b,point,hv] using fit.V.bound
  have hq : (pencil.row 4 rowQ).val b = 0 := by
    have hh := hf.vanish I.q_bound l.q
    rw [sol.q,mul_zero,zero_add] at hh
    exact hh
  have hc : (pencil.row 5 rowC).val b = 0 := by
    have hh := hf.vanish I.c_bound l.C
    rw [sol.c,mul_zero,zero_add] at hh
    exact hh
  have he := Rule.check_ok q_lin b l.inv g.good
  have he' := Rule.check_ok c_lin b l.inv g.good
  rw [val,val_sc,hq,mul_zero,zero_add,val_sc,val,val] at he
  rw [val,val_sc,hc,mul_zero,zero_add,val_sc] at he'
  have ht : (r:ℂ)+2 ≠ 0 := by exact_mod_cast (show r+2 ≠ 0 by linarith)
  norm_num [ha,ht,alpha,b,point,val,qLin,cLin,val_sc,val_subF,tri,val_power] at he he'
  obtain ⟨hx,hu⟩ := invert hr g.s (X := t.X) (U := t.U)
    (by unfold P Q; linear_combination he)
    (by unfold B D; linear_combination he')
  exact ⟨hx,by rw [hv,hx,mul_zero],hu⟩

theorem advance (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (c : Candidate e a A S T) (sol : Solves a T (m+1))
    (prev : Close v k x p Y a T m) : Close v k x p Y a T (m+1) := by
  have improve {u : F} {X : Seq} (hh : v (u - cut k⁻¹ a X m) < v (k⁻¹^m)) :
      v (u - cut k⁻¹ a X (m+1)) < v (k⁻¹^m) := by
    have hz : v (k⁻¹^(m+1)) < v (k⁻¹^m) := by
      rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ l.nz))) l.sz
    rw [Taylor.cut,← sub_sub]
    exact v.map_sub_lt hh (smaller (l.place.const_le _) hz)
  obtain ⟨f,r,d,X,V,U,step,hx,hv,hu,what⟩ := choose h l.place l.nz l.sz (improve prev.tilt)
    (improve prev.speed) (improve prev.spin)
  have hr : 0 < r := by
    rcases what with hh | hh
    · rw [hh.2.2]; positivity
    · exact lt_of_le_of_lt (by positivity) hh.2.1
  rw [err step.nf] at hx hv hu
  have fit : Fit h v x p Y e f m r d a (point e A S r nil nil ⟨X,V,U⟩) T (tangent last) par :=
    ⟨step,l.motion,rfl,c.param,g.params l,
      ⟨c.tilt,by rw [← sub_sub]; exact hx⟩,⟨c.speed,by rw [← sub_sub]; exact hv⟩,
      ⟨c.spin,by rw [← sub_sub]; exact hu⟩⟩
  have hh : X = 0 ∧ V = 0 ∧ U = 0 := discrepancy g l hr sol fit
  obtain ⟨_,rfl,_⟩ := what.resolve_right (fun hs => hs.2.2.2 hh)
  obtain ⟨rfl,rfl,rfl⟩ := hh
  simp only [map_zero,zero_mul,sub_zero] at hx hv hu
  exact ⟨hx,hv,hu⟩

end
end QS.PressurePlace.LiftJet.Line.Both
