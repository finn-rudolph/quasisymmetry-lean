module

public import QS.Proofs.PlaceTiltLiftBothAdvance
import Mathlib.Tactic.Ring

/-! Reading a compatibility condition on the now certified series.
The zero error column contributes nothing to any row. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

open Formula Cert Face Rows Taylor
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k} {a e : ℕ → ℂ}
  {A S d : ℂ} {m : ℕ} {r : ℚ} {t : Triple ℂ} {T : Plan}

private theorem zero_pencil (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    {P : CPoly} {D : ℤ} (hg : Spec.goodRow Taylor.W D P = true)
    (he : eval (jet h x p Y e) P = 0) (r : ℚ) :
    ((Taylor.model (tangent last) par).row D P).val (point e A S r nil nil nil) = 0 := by
  let b := point e A S r nil nil nil
  have act : Spec.Action h k⁻¹ hom b (fun _ u => u.d = 0) := by
    refine ⟨fun _ => rfl,?_,?_,?_,fun h => h,?_⟩
    · intro _ _ X Y hx hy; simp [Four.plus,hx,hy]
    · intro _ _ X Y hx hy; simp [Four.times,hom,spec,val,hx,hy]
    · intro _ X hx; simp [Four.eul,hx]
    · simp [J.atC,hom,spec,val]
  have fit : Model.Fit h x p Y (Taylor.model (tangent last) par) b e (fun _ u => u.d = 0) :=
    ⟨l.motion,act,fun _ _ => rfl,g.params l,rfl,rfl,rfl⟩
  exact fit.vanish hg he

theorem Close.vanish (g : Ratio A S) (l : Base h v x p Y e A (A*S))
    (c : Candidate e a A S T) (j : Close v k x p Y a T (m+1))
    {P : CPoly} {D : ℤ} (hg : Spec.goodRow Taylor.W D P = true)
    (he : eval (jet h x p Y e) P = 0) : atC a (T.row D P) (m+1) = 0 := by
  let z := k⁻¹
  let r := ord v (z^(m+1)) / ord v z
  let b := point e A S r nil nil nil
  have nz : z ≠ 0 := l.nz
  have nf := pow_ne_zero (m+1) nz
  have st : Step v z (z^(m+1)) m r 1 := by
    refine ⟨l.place,l.nz,l.sz,nf,?_,?_,rfl⟩
    · rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) l.sz
    rw [div_self nf]; simp [HasLimit]
  have fit : Fit h v x p Y e (z^(m+1)) m r 1 a b T (tangent last) par := by
    refine ⟨st,l.motion,rfl,c.param,g.params l,⟨c.tilt,?_⟩,⟨c.speed,?_⟩,⟨c.spin,?_⟩⟩
    · simpa [tangent,last,val,b,point,nil,z] using j.tilt
    · simpa [tangent,last,val,b,point,nil,z] using j.speed
    · simpa [tangent,last,val,b,point,nil,z] using j.spin
  have hh := fit.vanish hg he
  rw [zero_pencil g l hg he r,add_zero,one_mul] at hh
  exact hh

theorem Close.change {b : ℕ → ℂ} {U : Plan} (j : Close v k x p Y a T m)
    (hx : ∀ i ≤ m, atC a T.X i = atC b U.X i)
    (hv : ∀ i ≤ m, atC a T.V i = atC b U.V i)
    (hy : ∀ i ≤ m, atC a T.U i = atC b U.U i) :
    Close v k x p Y b U m := by
  constructor
  · rw [← cut_congr hx]; exact j.tilt
  · rw [← cut_congr hv]; exact j.speed
  · rw [← cut_congr hy]; exact j.spin

theorem Close.first (c : Candidate e a A S T)
    (j : Chart h v x p Y e 0 0 k⁻¹ A (A*S) nil nil (firstJet e S) 1 1 0 0)
    (hx : atC a T.X 1 = (firstJet e S).X)
    (hv : atC a T.V 1 = (firstJet e S).V)
    (hy : atC a T.U 1 = (firstJet e S).U) : Close v k x p Y a T 1 := by
  constructor
  · simpa [Taylor.cut,c.tilt,hx,Rep,vec] using j.tilt
  · simpa [Taylor.cut,c.speed,hv,Rep,vec] using j.speed
  · simpa [Taylor.cut,c.spin,hy,Rep,vec] using j.spin

end
end QS.PressurePlace.LiftJet.Line.Both
