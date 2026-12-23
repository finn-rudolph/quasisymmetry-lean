module

public import QS.Lib.ClockSpinDifference
import Mathlib.Tactic.NormNum

/-! Assemble the slow signature constraint and the two estimates
uniformly at the ends. Each end may choose its own t. -/

public section

namespace QS.ClockCurve.Curve.SpinJet

open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u}

theorem slow_end (h : u.Slow) (hk : w.o u.k < 0) :
    ∃ t a b x y z, SlowJet w t a b x y z := by
  obtain ⟨t,ht⟩ := start h hk
  obtain ⟨a,b,x,y,z,hj⟩ := ht.recover
  exact ⟨t,a,b,x,y,z,ht,hj⟩

theorem estimates (h : u.Slow) (hp : ∀ w : EndPlace u, w.o u.k < 0) :
    196*(u.d.profiles.b 2 0 : ℂ) = -(70*u.W+160*u.d₀-932) ∧
    ∃ B, u.SpinTop (-2/3) (-u.n^2/9) (v₀ u) B := by
  obtain ⟨_,_,_,_,_,_,hj⟩ := slow_end h (hp (Classical.choice u.infinity))
  refine ⟨hj.first.2.2,center u,by norm_num,?_,?_,?_,real_v₀ u,realCenter u,?_,?_⟩
  · exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 u.nn)) (by norm_num)
  · rw [map_div₀,map_neg,map_ofNat,map_ofNat]
  · rw [map_div₀,map_neg,map_pow,u.n_conj,map_ofNat]
  · intro w
    obtain ⟨_,_,_,_,_,_,hw⟩ := slow_end h (hp w)
    exact hw.J2
  intro w
  obtain ⟨_,_,_,_,_,_,hw⟩ := slow_end h (hp w)
  exact hw.J3

end QS.ClockCurve.Curve.SpinJet
