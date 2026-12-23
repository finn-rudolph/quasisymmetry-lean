module

public import QS.Lib.ClockMixedPoleTransform
import Mathlib.Tactic.Ring

/-! The two reflected harmonics have factors E and E² after the
coordinate change, even for complex r. -/

public section

namespace QS.ClockCurve.Curve.Mixed.Transform

open Polynomial (X C)
open scoped ComplexConjugate

variable {s : Parameters} {a b : ℂ}

theorem laurent_eq (v : s.Valid) (ha : conj a = a) (hb : conj b = b) :
    pull s (JetData.laurent s a b) = C (-s.r)^2*s.scale.H a b := by
  have ht : s.top a = s.scale.top a*s.r^2 := rfl
  have hn : s.next a b = -s.scale.next a b*s.r := by
    rw [Scaled.next,neg_neg]
    rfl
  have h₀ : conj (s.scale.top a) = s.scale.top a := by
    change conj (s.g^2-a*s.g) = s.g^2-a*s.g
    rw [map_sub,map_pow,map_mul,ha,v.rg]
  have h₁ : conj (s.scale.next a b) = s.scale.next a b := by
    simp only [Scaled.next,map_neg,map_sub,map_mul,map_pow,map_one,map_ofNat,
      show s.scale.g = s.g from rfl,show s.scale.L = s.L from rfl,v.rg,v.rL,ha,hb]
  simp only [JetData.laurent,Scaled.H,map_add,map_mul,map_pow,map_neg,ht,hn,h₀,h₁,
    num,var,show s.scale.E = s.r*conj s.r from rfl,show s.scale.h₀ = s.h₀ from rfl]
  ring

theorem rel_eq (v : s.Valid) (ha : conj a = a) (hb : conj b = b) (j : JetData) :
    pull s (j.relation s a b) = s.scale.relation (move s j) a b := by
  simp only [JetData.relation,Scaled.relation,map_sub,map_add,map_mul,map_pow,map_one,
    num,p_eq,h,laurent_eq v ha hb,show s.scale.n = s.n from rfl]
  change _ - (pull s j.Z)^2*(C (-s.r)^2*s.scale.H a b) =
    _ - (C (-s.r)*pull s j.Z)^2*s.scale.H a b
  rw [mul_pow (C (-s.r)),mul_assoc (C (-s.r)^2),mul_left_comm ((pull s j.Z)^2)]
  rfl

end QS.ClockCurve.Curve.Mixed.Transform
