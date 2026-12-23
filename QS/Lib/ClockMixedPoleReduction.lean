module

public import QS.Lib.ClockMixedPoleClean
public import QS.Lib.ClockMixedPoleRescaleH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Complete the reduction from the logarithmic lift to coefficient
identities of bounded degree with complex, algebraic parameters. -/

public section

namespace QS.ClockCurve.Curve.Mixed.Transform

open Polynomial (X C)
open scoped ComplexConjugate

variable {s : Parameters} {a b : ℂ} {m : ℕ} {j : JetData}

theorem starts {p : Polynomial ℂ} {x y : ℂ} (s : Parameters) (hp : JetData.Starts p x y) :
    JetData.Starts (pull s p) x (y*(-s.r)) := by
  simp only [JetData.Starts,coeff,hp.1,hp.2,pow_zero,pow_one,mul_one,and_self]

theorem check (v : s.Valid) (ha : conj a = a) (hb : conj b = b)
    (ht : JetData.Test s j a b m) : Scaled.Check s.scale (move s j) a b m := by
  have hn := v.nn
  have hr := v.nr
  have hv := v.nt
  refine ⟨hn,v.ng,v.spin,short s ht.short,?_,?_,?_,?_,?_,?_,?_,
    row_dvd v clean_Q ht.Q,row_dvd v clean_C ht.C₃,row_dvd v clean_M ht.M⟩
  · have hh := starts s ht.x
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [Parameters.base]
    change _ = -2*Complex.I*s.n
    field_simp
  · have hh := starts s ht.p
    rw [p_eq] at hh
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [Parameters.base]
    change _ = Complex.I*s.n*(s.L-2)
    field_simp
  · have hh := starts s ht.y
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [Parameters.base]
    change _ = s.t*(2-s.L)
    field_simp
  · have hh := starts s ht.z
    change JetData.Starts (C (-s.r)*pull s j.Z) (s.n/s.t) (s.L*(s.n/s.t))
    constructor
    · rw [Polynomial.coeff_C_mul,hh.1,Parameters.base]
      field_simp
    · rw [Polynomial.coeff_C_mul,hh.2,Parameters.base]
      field_simp
  · rw [← ric]
    exact carry s ht.riccati
  · rw [link]
    exact dvd_mul_of_dvd_right (carry s ht.phase) _
  · rw [← rel_eq v ha hb]
    exact carry s ht.H

end QS.ClockCurve.Curve.Mixed.Transform
