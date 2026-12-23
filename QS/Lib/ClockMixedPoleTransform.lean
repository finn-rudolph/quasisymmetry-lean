module

public import QS.Lib.ClockMixedPoleProfile
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Composition by X ↦ -rX intertwines the Euler derivations.
In particular no derivative consumes an extra Taylor coefficient. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open Polynomial (X C)

noncomputable section

def pull (s : Parameters) := Polynomial.compRingHom (C (-s.r)*X)
def move (s : Parameters) (j : JetData) : JetData :=
  ⟨pull s j.x, pull s j.P, pull s j.y, C (-s.r)*pull s j.Z⟩

namespace Transform

variable {p : Polynomial ℂ} {s : Parameters} {j : JetData} {m : ℕ}

theorem num (s : Parameters) (a : ℂ) : pull s (C a) = C a :=
  Polynomial.C_comp

theorem var (s : Parameters) : pull s X = C (-s.r)*X :=
  Polynomial.X_comp

theorem coeff (s : Parameters) (p : Polynomial ℂ) (i : ℕ) :
    (pull s p).coeff i = p.coeff i * (-s.r)^i := by
  rw [pull,Polynomial.coe_compRingHom_apply,Polynomial.comp_C_mul_X_coeff]

theorem shortAux (s : Parameters) (hp : p.natDegree ≤ m) : (pull s p).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at *
  intro i hi
  rw [coeff,hp i hi,zero_mul]

theorem short (s : Parameters) (hj : j.Short m) : (move s j).Short m :=
  ⟨shortAux s hj.1,shortAux s hj.2.1,shortAux s hj.2.2.1,
    (Polynomial.natDegree_C_mul_le _ _).trans (shortAux s hj.2.2.2)⟩

theorem carry (s : Parameters) (h : X^m ∣ p) : X^m ∣ pull s p := by
  rw [Polynomial.X_pow_dvd_iff] at *
  intro i hi
  rw [coeff,h i hi,zero_mul]

theorem flow (s : Parameters) (p : Polynomial ℂ) : pull s (s.D p) = s.scale.base.D (pull s p) := by
  change pull s (C (-Complex.I*s.n)*X*Polynomial.derivative p) =
    C (-Complex.I*s.n)*X*Polynomial.derivative (pull s p)
  rw [map_mul,map_mul,num,var,pull,Polynomial.coe_compRingHom_apply,
    Polynomial.coe_compRingHom_apply,Polynomial.derivative_comp]
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,Polynomial.derivative_X]
  ring

theorem h (s : Parameters) (j : JetData) : pull s j.h = (move s j).h := by
  rw [JetData.h,map_mul,var,JetData.h,move]
  dsimp only
  ring

theorem p_eq (s : Parameters) (j : JetData) : pull s j.p = (move s j).p := map_add _ _ _

theorem ric (s : Parameters) (j : JetData) : pull s (j.ric s) = (move s j).ric s.scale.base := by
  simp only [JetData.ric,map_sub,map_add,map_mul,map_pow,map_one,flow,num,h]
  rfl

theorem link (s : Parameters) (j : JetData) :
    (move s j).link s.scale.base = C (-s.r)*pull s (j.link s) := by
  simp only [JetData.link,map_sub,map_add,map_mul,flow,num]
  change s.scale.base.D (C (-s.r)*pull s j.Z)+pull s j.P*(C (-s.r)*pull s j.Z)-
    C Complex.I*C s.n*(C (-s.r)*pull s j.Z) = _
  rw [Parameters.D,Polynomial.derivative_mul,Polynomial.derivative_C,Parameters.D]
  ring

theorem pIter (s : Parameters) (j : JetData) (i : ℕ) :
    pull s (s.D^[i] j.p) = s.scale.base.D^[i] (move s j).p := by
  induction i with
  | zero => exact p_eq s j
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',flow,ih]

theorem yIter (s : Parameters) (j : JetData) (i : ℕ) :
    pull s ((j.dy s)^[i] j.y) = ((move s j).dy s.scale.base)^[i] (move s j).y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change pull s (s.D _ + j.P * _) = s.scale.base.D _ + pull s j.P * _
    rw [map_add,map_mul,flow,ih]

theorem basic (s : Parameters) (j : JetData) {i : ℕ} (hi : i < 19) :
    pull s (j.slots s i) = (move s j).slots s.scale.base i := by
  rw [JetData.slots,JetData.slots]
  split_ifs <;> first | exact map_one _ | exact num _ _ | exact pIter _ _ _ |
    exact yIter _ _ _ | rfl

end Transform
end
end QS.ClockCurve.Curve.Mixed
