module

public import QS.Proofs.TransverseAlgDet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Use only one reduced residual above order seven. Multiply it by t² and by Z, and apply the
monic relation again. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast


noncomputable section

variable {F : Type} [Field F]

open Polynomial

variable [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  {t Z R H : F}

theorem tower_real (x : ℝ) : algebraMap ℝ F x = algebraMap ℂ F (x : ℂ) :=
  IsScalarTower.algebraMap_apply ℝ ℂ F x

theorem Weight.pow {n : ℚ} {a : F} (h : Weight t Z H n a) (i : ℕ) :
    Weight t Z H (n*i) (a^i) := by
  induction i with
  | zero => simpa using (Weight.const (F := F) (t := t) (Z := Z) (H := H) 1)
  | succ i ih => simpa [pow_succ,mul_add] using ih.mul h

theorem Weight.real (c : ℝ) : Weight t Z H 0 (algebraMap ℝ F c) := by
  rw [IsScalarTower.algebraMap_apply ℝ ℂ F]
  exact .const _

theorem Weight.term (t Z H : F) (c : ℝ) (i j k : ℕ) (d : ℚ) (hd : i+2*(j:ℚ)-k ≤ d) :
    Weight t Z H d (algebraMap ℝ F c * t^i * Z^j * H^k) :=
  ((((Weight.real c).mul (.pow .spin i)).mul (.pow .speed j)).mul (.pow .fourth k)).mono
    (by linarith)

theorem Weight.neg {n : ℚ} {a : F} (h : Weight t Z H n a) : Weight t Z H n (-a) := by
  simpa using (Weight.const (-1)).mul h

theorem Weight.sub {n : ℚ} {a b : F} (h : Weight t Z H n a) (f : Weight t Z H n b) :
    Weight t Z H n (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add f.neg

/-- At d=0 or d=−7/8, the leading quadratic is
Z²−p t² Z−q t⁴. The reduced ninth comparison starts with
a t³ Z+b t⁵. Their binary resultant suffices. -/
theorem combine {a b p q : ℝ}
    (det : a*(a*q) - b*(a*p+b) ≠ 0)
    (low : Weight t Z H 3 (Z^2-algebraMap ℝ F p*t^2*Z-algebraMap ℝ F q*t^4))
    (row : Weight t Z H 4 (algebraMap ℝ F a*t^3*Z+algebraMap ℝ F b*t^5)) :
    ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
      Weight t Z H 6 (algebraMap ℂ F a*t^5*Z + algebraMap ℂ F b*t^7) ∧
      Weight t Z H 6 (algebraMap ℂ F c*t^5*Z + algebraMap ℂ F d*t^7) := by
  refine ⟨a,b,↑(a*p+b),↑(a*q),?_,?_,?_⟩
  · exact_mod_cast det
  · have u := row.mul (.pow .spin 2)
    simp only [tower_real] at u
    convert u using 1 <;> norm_num <;> ring
  have u : Weight t Z H 6 ((algebraMap ℝ F a*t^3*Z+algebraMap ℝ F b*t^5)*Z) :=
    (row.mul .speed).mono (by norm_num)
  have v := ((Weight.real a).mul (.pow .spin 3)).mul low
  have k := u.sub (v.mono (by norm_num))
  simp only [tower_real] at k
  simp only [Complex.ofReal_mul,Complex.ofReal_add,map_mul,map_add]
  convert k using 1
  ring

private def cubic (a b c d : ℝ) : ℂ[X] :=
  C (a : ℂ)*X^3 + C (b : ℂ)*X^2 + C (c : ℂ)*X + C (d : ℂ)

private def quadratic (a b c : ℝ) : ℂ[X] :=
  C (a : ℂ)*X^2 + C (b : ℂ)*X + C (c : ℂ)

private def quartic (a b c d e : ℝ) : ℂ[X] :=
  C (a : ℂ)*X^4 + cubic b c d e

theorem linear_third {a b c d e f : ℝ}
    (h : R = (algebraMap ℝ F a*t + algebraMap ℝ F b)*Z +
      (algebraMap ℝ F c*t^3 + algebraMap ℝ F d*t^2 + algebraMap ℝ F e*t +
       algebraMap ℝ F f)) :
    ∃ u v : ℂ[X], R = aeval t u * Z + aeval t v := by
  refine ⟨C (a : ℂ)*X+C (b : ℂ),cubic c d e f,?_⟩
  simpa only [cubic,map_add,map_mul,map_pow,aeval_C,aeval_X,
    tower_real] using h

theorem quadratic_second {a b c d e f g h : ℝ}
    (r : Z^2 =
      (algebraMap ℝ F a*t^2 + algebraMap ℝ F b*t + algebraMap ℝ F c)*Z +
      (algebraMap ℝ F d*t^4 + (algebraMap ℝ F e*t^3 + algebraMap ℝ F f*t^2 +
       algebraMap ℝ F g*t + algebraMap ℝ F h))) :
    ∃ u v : ℂ[X], u.natDegree ≤ 2 ∧ v.natDegree ≤ 4 ∧
      Z^2 = aeval t u * Z + aeval t v := by
  refine ⟨quadratic a b c,quartic d e f g h,?_,?_,?_⟩
  · unfold quadratic
    compute_degree!
  · unfold quartic cubic
    compute_degree!
  simpa only [quadratic,quartic,cubic,map_add,map_mul,map_pow,aeval_C,aeval_X,
    tower_real] using r

theorem linear_fourth {a b : ℝ}
    (e : (t + algebraMap ℝ F a) * H = algebraMap ℝ F b) :
    ∃ x y : ℂ, (t + algebraMap ℂ F x) * H = algebraMap ℂ F y := by
  refine ⟨a,b,?_⟩
  simpa only [tower_real] using e

end

end QS.RankTransverse.V.Fast
