module

public import QS.Proofs.AlgSignedLimitDirections
import Mathlib.Tactic.Ring

/-! First variations of the two signed jet recurrences. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

variable {R : Type} [Field R] [Algebra ℂ R] {K ε b w G : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {x g L X Y Z : ℂ} {p : Clock K E o} {s : Scale p ε L}
  (hb : Var s b x X) (hw : Var s w x (w₁ x L X))

include hb in
theorem var_δ {z : R} {a u : ℂ} (hz : Var s z a u) :
    Var s (vel E 1 b z) 0 ((1-x)*L*u) := by
  change Var s ((1-b)*E z) _ _
  simpa only [mul_zero,zero_add,mul_assoc] using ((Var.one s).sub hb).prod hz.diff

include hb hw

theorem var_p2 :
    Var s (jets (vel E 1 b) w w 2) (2*x^2) (p₂ x L X) := by
  rw [jets,jets_one,Nat.cast_one,one_mul]
  unfold p₂
  convert (var_δ hb hw).add ((hw.add hw).prod hw) using 1 <;> ring

theorem var_p3 :
    Var s (jets (vel E 1 b) w w 3) (6*x^3) (p₃ x L X) := by
  have hp := var_p2 hb hw
  rw [jets,Nat.cast_ofNat]
  unfold p₃
  convert (var_δ hb hp).add ((hw.add ((Var.num s 2).prod hw)).prod hp) using 1 <;> ring

variable (hh : Var s (radial E G) 2 (h₁ g L Y))

include hh

theorem var_r : Var s ((1-b)*radial E G-w) (r₀ x) (r₁ x g L X Y) := by
  unfold r₀ r₁
  convert (((Var.one s).sub hb).prod hh).sub hw using 1 <;> ring

theorem var_s2 :
    Var s (jets (vel E 1 b) w ((1-b)*radial E G-w) 2) ((r₀ x+x)*r₀ x) (s₂ x g L X Y) := by
  have hr := var_r hb hw hh
  rw [jets,jets_one,Nat.cast_one,one_mul]
  unfold s₂
  convert (var_δ hb hr).add ((hr.add hw).prod hr) using 1 <;> ring

theorem var_s3 :
    Var s (jets (vel E 1 b) w ((1-b)*radial E G-w) 3)
      ((r₀ x+2*x)*(r₀ x+x)*r₀ x) (s₃ x g L X Y) := by
  have hr := var_r hb hw hh
  have hs := var_s2 hb hw hh
  rw [jets,Nat.cast_ofNat]
  unfold s₃
  convert (var_δ hb hs).add ((hr.add ((Var.num s 2).prod hw)).prod hs) using 1 <;> ring


end

end QS.ParticularAlg.ConicEnd
