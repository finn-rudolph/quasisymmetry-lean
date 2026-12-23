module

public import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Eliminate the growing first oscillator without choosing a sign of j.
Here X=k²x, A=k⁶a and E=X²+N², with N either n or zero. -/

public section

namespace QS.ClockCurve.Ray

open ActiveClock MomentField

variable {K : Type*} [Field K] {o : K → ℚ} {t : ℚ}

theorem impact (ho : IsOrder o) (htwo : OrdGe o 2 0)
    {X A N M : K} (hX : OrdGe o X t) (hA : OrdGe o A (5*t)) (hN : OrdGe o N t)
    (hM : M ≠ 0) (hm : o M = 0)
    (hQ : Higher o ((X^2+N^2)^3 + 2*X*(M*A)) (6*t))
    (hT : Higher o ((X*(X^2+N^2)^2+M*A)^2 + N^2*(X^2+N^2)^4) (10*t)) :
    Higher o (X^2 + N^2) (2*t) ∧ Higher o A (5*t) := by
  let E := X^2+N^2
  let F := X*E^2+M*A
  have hx : OrdGe o (X^2) (2*t) := by simpa using ho.ge_pow hX 2
  have hn : OrdGe o (N^2) (2*t) := by simpa using ho.ge_pow hN 2
  have he : OrdGe o E (2*t) := ho.ge_add hx hn
  have he₂ : OrdGe o (E^2) (4*t) := by
    convert ho.ge_pow he 2 using 1
    push_cast
    ring
  have hf : OrdGe o F (5*t) := by
    apply ho.ge_add
    · convert ho.ge_mul hX he₂ using 1
      ring
    · simpa only [zero_add] using ho.ge_mul (OrdGe.of_eq hm) hA
  have hB : OrdGe o (2*X*F+(X^2-N^2)*E^2) (6*t) := by
    apply ho.ge_add
    · convert ho.ge_mul (ho.ge_mul htwo hX) hf using 1
      ring
    · convert ho.ge_mul (ho.ge_sub hx hn) he₂ using 1
      ring
  have hs : Higher o E (2*t) := by
    apply Higher.root ho (by decide : 0 < 6)
    have h₁ := hT.mul_ge ho (ho.ge_mul (ho.ge_mul htwo htwo) hx)
    have h₂ := hQ.mul_ge ho hB
    rw [show 10*t+(0+0+2*t) = 6*t+6*t by ring] at h₁
    convert h₁.sub ho h₂ using 1
    · unfold F E
      ring
    · push_cast
      ring
  have hv : Higher o F (5*t) := by
    apply Higher.root ho (by decide : 0 < 2)
    have h₁ := (hs.pow ho (by decide : 0 < 4)).mul_ge ho hn
    rw [show (↑(4:ℕ):ℚ)*(2*t)+2*t = 10*t by norm_num; ring] at h₁
    convert hT.sub ho h₁ using 1
    · unfold F E
      ring
    · push_cast
      ring
  refine ⟨hs, Higher.cancel ho hM hm ?_⟩
  have h₁ := (hs.pow ho (by decide : 0 < 2)).mul_ge ho hX
  rw [show (↑(2:ℕ):ℚ)*(2*t)+t = 5*t by norm_num; ring] at h₁
  convert hv.sub ho h₁ using 1
  unfold F
  ring

end QS.ClockCurve.Ray
