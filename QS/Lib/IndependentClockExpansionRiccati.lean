module

public import QS.Lib.IndependentClockExpansionRecursion
import Mathlib.Tactic.Ring

/-! Solve Riccati for the moving tilt. We work directly in normalized
tilt X, so the scalar coefficient at H degree a is a·(X₀-U₀)-2X₀.
There is no need to divide the equation by the square of the clock. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open PowerSeries

noncomputable section

variable {R : Type} [CommRing R]

def Varies (f : PowerSeries R → PowerSeries R) : Prop :=
  ∀ n : ℕ, ∀ v w, X^n ∣ v-w → X^(n+1) ∣ f v-f w

theorem Varies.mul {f g : PowerSeries R → PowerSeries R} (hf : Varies f) (hg : Varies g) :
    Varies (fun v => f v*g v) := by
  intro n v w hw
  rw [show f v*g v-f w*g w = (f v-f w)*g v+f w*(g v-g w) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (hf n _ _ hw) _) (dvd_mul_of_dvd_right (hg n _ _ hw) _)

theorem Varies.sub {f g : PowerSeries R → PowerSeries R} (hf : Varies f) (hg : Varies g) :
    Varies (fun v => f v-g v) := by
  intro n v w hw
  rw [sub_sub_sub_comm]
  exact dvd_sub (hf n _ _ hw) (hg n _ _ hw)

theorem Varies.higher {f g : PowerSeries R → PowerSeries R} (hf : Varies f) (hg : Varies g)
    (hf₀ : ∀ v, X ∣ f v) (hg₀ : ∀ v, X ∣ g v) (n : ℕ) {v w} (hw : X^n ∣ v-w) :
    X^(n+2) ∣ f v*g v - f w*g w := by
  rw [show f v*g v-f w*g w = (f v-f w)*g v+f w*(g v-g w) by ring]
  exact dvd_add (by rw [pow_succ];exact mul_dvd_mul (hf n _ _ hw) (hg₀ v))
    (by rw [pow_succ'];exact mul_dvd_mul (hf₀ w) (hg n _ _ hw))

theorem variable_varies : Varies (R := R) (fun v => X*v) := by
  intro n v w hw
  rw [← mul_sub,pow_succ']
  exact mul_dvd_mul (dvd_refl X) hw

variable {M : Type} [Field M] [CharZero M]

theorem solve_tilt_riccati (e b : ℕ) (he : 0 < e) (hb : 0 < b)
    (A T : World M → World M) (hA : Varies A) (hT : Varies T)
    (a x : PowerSeries M)
    (h₀ : ∀ v, constantCoeff (A v) = Polynomial.C (HahnSeries.ofPowerSeries ℤ M a))
    (hx : ∀ v, motion e b (A v) (embed (HahnSeries.ofPowerSeries ℤ M x)) =
      embed (HahnSeries.ofPowerSeries ℤ M x)^2-1) :
    ∃ v, let Xv := embed (HahnSeries.ofPowerSeries ℤ M x)+X*v
         motion e b (A v) Xv = Xv^2-1+(X^e)^4-X^e*T v := by
  let A₀ := embed (HahnSeries.ofPowerSeries ℤ M a)
  let X₀ := embed (HahnSeries.ofPowerSeries ℤ M x)
  let W := fun v : World M => X*v
  let F := fun v => W v*W v+(X^e)^4-X^e*T v-(A v-A₀)*weight e (W v)
  have hw : Varies W := variable_varies
  have hw₀ (v) : X ∣ W v := dvd_mul_right _ _
  have ha : Varies (fun v => A v-A₀) := by
    intro n v w hv
    rw [sub_sub_sub_cancel_right]
    exact hA n _ _ hv
  have ha₀ (v) : X ∣ A v-A₀ := by
    rw [X_dvd_iff,map_sub,h₀,sub_eq_zero]
    exact (constantCoeff_C _).symm
  have hd : Varies (fun v => weight e (W v)) := by
    intro n v w hv
    rw [← weight_sub]
    exact weight_bound _ _ (hw _ _ _ hv)
  have hF (n : ℕ) (v w) (hv : X^n ∣ v-w) : X^(n+2) ∣ F v-F w := by
    rw [show F v-F w =
      (W v*W v-W w*W w - X^e*(T v-T w)) -
      ((A v-A₀)*weight e (W v)-(A w-A₀)*weight e (W w)) by unfold F; ring]
    refine dvd_sub (dvd_sub (hw.higher hw hw₀ hw₀ n hv) ?_)
      (ha.higher hd ha₀ (fun _ => weight_dvd _ _) n hv)
    rw [pow_succ']
    exact mul_dvd_mul (dvd_pow_self _ he.ne') (hT _ _ _ hv)
  have hF₀ (v) : constantCoeff (F v) = 0 := by
    simp [F,W,h₀,A₀,embed,he.ne']
  obtain ⟨v,hv⟩ := recursion e b hb a (2*x) F hF₀ hF
  have hB : embed (HahnSeries.ofPowerSeries ℤ M (2*x)) = 2*X₀ := by
    simp only [embed,X₀,map_mul,map_ofNat]
  rw [hB] at hv
  change motion e b A₀ (W v) - 2*X₀*W v = F v at hv
  refine ⟨v,?_⟩
  change motion e b (A v) (X₀+W v) = _
  rw [(motion_rule _ _ _).add,show motion e b (A v) X₀ = X₀^2-1 from hx v]
  have hc : motion e b (A v) (W v) =
      motion e b A₀ (W v) + (A v-A₀)*weight e (W v) := by unfold motion; ring
  rw [hc,sub_eq_iff_eq_add.mp hv]
  change _ = (X₀+W v)^2-1+(X^e)^4-X^e*T v
  unfold F
  ring

end
end QS.ClockExclusion.Expansion
