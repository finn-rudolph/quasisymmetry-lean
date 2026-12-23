module

public import QS.Lib.LargeTiltEndpointUnique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The angular arc has one free scalar, including zero. Matching it at
the four free coefficients suffices in every order by Endpoint.unique.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint

open PowerSeries Series

noncomputable section

variable {K : Type} [Field K] {r : Seed K}

def model (r : Seed K) : Frame (PowerSeries K) :=
  ⟨0, 0, -1, C r.j * (-1-2*monomial 3 r.B), C r.j * (-1+monomial 3 r.B), C r.Y, 0, 0⟩

def angular (r : Seed K) : Axis → PowerSeries K :=
  point (model r) (C r.d) (C r.h) (-32*(monomial 3 r.B)^2)

theorem Valid.profile_series (g : Valid r) : C r.d * C r.Y = -12 := by
  rw [← map_mul,g.profile,map_neg,map_ofNat]

theorem angular_matches (g : Valid r)
    (a : r.A = 0) (t : r.T = 0) (w : r.W = -32*r.B^2) : Matches r (angular r) := by
  constructor
  · intro i
    have hb : constantCoeff (monomial 3 r.B) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right (by decide)]
    cases i <;> simp [Seed.base,angular,model,point,hb]
  · simp [angular,point,model,a]
  · simp only [angular,point,model,coeff_C_mul,map_add,map_neg,coeff_one,
      coeff_monomial_same]
    simp
    linear_combination -r.B*g.sign
  · simp [angular,point,model,t]
  · simp only [angular,point,neg_mul,map_neg,coeff_ofNat_mul,sq,monomial_mul_monomial,
      show 3+3=6 by decide,coeff_monomial_same,w]

theorem angular_flow (g : Valid r) (n : ℕ) : Flow (angular r) n := by
  apply flow_of_laws
  · intro k; simp [model]
  · intro k; simp [model]
  · have eq : (model r).radial (C r.d) = 0 := by
      simp only [model,Frame.radial]
      linear_combination -g.profile_series
    intro k
    rw [eq]
    by_cases h : k = 0 <;> simp [model,coeff_one,h]
  · intro k
    simp only [model,map_sub,coeff_C_mul,map_add,map_neg,coeff_one,coeff_ofNat_mul,
      coeff_monomial,Nat.cast_one]
    split_ifs <;> subst_vars <;> first | contradiction | push_cast; ring
  · have eq : (model r).spin (C r.d) = 16*((model r).b-(model r).s) := by
      simp only [model,Frame.spin,mul_zero,zero_mul,zero_add,add_zero,sub_zero,
        zero_pow (by decide : 2 ≠ 0)]
      linear_combination 8*(C r.j * (-1-2*monomial 3 r.B))*g.profile_series
    intro k
    rw [eq]
    simp only [model,coeff_ofNat_mul,map_sub,coeff_C_mul,map_add,map_neg,coeff_one,
      coeff_monomial,Nat.cast_ofNat]
    split_ifs <;> subst_vars <;> first | contradiction | push_cast; ring
  · intro k
    have e : 2*((model r).u-1-(model r).a)*(model r).y = 0 := by simp [model]
    rw [e]
    by_cases h : k = 0 <;> simp [model,coeff_C,h]
  intro k
  rw [show 4*(model r).u-5-2*(model r).a = -3 by simp [model]; ring]
  simp only [neg_mul,map_neg,coeff_ofNat_mul,sq,monomial_mul_monomial,coeff_monomial,
    Nat.cast_one]
  split_ifs <;> subst_vars <;> push_cast <;> ring

theorem finish [CharZero K] (g : Valid r) {p : Frame (PowerSeries K)} {w : PowerSeries K}
    (m : Matches r (point p (C r.d) (C r.h) w))
    (f : ∀ n, Flow (point p (C r.d) (C r.h) w) n)
    (a : r.A = 0) (t : r.T = 0) (hw : r.W = -32*r.B^2) :
    Edge p r.j r.d w (monomial 3 r.B) := by
  have he (i : Axis) : point p (C r.d) (C r.h) w i = angular r i := by
    ext n
    exact unique g m (angular_matches g a t hw) (fun k _ => f k)
      (fun k _ => angular_flow g k) i
  refine ⟨he .u, he .v, he .a, he .b, he .s, ?_, he .w⟩
  rw [show p.y = C r.Y from he .y]
  exact g.profile_series

end
end QS.LargeTilt.Endpoint
