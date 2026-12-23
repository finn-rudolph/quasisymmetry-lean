module

public import QS.Lib.ParticularAlgNil
public import QS.Lib.ParticularAlgConstants
import Mathlib.Tactic.Ring

/-! Exclusion of a degree-one or degree-three angular branch on
z=0 in the completed fast surface. Only nondivisibility of one
homogeneous projection in the graded ring is needed. -/

@[expose] public section

namespace QS.ParticularAlg

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- Constants of the affine parts are arbitrary. The factor e represents S times n. Multiplying
the second equation by five exposes the integral coefficients supplied by the comparison. -/
structure FastEquations (R H N : K) (e a b d A B D : ℂ) : Prop where
  nonzero : e ≠ 0
  m8 : 36 * algebraMap ℂ K e * R^2 - 12 * R * H +
    algebraMap ℂ K a * R + algebraMap ℂ K b * H + algebraMap ℂ K d = 0
  n7 : 5 * N = 544 * algebraMap ℂ K e * R^2 - 192 * R * H +
    5 * (algebraMap ℂ K A * R + algebraMap ℂ K B * H + algebraMap ℂ K D)

namespace Fast

open HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {N : ℂ⸨X⸩} {E : Expansion N F}
  {X U : F⸨X⸩} {t Z R : F} {O : Subalgebra ℂ F⸨X⸩}

/-- The curve requires z t or z³ R to survive restriction. -/
structure Angular (O : Subalgebra ℂ F⸨X⸩) (t Z R : F) : Prop where
  z : single (1:ℤ) 1 ∈ O
  second : single (2:ℤ) Z ∈ O
  leading : ¬ ((∃ a ∈ O, single (1:ℤ) t = single 1 1 * a) ∧
    (∃ b ∈ O, single (3:ℤ) R = single 1 1 * b))

theorem Angular.excludes (h : Angular O t Z R) (ht : ∃ c : ℂ, algebraMap ℂ F c = t)
    (hr : ∃ a b : ℂ, R = algebraMap ℂ F a * Z + algebraMap ℂ F b) : False := by
  obtain ⟨c,rfl⟩ := ht
  obtain ⟨a,b,rfl⟩ := hr
  apply h.leading
  refine ⟨⟨_, O.algebraMap_mem c, ?_⟩,
    ⟨_, add_mem (mul_mem (O.algebraMap_mem a) h.second)
      (mul_mem (O.algebraMap_mem b) (mul_mem h.z h.z)), ?_⟩⟩
  · rw [constant_map, single_mul_single, add_zero, one_mul]
  · rw [constant_map, constant_map, single_mul_single, single_mul_single, single_mul_single,
      one_mul, mul_one, zero_add, zero_add, mul_add, single_mul_single, single_mul_single,
      one_mul, one_mul, single_add]
    rfl

structure Comparison (E : Expansion N F) (X U : F⸨X⸩) : Prop where
  recurrence : Recurrence E.L X E.V U
  pair : ∃ e a b d A B D, FastEquations (U.coeff 3) (U.coeff 4) (E.n.coeff 0) e a b d A B D

/-- The outputs of the order comparisons on the completed surface.
P is L Z. No restriction on the absolute value of the residual. -/
structure Tests (E : Expansion N F) (X U : F⸨X⸩) : Prop where
  t : E.L (U.coeff 1) = 0
  zlog : E.L (E.L (E.V.coeff 2)) = 0
  rlog : E.L (E.L (U.coeff 3)) = 0
  resonance : E.L (E.V.coeff 2) = 0 →
    (∃ a b : ℂ, a ≠ 0 ∧ E.L (U.coeff 3) = algebraMap ℂ F a * U.coeff 1 + algebraMap ℂ F b) ∧
    Comparison E X U

end

end Fast

end QS.ParticularAlg
