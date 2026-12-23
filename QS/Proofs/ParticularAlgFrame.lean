module

public import QS.Proofs.ParticularAlgResidual
public import QS.Lib.ParticularAlgCurve

/-! The graded branch in the Laurent series coordinates `X, V, U`. Its map is only
required on the differential ring of the lower state. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open Pressure LaurentSeries HahnSeries

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ}
  {F : Type} [Field F] [Algebra ℂ F]

def mon (F : Type) [Field F] (i : ℤ) : F⸨X⸩ := single i 1

def dStep (a : state d s) : state d s := ⟨derivative ℂ a.val, Built.deriv a.property⟩

structure Frame (d : PressureData) (s : ℝ) (F : Type) [Field F] [Algebra ℂ F] where
  φ : state d s →ₐ[ℂ] F⸨X⸩
  L : Derivation ℂ F F
  κ : ℂ
  sq : κ^2 = -4
  X : F⸨X⸩
  V : F⸨X⸩
  U : F⸨X⸩
  regular : Regular X ∧ Regular V ∧ Regular U
  center : X.coeff 0 = 0 ∧ V.coeff 0 = 1 ∧ U.coeff 0 = 0
  first : L (X.coeff 1) = 0 ∧ L (V.coeff 1) = 0 ∧ L (U.coeff 1) = 0
  nil : ∀ i, Ends L (X.coeff i) ∧ Ends L (V.coeff i) ∧ Ends L (U.coeff i)
  k : φ ⟨_, Built.k⟩ = mon F (-1) * algebraMap ℂ F⸨X⸩ κ
  ik : φ ⟨_, Built.ik⟩ = mon F 1 * algebraMap ℂ F⸨X⸩ κ⁻¹
  x : φ ⟨_, Built.x⟩ = mon F (-1) * X
  p : φ ⟨_, Built.p⟩ = mon F (-1) * (X+V)
  T : φ ⟨_, Built.T⟩ = mon F (-1) * U
  D : ∀ a, mon F 1 * φ (dStep a) = -V * delta L (φ a)

namespace Frame

variable (w : Frame d s F)

theorem unit : Valued.v w.V = 1 := by
  apply le_antisymm (Regular.regular_iff.mp w.regular.2.1)
  by_contra! h
  have hv : Valued.v w.V ≠ 0 := by
    apply (map_ne_zero _).mpr
    intro e
    have h₁ := w.center.2.1
    rw [e, coeff_zero] at h₁
    exact zero_ne_one h₁
  have hh := (WithZero.log_lt_log hv one_ne_zero).mpr h
  rw [WithZero.log_one] at hh
  have he := (valuation_le_iff_coeff_lt_log_eq_zero F hv (f := w.V)).mp
    le_rfl 0 (neg_pos.mpr hh)
  rw [w.center.2.1] at he
  exact one_ne_zero he

theorem generated (a : state d s) : Generated w.L w.X w.V w.U (w.φ a) := by
  rcases a with ⟨a,ha⟩
  change Built d s a at ha
  induction ha with
  | k => rw [w.k]; exact .mul (.unit _) (.scalar _)
  | ik => rw [w.ik]; exact .mul (.unit _) (.scalar _)
  | x => rw [w.x]; exact .mul (.unit _) .tilt
  | p => rw [w.p]; exact .mul (.unit _) (.add .tilt .speed)
  | T => rw [w.T]; exact .mul (.unit _) .normal
  | scalar c =>
    change Generated _ _ _ _ (w.φ (algebraMap ℂ (state d s) c))
    rw [w.φ.commutes]
    exact .scalar _
  | @add a b ha hb ih jh =>
    have e := ih.add jh
    rw [← map_add] at e
    exact e
  | @mul a b ha hb ih jh =>
    have e := ih.mul jh
    rw [← map_mul] at e
    exact e
  | @deriv a ha ih =>
    have he := congrArg (mon F (-1) * ·) (w.D ⟨a,ha⟩)
    have hx : mon F (-1) * mon F 1 = 1 := by
      rw [mon, mon, single_mul_single, neg_add_cancel, one_mul, single_zero_one]
    rw [← mul_assoc, hx, one_mul] at he
    have hn : Generated w.L w.X w.V w.U (-w.V) := by
      simpa only [map_neg, map_one, neg_one_mul] using
        (Generated.scalar (L := w.L) (X := w.X) (V := w.V) (U := w.U) (-1)).mul .speed
    change Generated _ _ _ _ (w.φ (dStep ⟨a,ha⟩))
    rw [he]
    exact .mul (.unit _) (hn.mul ih.diff)

def expansion (h : Chart d J s) : Expansion (residual d s) F where
  φ := w.φ.comp (Subalgebra.inclusion h.orbit_le)
  L := w.L
  V := w.V
  unit := w.unit
  D a := w.D (Subalgebra.inclusion h.orbit_le a)
  nil i _ := (w.generated (Subalgebra.inclusion h.orbit_le
    (start (residual d s)))).nil w.nil i

end Frame

end

end QS.ParticularAlg.Fast
