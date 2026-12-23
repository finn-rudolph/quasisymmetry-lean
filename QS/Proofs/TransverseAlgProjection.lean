module

public import QS.Proofs.TransverseAlgCancel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Projection along the invariant curve on the section z=0. On a normalized curve of speed r/n
use the coefficient of exponent n. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [Algebra ℂ F] {w : Frame F} {O : Subalgebra ℂ F⸨X⸩} {r i : ℤ}
  {θ : F⸨X⸩ →+ ℂ}

/-- Only additivity of the restricted coefficient is needed. Extend it
from the completed local ring to the ambient space by linearity. The
last equality is continuity on a single element for the finite quotient
of the normalized curve through exponent n. -/
structure Projection (w : Frame F) (O : Subalgebra ℂ F⸨X⸩) (r : ℤ)
    (θ : F⸨X⸩ →+ ℂ) : Prop where
  speed : r = 1 ∨ r = 3
  z : single (1:ℤ) 1 ∈ O
  homogeneous : ∀ i, single i (w.v.coeff i) ∈ O ∧ single i (w.u.coeff i) ∈ O
  stable : ∀ a ∈ O, delta w.L a ∈ O
  along : ∀ a ∈ O, θ (delta w.L a) = (r:ℂ) * θ a
  sectionZ : ∀ a ∈ O, θ (single (1:ℤ) 1 * a) = 0
  angular : θ w.u ≠ 0
  finite : ∃ S : Finset ℤ, θ w.u = ∑ i ∈ S, θ (single i (w.u.coeff i))

theorem delta_single (L : Derivation ℂ F F) (a : F) :
    delta L (single i a) = i • single i a + single i (L a) := by
  have e : single i ((i:F)*a) = i • single i a := by
    rw [← zsmul_eq_mul]
    change (single.addMonoidHom i : F →+ F⸨X⸩) (i • a) = i • single.addMonoidHom i a
    rw [map_zsmul]
  rw [← e]
  ext j
  by_cases h : j = i
  · subst j; simp [coeff_delta]
  simp [coeff_delta,h]

namespace Projection

variable (q : Projection w O r θ)
include q

theorem vanish {a : F} (h : single i a ∈ O) (e : Ends w.L a) (hi : i ≠ r) :
    θ (single i a) = 0 := by
  obtain ⟨k,hk⟩ := e
  induction k generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply] at hk
    rw [hk,map_zero,map_zero]
  | succ k ih =>
    have H : single i (w.L a) ∈ O := by
      have m := q.stable _ h
      rw [delta_single] at m
      simpa only [add_sub_cancel_left] using O.sub_mem m (O.zsmul_mem h i)
    rw [Function.iterate_succ_apply] at hk
    have t := q.along _ h
    rw [delta_single,map_add,map_zsmul,ih H hk,add_zero,zsmul_eq_mul] at t
    exact (mul_eq_zero.mp (show ((i:ℂ)-r)*θ (single i a) = 0 from by
      rw [sub_mul,t,sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi))

theorem restrict : Angular O (w.u.coeff 1) (w.v.coeff 2) (w.u.coeff 3) := by
  refine ⟨q.z,(q.homogeneous 2).1,?_⟩
  rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
  obtain ⟨S,hs⟩ := q.finite
  apply q.angular
  rw [hs]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = r
  · rcases q.speed with e|e
    · rw [h,e,ea,q.sectionZ _ ha]
    rw [h,e,eb,q.sectionZ _ hb]
  exact q.vanish (q.homogeneous j).2 (w.nil j).2.2 h

end Projection

/-- The image of the chart on the invariant section after normalizing
the curve and straightening its nonzero linear speed. The variable of
the target Laurent series here parametrizes the curve. It is distinct
from the element z, which vanishes on the curve. -/
def Center (z : Jet LField) (J : LField) : Prop :=
  let β := (z.p*z.D z.T - z.T*z.D z.p)/z.G
  let Δ := fun y => -z.D y/(z.p-z.X)
  z.p ≠ 0 ∧ ∃ (A : Subalgebra ℝ LField) (φ : A →ₐ[ℝ] LField)
      (n r : ℤ) (hJ : J ∈ A) (hc : z.p⁻¹ ∈ A) (ht : z.T/z.p ∈ A),
    let atPt := fun (x : LField) (a : ℂ) => ∃ h : x ∈ A, (φ ⟨x,h⟩).coeff 0 = a
    0 < n ∧ (r = 1 ∨ r = 3) ∧ φ ⟨J,hJ⟩ = J ∧ φ ⟨_,hc⟩ = 0 ∧
    (∀ y, QS.ParticularAlg.Fast.Regular (φ y)) ∧
    (∀ y : A, ∃ h : Δ y ∈ A, ∀ i : ℤ,
      (n:ℂ)*(φ ⟨_,h⟩).coeff i = r*(i:ℂ)*(φ y).coeff i) ∧
    (∀ i < n, (φ ⟨_,ht⟩).coeff i = 0) ∧ (φ ⟨_,ht⟩).coeff n ≠ 0 ∧
    atPt (z.X/z.p) 0 ∧ atPt (z.D z.G/(2*z.G*z.p)) 1 ∧ atPt (β/z.p) 0 ∧
    atPt (z.D β/z.p^2) 0 ∧ atPt (z.K/z.G) (-4)

end

end QS.RankTransverse.V.Fast
