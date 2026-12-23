module

public import QS.Proofs.TransverseGradingParameter
public import QS.Proofs.TransverseGradingFractions
public import QS.Proofs.TransverseAlgEmbedding
import Mathlib.Tactic.Ring

/-! Extend a faithful grading of the chart to all seven state generators
and their field. Recover the original derivation by the time change. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

theorem inv_mon : (mon F 1)⁻¹ = single (-1:ℤ) 1 := by
  apply inv_eq_of_mul_eq_one_right
  rw [mon,single_mul_single,add_neg_cancel,one_mul,single_zero_one]

theorem mon_ne : mon F 1 ≠ 0 := by
  have e : mon F 1 * mon F (-1) = 1 := by
    rw [mon,mon,single_mul_single,add_neg_cancel,one_mul,single_zero_one]
  exact left_ne_zero_of_mul_eq_one e

variable [Algebra ℂ F] [CharZero LField] {z : Jet LField} {B : Subalgebra ℂ LField}
  (w : Site z B) (σ : B →ₐ[ℂ] F⸨X⸩) (hz : σ w.Z = mon F 1)
  (h : Path z)
include hz h

private theorem scale {a : LField} {b : B} (e : w.Z.val*a = b.val) :
    Rel σ a (single (-1:ℤ) 1 * σ b) := by
  apply ((Rel.of_chart (σ := σ) w.Z).inv.mul (Rel.of_chart b)).congr
  · rw [← e,inv_mul_cancel_left₀ (w.nz h.toCorrect)]
  rw [hz,inv_mon]

theorem curvature : Rel σ z.K (-4 * single (-2:ℤ) 1) := by
  apply ((Rel.num (σ := σ) 4).neg.mul (Rel.of_chart w.Z).inv.sq).congr
  · rw [← w.square h.toCorrect,inv_pow,mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (w.nz h.toCorrect)),mul_one]
  rw [hz,inv_mon,pow_two,single_mul_single,one_mul]
  rfl

omit hz h [CharZero LField] in
private theorem unit_aux {E : Type} [Field E] [CharZero E] {k r z : E}
    (h : k*r = 1) (e : k*z^2 = -4) : -z^2/4 = r := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h)
  rw [← mul_div_assoc,mul_neg,e,neg_neg,h,div_self (by norm_num : (4:E) ≠ 0)]

omit hz h [CharZero LField] in
private theorem cancel_aux {E : Type} [Field E] (a : E) {b : E} (hn : b ≠ 0) :
    -b * (-a/b) = a := by rw [neg_div,neg_mul_neg,mul_div_cancel₀ _ hn]

theorem reciprocal : Rel σ z.r (-single (2:ℤ) 1 / 4) := by
  apply ((Rel.of_chart (σ := σ) w.Z).sq.neg.div (Rel.num 4)).congr
  · exact unit_aux h.unit (w.square h.toCorrect)
  rw [hz,mon,pow_two,single_mul_single,one_mul]
  rfl

variable [Algebra ℝ F] [IsScalarTower ℝ ℂ F] [CharZero F⸨X⸩]

theorem embedding (inj : Function.Injective σ) (v : Frame F)
    (hx : v.x = σ w.XX) (hv : v.v = σ w.speed) (hu : v.u = σ w.U)
    (step : ∀ a : B, σ (w.D h.toCorrect a) = delta v.L (σ a)) :
    ∃ φ : z.orbit →ₐ[ℝ] F⸨X⸩, Maps φ (restriction h.toCorrect h.closed) (v.state z.c) := by
  have x : Rel σ z.X (single (-1:ℤ) 1 * v.x) := by
    rw [hx]; exact scale w σ hz h w.X_val
  have p : Rel σ z.p (single (-1:ℤ) 1 * (v.x + v.v)) := by
    rw [hx,hv,← map_add]; exact scale w σ hz h w.p_val
  have t : Rel σ z.T (single (-1:ℤ) 1 * v.u) := by
    rw [hu]; exact scale w σ hz h w.T_val
  have dd (a : B) : Rel σ (Δ z a.val) (delta v.L (σ a)) := by
    rw [← step]
    exact Rel.of_chart (w.D h.toCorrect a)
  have diff {a b} (r : Rel σ a b) : Rel σ (z.D a) ((v.state z.c).D b) := by
    have d := r.deriv inj (deriv h.toCorrect) (log_rule v.L) dd
    apply ((Rel.sub inj p x).neg.mul d).congr
    · have ne := h.changeK
      rw [h.dK] at ne
      exact cancel_aux _ (right_ne_zero_of_mul ne)
    change _ = -single (-1:ℤ) 1 * v.v * delta v.L b
    ring
  have all (a) (ha : a ∈ z.states) : ∃ b, Rel σ a b := by
    simp only [Jet.states,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,curvature w σ hz h⟩
    · exact ⟨_,x⟩
    · exact ⟨_,p⟩
    · exact ⟨_,t⟩
    · exact ⟨_,diff p⟩
    · exact ⟨_,diff t⟩
    exact ⟨_,Rel.sub inj (t.mul (diff (diff p))) (p.mul (diff (diff t)))⟩
  have real (c : ℝ) : Rel σ (algebraMap ℝ LField c) (algebraMap ℝ F⸨X⸩ c) := by
    rw [QS.PressurePlace.mapR]
    apply (Rel.scalar (σ := σ) (c:ℂ)).congr rfl
    rw [constant_map,HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C,IsScalarTower.algebraMap_apply ℝ ℂ F]
    rfl
  obtain ⟨φ,hφ⟩ := Rel.hom inj all real
  refine ⟨φ,rfl,fun a => Rel.unique inj (hφ _) (diff (hφ a)),?_,?_,?_,?_,?_⟩
  · exact Rel.unique inj (hφ _) (curvature w σ hz h)
  · exact Rel.unique inj (hφ _) (reciprocal w σ hz h)
  · exact Rel.unique inj (hφ _) x
  · exact Rel.unique inj (hφ _) p
  · exact Rel.unique inj (hφ _) t

end
end QS.RankTransverse.V.Fast.Grading
