module

public import QS.Proofs.TransverseAlgEmbedding
public import QS.Proofs.TransverseInvPathBase
public import QS.Lib.ParticularPlaceCurve
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Extend a differential specialization across one inverse square root.
The source root lies in the actual germ field. Of the two choices of
sign at least one respects all the relations with the original algebra.
This also adjoins the inverse of 1-x by including its square in d. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.MomentField QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

abbrev Reg := QS.ParticularAlg.Fast.Regular (F := ℂ)

theorem powerSeries {f : LField} (hf : Reg f) :
    ∃ a : PowerSeries ℂ, (a : LField) = f :=
  (val_le_one_iff_eq_coe ℂ f).mp (Regular.regular_iff.mp hf)

theorem regular_coe (a : PowerSeries ℂ) : Reg (a : LField) :=
  Regular.regular_iff.mpr ((val_le_one_iff_eq_coe ℂ _).mpr ⟨a,rfl⟩)

private theorem unit_aux (b : PowerSeries ℂ) (hb : PowerSeries.constantCoeff b = -4) :
    ∃ w, b*w^2 = 1 := by
  let a := PowerSeries.C (2 * Complex.I)
  let P := Polynomial.X^2 - Polynomial.C b
  let I : Ideal (PowerSeries ℂ) := Ideal.span {PowerSeries.X}
  have m : P.eval a ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [P,a,hb,mul_pow,Complex.I_sq]
    norm_num
  have e : IsUnit (P.derivative.eval a) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [P,a,Complex.I_ne_zero]
  obtain ⟨r,h,_⟩ := HenselianRing.is_henselian (I := I) P
    (Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)) a m (e.map (Ideal.Quotient.mk I))
  have hr : r^2 = b := by simpa [Polynomial.IsRoot,P,sub_eq_zero] using h
  have hu : IsUnit r := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    (by rw [hr,PowerSeries.isUnit_iff_constantCoeff,hb]; norm_num)
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  exact ⟨w,by rw [← hr,← mul_pow,hw,one_pow]⟩

theorem root_unit {f : LField} (hf : Reg f) (hf₀ : f.coeff 0 = -4) :
    ∃ v : LField, Reg v ∧ f*v^2 = 1 := by
  obtain ⟨b,rfl⟩ := powerSeries hf
  have hb : PowerSeries.constantCoeff b = -4 := by
    simpa only [coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff] using
      (show (b : LField).coeff ((0:ℕ) : ℤ) = -4 from hf₀)
  obtain ⟨w,hw⟩ := unit_aux b hb
  refine ⟨_,regular_coe w,?_⟩
  have eq := congrArg (ofPowerSeries ℤ ℂ) hw
  rw [map_mul,map_pow,map_one] at eq
  exact eq

section

variable {F : Type} [Field F] [Algebra ℝ F]
variable {A : Subalgebra ℝ F} (φ : A →ₐ[ℝ] F) (u v : F)

/-- A polynomial expression evaluated at both germs. -/
inductive Pair : F → F → Prop
  | base (a : A) : Pair a.val (φ a)
  | root : Pair u v
  | add {x y a b} : Pair x y → Pair a b → Pair (x+a) (y+b)
  | mul {x y a b} : Pair x y → Pair a b → Pair (x*a) (y*b)

variable {φ u v}

namespace Pair

variable {x y a b : F}

theorem real (c : ℝ) : Pair φ u v (algebraMap ℝ F c) (algebraMap ℝ F c) := by
  simpa only [φ.commutes,Subalgebra.coe_algebraMap] using (Pair.base (φ := φ) (u := u) (v := v) (algebraMap ℝ A c))

theorem neg (h : Pair φ u v x y) : Pair φ u v (-x) (-y) := by
  simpa only [map_neg,map_one,neg_one_mul] using (Pair.real (-1)).mul h

theorem sub (h : Pair φ u v x y) (g : Pair φ u v a b) : Pair φ u v (x-a) (y-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem normal (h : Pair φ u v x y) (d : A) (hu : d.val*u^2 = 1) (hv : φ d*v^2 = 1) :
    ∃ c a b : A, φ c ≠ 0 ∧ c.val*x = a.val + b.val*u ∧ φ c*y = φ a + φ b*v := by
  have hn := left_ne_zero_of_mul_eq_one hv
  induction h with
  | base a => exact ⟨1,a,0,by simp⟩
  | root => exact ⟨1,0,1,by simp⟩
  | @add x y s t _ _ h g =>
    obtain ⟨c,a,b,hc,hx,hy⟩ := h
    obtain ⟨k,p,q,hk,hs,ht⟩ := g
    refine ⟨c*k,k*a+c*p,k*b+c*q,by rw [map_mul]; exact mul_ne_zero hc hk,?_,?_⟩
    · simp only [Subalgebra.coe_add,Subalgebra.coe_mul]
      linear_combination k.val*hx + c.val*hs
    simp only [map_add,map_mul]
    linear_combination φ k*hy + φ c*ht
  | @mul x y s t _ _ h g =>
    obtain ⟨c,a,b,hc,hx,hy⟩ := h
    obtain ⟨k,p,q,hk,hs,ht⟩ := g
    refine ⟨d*(c*k),d*(a*p)+b*q,d*(a*q+b*p),by
      rw [map_mul,map_mul]; exact mul_ne_zero hn (mul_ne_zero hc hk),?_,?_⟩
    · simp only [Subalgebra.coe_add,Subalgebra.coe_mul]
      linear_combination d.val*k.val*s*hx + d.val*(a.val+b.val*u)*hs + b.val*q.val*hu
    simp only [map_add,map_mul]
    linear_combination φ d*φ k*t*hy + φ d*(φ a+φ b*v)*ht + φ b*φ q*hv

theorem choose (d : A) (hu : d.val*u^2 = 1) (hv : φ d*v^2 = 1) :
    ∃ w, d.val*w^2 = 1 ∧ ∀ x y y', Pair φ w v x y → Pair φ w v x y' → y = y' := by
  have hn := left_ne_zero_of_mul_eq_one hv
  have good : ∃ w, d.val*w^2 = 1 ∧
      ∀ a b : A, a.val + b.val*w = 0 → φ a + φ b*v = 0 := by
    by_cases h : ∀ a b : A, a.val + b.val*u = 0 → φ a + φ b*v = 0
    · exact ⟨_,hu,h⟩
    push Not at h
    obtain ⟨a,b,e,ne⟩ := h
    refine ⟨-u,by rw [neg_sq,hu],fun c k f => ?_⟩
    have e₁ : d*(a*c)+b*k = 0 := by
      apply Subtype.ext
      change d.val*(a.val*c.val)+b.val*k.val = 0
      linear_combination d.val*c.val*e - d.val*b.val*u*f - b.val*k.val*hu
    have e₂ : a*k+b*c = 0 := by
      apply Subtype.ext
      change a.val*k.val+b.val*c.val = 0
      linear_combination k.val*e + b.val*f
    have h₁ := congrArg φ e₁
    have h₂ := congrArg φ e₂
    simp only [map_add,map_mul,map_zero] at h₁ h₂
    apply mul_left_cancel₀ ne
    rw [mul_zero]
    apply mul_left_cancel₀ hn
    linear_combination h₁ + φ d*v*h₂ + φ b*φ k*hv
  obtain ⟨w,hw,g⟩ := good
  refine ⟨_,hw,fun x y y' h h' => ?_⟩
  obtain ⟨c,a,b,hc,e,f⟩ := (h.sub h').normal d hw hv
  rw [sub_self,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp (f.trans (g _ _ e.symm))).resolve_left hc)

end Pair
end

variable {A : Subalgebra ℝ LField} {φ : A →ₐ[ℝ] LField} {u v x y : LField}

theorem Pair.regular (h : Pair φ u v x y) (hf : ∀ a, Reg (φ a)) (hv : Reg v) : Reg y := by
  induction h with
  | base a => exact hf a
  | root => exact hv
  | add _ _ h g => exact Regular.add h g
  | mul _ _ h g => exact Regular.mul h g



end
end QS.RankTransverse.V.Fast.Grading
