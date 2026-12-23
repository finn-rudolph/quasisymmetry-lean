module

public import QS.Proofs.TransverseGradingMatrix
public import QS.Proofs.TransverseGradingSection
public import QS.Proofs.TransverseInvRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The input Center gives a map on a real algebra. Pass through the
inverse square root and restrict to the finite complex chart. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch HahnSeries LaurentSeries

noncomputable section

def psOf {B : Subalgebra ℂ LField} (ρ : B →ₐ[ℂ] LField)
    (h : ∀ a, Reg (ρ a)) : B →ₐ[ℂ] PowerSeries ℂ where
  toFun a := (powerSeries (h a)).choose
  map_zero' := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(powerSeries (h 0)).choose_spec,map_zero,map_zero]
  map_one' := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(powerSeries (h 1)).choose_spec,map_one,map_one]
  map_add' a b := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(powerSeries (h (a+b))).choose_spec,map_add ρ,map_add (ofPowerSeries ℤ ℂ),
      (powerSeries (h a)).choose_spec,(powerSeries (h b)).choose_spec]
  map_mul' a b := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(powerSeries (h (a*b))).choose_spec,map_mul ρ,map_mul (ofPowerSeries ℤ ℂ),
      (powerSeries (h a)).choose_spec,(powerSeries (h b)).choose_spec]
  commutes' c := by
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [(powerSeries (h _)).choose_spec,ρ.commutes,HahnSeries.algebraMap_apply']

def initial {R : Type} [Field R] [Algebra R LField] {B : Subalgebra R LField}
    (ρ : B →+* LField)
    (h : ∀ a, Reg (ρ a)) : B →+* ℂ where
  toFun a := (ρ a).coeff 0
  map_add' a b := by rw [map_add,coeff_add]
  map_mul' a b := by rw [map_mul]; exact (h a).product (h b)
  map_zero' := by rw [map_zero,coeff_zero]
  map_one' := by rw [map_one,← single_zero_one,coeff_single_same]

def origin {B : Subalgebra ℂ LField} (ρ : B →ₐ[ℂ] LField)
    (h : ∀ a, Reg (ρ a)) : B →ₐ[ℂ] ℂ where
  toRingHom := initial (B := B) ρ.toRingHom h
  commutes' c := by
    change (ρ (algebraMap ℂ B c)).coeff 0 = _
    rw [ρ.commutes,QS.ParticularAlg.Fast.constant_map,coeff_single_same]

variable [CharZero LField] {z : Jet LField} {B : Subalgebra ℂ LField}

structure Curve (w : Site z B) (h : Path z) where
  φ : B →ₐ[ℂ] LField
  n : ℤ
  r : ℤ
  pos : 0 < n
  speed : r = 1 ∨ r = 3
  regular : ∀ a, Reg (φ a)
  center : ∀ a, (φ a).coeff 0 = w.χ a
  along : ∀ a, φ (w.D h.toCorrect a) = euler n r (φ a)
  kill : φ w.C = 0
  low : ∀ i < n, (φ w.T).coeff i = 0
  move : (φ w.T).coeff n ≠ 0

namespace Curve

variable {w : Site z B} {h : Path z} (q : Curve w h)

theorem read (a : B) (i : ℕ) :
    PowerSeries.coeff i (psOf q.φ q.regular a) = (q.φ a).coeff i := by
  rw [← coeff_coe_powerSeries,show (psOf q.φ q.regular a : LField) = q.φ a from
    (powerSeries (q.regular a)).choose_spec]

theorem order : (q.n.toNat : ℤ) = q.n := Int.toNat_of_nonneg q.pos.le
theorem weight : (q.r.toNat : ℤ) = q.r := by
  rcases q.speed with e|e <;> rw [e] <;> rfl

def sectionMap (q : Curve w h) (hs : Two B) : Section (w.point h.toCorrect hs) := by
  refine ⟨psOf q.φ q.regular,q.n.toNat,q.r.toNat,by have := q.pos; omega,?_,?_,?_⟩
  · rcases q.speed with e|e <;> rw [e] <;> decide
  · intro a ha
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,q.read,Nat.cast_zero,q.center]
    exact ha
  intro a i
  have e := (euler_law q.pos).mp (q.along a) i
  rw [q.read,q.read,← Int.cast_natCast (R := ℂ) q.n.toNat,← Int.cast_natCast (R := ℂ) q.r.toNat,
    q.order,q.weight]
  rw [Int.cast_natCast] at e
  exact e

end Curve

omit [CharZero LField] in
private theorem scale_aux {F : Type} [Field F] [Algebra ℝ F] {v : Jet F}
    (hv : Correct v) (hp : v.p ≠ 0) {k : F} (hk : k^2 = v.K)
    (pn : v.p-v.X ≠ 0) : denom (x v) (-t v) (y v)*(v.p^2/(k*(v.p-v.X)))^2 = 1 := by
  have K := left_ne_zero_of_mul_eq_one hv.unit
  rw [denom,x,y,t,add_sub_cancel_right,neg_sq,one_sub_div hp,
    div_pow (v.p^2),mul_pow k,hk]
  field_simp [hv.spin]
  rw [Jet.G]

theorem scale_root (h : Path z) (hp : z.p ≠ 0) :
    ∃ u, denom (x z) (-t z) (y z)*u^2 = 1 := by
  obtain ⟨k,hk⟩ := h.root 1
  rw [map_one,one_mul] at hk
  have pn := right_ne_zero_of_mul (show 2*z.K*(z.p-z.X) ≠ 0 by rw [← h.dK]; exact h.changeK)
  exact ⟨_,scale_aux h.toCorrect hp hk pn⟩

omit [CharZero LField] in
theorem realDeriv (h : Path z) (a : ℂ) : z.D (algebraMap ℂ LField a) = 0 := by
  obtain ⟨_,_,rfl⟩ := h.origin
  exact QS.PressurePlace.D_const _


end
end QS.RankTransverse.V.Fast.Grading
