module

public import QS.Proofs.ZeroJoinHighQuotient
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Real jets in two directions form a domain. A sum of two squares
can vanish only when both jets vanish. The latter follows by differentiating
the identity and using that the values are real. -/

@[expose] public section

namespace QS.Meridian.High

noncomputable section

structure Fibre (A : Type) [CommRing A] where
  D : Directions A
  e : A →+* ℝ

namespace Fibre

variable {A : Type} [CommRing A] (j : Fibre A)

def flat := j.D.ideal (RingHom.ker j.e)
abbrev Q := A ⧸ j.flat
abbrev proj : A →+* j.Q := Ideal.Quotient.mk j.flat
def op : Directions j.Q := j.D.lift (RingHom.ker j.e)
def ev : j.Q →+* ℝ := Ideal.Quotient.lift j.flat j.e (fun _ h => Directions.mem h)

theorem ev_proj (a : A) : j.ev (j.proj a) = j.e a := rfl
theorem word_proj (w) (a : A) :
    j.op.word w (j.proj a) = j.proj (j.D.word w a) := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih => exact ih _

theorem zero {x : A} : j.proj x = 0 ↔ ∀ w, j.e (j.D.word w x) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem ext_zero {x : j.Q} (h : ∀ w, j.ev (j.op.word w x) = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact j.zero.mpr fun w => by simpa only [j.word_proj,j.ev_proj] using h w

theorem induct_zero (P : j.Q → Prop) (hz : ∀ a, P a → j.ev a = 0)
    (hd : ∀ i a, P a → P (j.op.d i a)) {a} (ha : P a) : a = 0 :=
  j.ext_zero (Directions.coinduct P hz hd ha)

theorem prime : j.flat.IsPrime := by
  constructor
  · intro h
    have he : (1:A) ∈ j.flat := h.symm ▸ (show (1:A) ∈ (⊤ : Ideal A) from trivial)
    exact one_ne_zero ((map_one j.e).symm.trans (he []))
  intro x y h
  by_cases hx : x ∈ j.flat
  · exact .inl hx
  right
  have h₁ : Directions.TorsionFree (RingHom.ker j.e) := by
    intro n hn u hu
    rw [RingHom.mem_ker,map_mul,map_natCast] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast hn)
  have h₂ : ∀ {v : A} (n : ℕ), v^n ∈ RingHom.ker j.e → v ∈ RingHom.ker j.e := by
    intro v n hv
    rw [RingHom.mem_ker,map_pow] at hv
    exact eq_zero_of_pow_eq_zero hv
  refine Directions.nonflat h₁ h₂ ?_ h
  by_contra he
  refine hx fun w => ?_
  change j.e (j.D.word w x) = 0
  by_contra hw
  refine he ⟨w,fun u hu => ?_⟩
  rw [RingHom.mem_ker,map_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left hw

theorem domain : IsDomain j.Q := by
  let hprime := j.prime
  infer_instance

theorem charZero : CharZero j.Q := by
  constructor
  intro m n he
  have h := congrArg j.ev he
  simp only [map_natCast] at h
  exact_mod_cast h

end Fibre

namespace Directions
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (D : Directions R)
    {x y : R}

theorem dsq (i) (h : x^2+y^2 = 0) : (D.d i x)^2+(D.d i y)^2 = 0 := by
  have hd := congrArg (D.d i) h
  rw [map_add,D.pow,D.pow,map_zero] at hd
  norm_num at hd
  by_cases hx : x = 0
  · rw [hx,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    simp [hx,eq_zero_of_pow_eq_zero h]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [mul_zero]
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  rw [mul_zero]
  linear_combination (x * D.d i x - y * D.d i y)*hd + 2 * (D.d i y)^2 * h

end Directions

theorem Fibre.square_zero {A : Type} [CommRing A] (j : Fibre A) {x y : j.Q}
    (h : x^2+y^2 = 0) : x = 0 := by
  let hdomain := j.domain
  let hchar := j.charZero
  refine j.induct_zero (fun u => ∃ v, u^2+v^2 = 0) ?_ ?_ ⟨y,h⟩
  · rintro a ⟨v,hv⟩
    have he := congrArg j.ev hv
    rw [map_add,map_pow,map_pow,map_zero] at he
    exact (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (j.ev v)]) (sq_nonneg _)))
  · rintro i a ⟨v,hv⟩
    exact ⟨_,j.op.dsq i hv⟩

end
end QS.Meridian.High
