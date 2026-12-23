module

public import QS.Lib.HorizonSectionIdeals
import Mathlib.Tactic.Ring

/-! Return from the two fixed-section quotients to OnSection, including
the original normal order before imposing t=0. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open Pole.Formula

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {R : Subring K} {δ : Derivation ℤ R R} {t : R}
  (p : Locus D x V) (h : Patch D x V R δ t) (ht : Test.verify = true)

include p h ht in
theorem linear_section :
    ∀ z ∈ [A x,B x,S x,G x],
      OnSection t (normal R x) (errors R x ⊔ ideal R [y x]) z := by
  let L := sec t (errors R x ⊔ ideal R [y x])
  have he : sec t (errors R x) ≤ L := sec_mono le_sup_left
  have hy : Y₀ p h ∈ L := Submodule.mem_sup_left (Submodule.mem_sup_right (y_mem p h))
  have hl := (orders p h).linear (system p h) ht he hy
  simp only [Ideal.Quotient.eq_zero_iff_mem] at hl
  have hf := (change_iff p h L (sec_self t _)).mpr hl
  intro z hz
  have H := chart p h
  have hm : z ∈ R := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact H.A₀.mem
    · exact H.B₀.mem
    · exact H.S₀.mem
    exact H.G₀.mem
  exact on_sec (sup_le (error_le R x) (y_le R x)) ⟨z,hm⟩ (upper _ hz) (hf _ hz)

def poly {T : Type*} [CommRing T] (a b c : ℤ) (z : T) : T :=
  a*z^2 + b*z + c

private theorem poly_map {T U : Type*} [CommRing T] [CommRing U] (π : T →+* U)
    (a b c : ℤ) (z : T) : π (poly a b c z) = poly a b c (π z) := by
  simp only [poly,map_add,map_mul,map_pow,map_intCast]

private theorem raw_profile {T : Type*} [CommRing T] (X : ℕ → T) :
    value X profile = 2-4*X 25+2*X 27-X 37 := by
  simp only [profile,value,add,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

private theorem quad_value {T U : Type*} [CommRing T] [CommRing U]
    (π : T →+* U) (X : ℕ → T) (j Y : T) (a b c : ℤ) :
    value (π ∘ slots X j Y) (Test.quadratic a b c) =
      π (Y^2 * poly a b c (value X profile)) := by
  rw [Test.quadratic,slope]
  simp only [value,raw_profile,Function.comp_apply,slots,map_mul,map_intCast,map_add,
    map_sub,map_pow,map_ofNat,poly]
  ring

include p h

theorem quadratic_section (a b c : ℤ)
    (hq : value (Ideal.Quotient.mk (sec t (errors R x * normal R x)) ∘
        slots (coords p h) (sign (V₀ p h) (eighth p h)) (Y₀ p h)) (Test.quadratic a b c) = 0) :
    OnSection t (normal R x * normal R x) (errors R x * normal R x)
      (poly a b c (Conic.d x)*y x^2) := by
  let F := poly a b c (value (coords p h) profile)
  rw [quad_value,Ideal.Quotient.eq_zero_iff_mem] at hq
  have hs : (3648:R)^2 * (Y₀ p h ^ 2 * F) ∈ sec t (errors R x * normal R x) :=
    Ideal.mul_mem_left _ _ hq
  have hy := y_le R x (y_mem p h)
  have hn : (3648:R)^2 * (Y₀ p h ^ 2 * F) ∈ normal R x * normal R x := by
    apply Ideal.mul_mem_left
    apply Ideal.mul_mem_right
    rw [sq]
    exact Ideal.mul_mem_mul hy hy
  have hp : (value (coords p h) profile).val = Conic.d x := by
    rw [raw_profile]; rfl
  have hf : F.val = poly a b c (Conic.d x) :=
    (poly_map R.subtype a b c _).trans (congrArg (poly a b c) hp)
  have hr := on_sec (Ideal.mul_mono (error_le R x) le_rfl) _ hn hs
  rw [← mul_assoc,← mul_pow,raw_y,Subring.coe_mul,Subring.coe_pow,hf,mul_comm _ (poly a b c (Conic.d x))] at hr
  exact hr

include ht in
theorem quadratic_sections :
    let N := normal R x
    let J := errors R x * N
    OnSection t (N*N) J
      (poly 168096940864 480201974100 235197037281 (Conic.d x)*y x^2) ∧
    OnSection t (N*N) J
      (poly 227240713397184 649687482039196 318167615745387 (Conic.d x)*y x^2) := by
  obtain ⟨hp,hq⟩ := (orders p h).second (system p h) ht
  exact ⟨quadratic_section p h _ _ _ hp,quadratic_section p h _ _ _ hq⟩

end
end QS.IndependentClock.Horizon.Fiber
