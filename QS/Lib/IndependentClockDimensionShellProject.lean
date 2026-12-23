module

public import QS.Lib.IndependentClockDimensionShellSystem
public import QS.Lib.IndependentClockDimensionFace

/-! Specialization at the generic pole. The leading system is
differential over the controlled quotient. Its image in the residue
field is moving by construction of the pole. -/

public section

namespace QS.IndependentClock.Shell

open ActiveClock ActiveClock.Polar MomentField Slice

universe u

variable {K : Type u} [Field K] [Algebra ℝ K] [CharZero K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {x : ℕ → K} {j : ℕ}

namespace Site

variable (s : Site B o D x j)
include s

theorem project :
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (_ : Algebra B F)
      (π : (flat s.pole.order).ring →+* F) (S : Type u) (_ : CommRing S)
      (δ : Derivation ℤ S S) (y : ℕ → S) (m : S) (f : S →+* F),
      Residue (ho := s.pole.order) B π ∧ Face (ho := s.pole.order) π x j (f ∘ y) ∧ System δ y m := by
  let e := (x j)⁻¹
  let Δ := e • D
  let ho := s.pole.order
  let R := controlled ho Δ
  let p := flat ho
  have c : Disk.Center p B := ⟨le_top,s.pole.unit⟩
  obtain ⟨F,_,π,_,_,hk,_⟩ := p.residue
  let := (π.comp c.lift).toAlgebra
  let := charZero_of_injective_ringHom (π.comp c.lift).injective
  have hπ : Residue (ho := s.pole.order) B π := ⟨hk,over_iff ho c π rfl hk⟩
  have hr : R ≤ p.ring := fun v hv => ⟨by trivial,Control.bound (D := Δ) hv⟩
  let g := π.comp (Subring.inclusion hr)
  have hg : ∀ z ∈ negligible ho Δ, g z = 0 := fun z hz =>
    (hk _).mpr (Vanish.higher (D := Δ) hz)
  let f := Ideal.Quotient.lift _ g hg
  obtain ⟨he,hd,hq⟩ := s.control (e := e) rfl
  let v : R := ⟨e,he⟩
  let m : R := ⟨D e,hd⟩
  obtain ⟨y,hy⟩ := lift_of (e := v) hq
  obtain ⟨δ,hδ⟩ := lim_deriv ho Δ
  let φ := limMap ho Δ
  obtain ⟨hz,hw⟩ := s.vanish (e := e) rfl
  have h₁ : φ (y 43) = 0 := by
    apply lim_zero
    rw [hy 43 (by decide),point,show order 43 = 0 by decide,pow_zero,one_mul]
    exact hw
  have hl : Kill φ v y := ⟨lim_zero ho Δ v hz,by rw [h₁,zero_mul],by rw [h₁,zero_mul],
    by rw [h₁,zero_mul]⟩
  have h : Project D v x y φ δ m := by
    refine ⟨s.orbit,hy,hl,lim_nat ho Δ s.integer,rfl,?_⟩
    intro z w hw
    exact (hδ z).trans (congrArg φ (Subtype.ext hw))
  refine ⟨F,inferInstance,inferInstance,inferInstance,π,Limit ho Δ,inferInstance,δ,
    φ ∘ y,φ m,f,hπ,⟨s.scale,?_,?_⟩,h.system⟩
  · intro i hi
    have ht : ∀ i ∈ weights, i ∈ quadState ∧ order i = 1 := by decide +kernel
    refine ⟨Subring.inclusion hr (y i),?_,rfl⟩
    change (y i).val = _
    rw [hy _ (ht _ hi).1,point,(ht _ hi).2,pow_one]
  exact ⟨Subring.inclusion hr (y 42),hy 42 (by decide),rfl⟩

end Site
end QS.IndependentClock.Shell
