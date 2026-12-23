module

public import QS.Proofs.TransverseAlgStationary
public import QS.Proofs.TransverseAlgFiber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exclude a pole of the tilt with bounded components on the surface of the forced norm.
`TransverseAlgFiber` supplies the differential residue field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {z : Jet F} {J : F} {H : ℝ}
variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]
variable {A : Subalgebra ℝ F} {σ : A →ₐ[ℝ] R}

theorem impossible (h : Correct z) (hk : z.D z.K ≠ 0)
    (ho : z.D (offset z) = 0) (he : offset z = algebraMap ℝ F H)
    (k : z.K ∈ A) (r : z.r ∈ A) (p : z.p ∈ A) (t : z.T ∈ A)
    (e : ∀ u ∈ A, z.euler u ∈ A)
    {E : R → R} (de : IsRealDeriv E)
    (comm : ∀ a (ha : a ∈ A), σ ⟨z.euler a,e a ha⟩ = E (σ ⟨a,ha⟩))
    (zero : ∀ {m a b}, Head A z.X σ m a b → a = 0 → b = 0)
    (kn : σ ⟨z.K,k⟩ ≠ 0) (gn : (σ ⟨z.p,p⟩)^2 + (σ ⟨z.T,t⟩)^2 ≠ 0) : False := by
  obtain ⟨ee,l⟩ := slope h hk ho he k r p t e comm zero kn
  have w := top_for h hk k r p t e de comm zero
  have dk : E (σ ⟨z.K,k⟩) = 2*σ ⟨z.K,k⟩ := by
    rw [← comm,← map_ofNat σ 2,← map_mul]
    exact congrArg σ (Subtype.ext (h.eulerK hk))
  refine no_real_line de kn dk (de.const (z.c.I^2-H)) (de.const z.c.j)
    (scalar_real _ _) gn ?_ l
  rw [show -σ ⟨z.K,k⟩/4 = (algebraMap ℝ R z.c.e - 2)*σ ⟨z.K,k⟩/12 by rw [ee]; ring]
  exact w

open QS.RankMixed.MixedArc

theorem finite (h : Correct z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (ho : z.D (offset z) = 0) (he : offset z = algebraMap ℝ F H)
    {v : QS.MixedArc.Place F} (dv : v.D = z.euler) (q : PairPlace v J z.K z.X)
    (ma : z.p ∈ field z J) (b : v.Bound z.p 0) : False := by
  have mt := memT he ma
  have bt := boundT h q he b
  let P : QS.MixedArc.Germ F :=
    ⟨v,field z J,z.euler,h.euler,field_closed h.toFlow hk hj ma mt,
      rate_at_finite h.toFlow hk q dv b bt⟩
  obtain ⟨S,iS,aS,ψ,surj,ker⟩ := Specialize.exists_field P
  letI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℝ S).injective
  obtain ⟨E,w⟩ := Specialize.lift_deriv ψ surj ker
  let B := Specialize.regular P
  have ku : v.Exact z.K 0 := ⟨left_ne_zero_of_mul_eq_one h.unit,
    q.unit _ memK (left_ne_zero_of_mul_eq_one h.unit)⟩
  have ru : v.Exact z.r 0 := ⟨right_ne_zero_of_mul_eq_one h.unit,
    q.unit _ (memr h.toFlow) (right_ne_zero_of_mul_eq_one h.unit)⟩
  have gu : v.Exact z.G 0 := ⟨h.spin,q.unit _ (memG he) h.spin⟩
  have k : z.K ∈ B := ⟨sub memK,ku.bound⟩
  have r : z.r ∈ B := ⟨sub (memr h.toFlow),ru.bound⟩
  have g : z.G ∈ B := ⟨sub (memG he),gu.bound⟩
  have p : z.p ∈ B := ⟨ma,b⟩
  have t : z.T ∈ B := ⟨mt,bt⟩
  have e : ∀ u ∈ B, z.euler u ∈ B := fun u hu => (show P.Reg u from hu).deriv
  have xi : P.Van z.X⁻¹ := ⟨inv_mem memX,q.pole.inv.bound.small (by norm_num)⟩
  have ix : ψ ⟨z.X⁻¹,xi.term⟩ = 0 := (ker _).mpr xi
  refine impossible (σ := ψ) h hk ho he k r p t e w.hd
    (fun a ha => (w.deriv_eq ⟨a,ha⟩).symm)
    (fun u => u.at_pole q.pole.ne xi.term ix) ?_ ?_
  · exact fun z0 => ku.absurd ((ker _).mp z0).sm
  · rw [← map_pow,← map_pow,← map_add]
    exact fun z0 => gu.absurd ((ker _).mp z0).sm

end Tilt

end

end QS.RankTransverse.V
