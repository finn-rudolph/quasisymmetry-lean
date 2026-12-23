module

public import QS.Proofs.MixedArcResidue
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An order-preserving derivation descends to the residue field. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

universe u
variable {K : Type u} [Field K] [Algebra ℝ K]

namespace Specialize

variable (p : Germ K)

def regular : Subalgebra ℝ K where
  carrier := {a | p.Reg a}
  algebraMap_mem' := p.real
  zero_mem' := (p.zero 0).term
  one_mem' := p.one
  add_mem' ha hb := Germ.Term.add ha hb
  mul_mem' ha hb := Germ.Term.prod ha hb

theorem reg (a : regular p) : p.Reg a := a.property

def maximal : Ideal (regular p) where
  carrier := {a | p.Van a}
  zero_mem' := p.zero 0
  add_mem' ha hb := Germ.Err.add ha hb
  smul_mem' a _ hb := Germ.Err.smul hb (reg p a)

theorem max : (maximal p).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · exact fun h => p.v.one.absurd (show p.Van 1 from h).sm
  intro J a _ ha hj
  have h := ((reg p a).cases).resolve_left ha
  let b : regular p := ⟨(a:K)⁻¹,show p.Reg (a:K)⁻¹ from
    ⟨inv_mem (reg p a).mem,h.inv.bound.mono (by norm_num)⟩⟩
  have he : a*b=1 := Subtype.ext (mul_inv_cancel₀ h.ne)
  exact he ▸ J.mul_mem_right b hj

def deriv (a : regular p) : regular p := ⟨p.D a,(reg p a).deriv⟩

theorem exists_field :
    ∃ (R : Type u) (_ : Field R) (_ : Algebra ℝ R) (ψ : regular p →ₐ[ℝ] R),
      Function.Surjective ψ ∧ (∀ a : regular p, ψ a = 0 ↔ p.Van a) := by
  letI := max p
  letI := Ideal.Quotient.field (maximal p)
  exact ⟨_,inferInstance,inferInstance,Ideal.Quotient.mkₐ ℝ (maximal p),
    Ideal.Quotient.mk_surjective,fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

variable {p} {R : Type u} [Field R] [Algebra ℝ R]

structure Reduction (ψ : regular p →ₐ[ℝ] R) (D : R → R) : Prop where
  surj : Function.Surjective ψ
  ker : ∀ a, ψ a = 0 ↔ p.Van a
  hd : IsRealDeriv D
  deriv_eq : ∀ a, D (ψ a) = ψ (deriv p a)

theorem lift_deriv (ψ : regular p →ₐ[ℝ] R)
    (hs : Function.Surjective ψ) (hk : ∀ a, ψ a = 0 ↔ p.Van a) :
    ∃ D, Reduction ψ D := by
  have hsurj := hs
  choose r hr using hsurj
  let D := fun a => ψ (deriv p (r a))
  have hd (a : regular p) : D (ψ a) = ψ (deriv p a) := by
    change ψ _ = _
    rw [← sub_eq_zero,← map_sub,hk]
    have h : p.Van ((r (ψ a) - a : regular p) : K) :=
      (hk _).mp (by rw [map_sub,hr,sub_self])
    have hh := h.deriv
    rw [Subalgebra.coe_sub,p.hd.sub] at hh
    exact hh
  refine ⟨D,hs,hk,⟨?_,?_,?_⟩,hd⟩
  · intro a b
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [← map_add,hd,hd,hd,← map_add]
    exact congrArg ψ (Subtype.ext (p.hd.add x y))
  · intro a b
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [← map_mul,hd,hd,hd,← map_mul,← map_mul,← map_add]
    exact congrArg ψ (Subtype.ext (p.hd.mul x y))
  · intro c
    rw [← ψ.commutes,hd,← map_zero ψ]
    exact congrArg ψ (Subtype.ext (p.hd.const c))

end Specialize

end
end QS.RankMixed.MixedArc
