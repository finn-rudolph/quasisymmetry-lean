module

public import QS.Proofs.TransverseCenterClose
public import QS.Proofs.AlgFastBranchStarTests
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! H1. Take a finite fibre of (x-1)²(1+a) on the tilted solution.
Only the quadratic calculation at that fibre depends on the raw rows. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

structure HOne (w : Chart A) (χ : A →ₐ[ℂ] ℂ) : Prop where
  x : χ w.x = 1
  t : χ w.t = 1
  a : χ w.a = -1/5
  b : χ w.b = 9/5
  s : χ w.s = -102/25
  y : χ w.y = 0
  c : χ w.c = 0
  l : χ w.l = 0

def normals (w : Chart A) : Ideal A :=
  Ideal.span {w.c,w.y,w.t-1,5*w.a+1,5*w.b-9,25*w.s+102}

def Quadratic (w : Chart A) (χ : A →ₐ[ℂ] ℂ) :=
  let X := Ideal.span {w.x-1}
  let J := w.normals
  let C := Ideal.span {w.c}
  let Y := Ideal.span {w.y}
  let m := RingHom.ker χ
  J ≤ X ⊔ ((C ⊔ Y) ⊔ m*J) ∧ Y*Y ≤ X ⊔ (J*C ⊔ m*(J*J))

theorem HOne.exclude [Algebra.FiniteType ℂ A] [IsDomain A] (g : w.HOne χ)
    (f : w.Rules D) (hc : w.c ≠ 0) (q : w.Quadratic χ) : False := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  have C : Ideal.span {w.c} ≤ w.normals := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  have Y : Ideal.span {w.y} ≤ w.normals := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (by simp)
  have e : Ideal.span {w.c}*Ideal.span {w.c} ≤ RingHom.ker χ * (w.normals*w.normals) := by
    have ht : 1-w.t^2 ∈ w.normals := by
      rw [show 1-w.t^2 = (-(1+w.t))*(w.t-1) by ring]
      exact w.normals.mul_mem_left _ (Ideal.subset_span (by simp))
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_le_iff_mem,← pow_two w.c,f.norm,mul_assoc w.l]
    exact Ideal.mul_mem_mul (show w.l ∈ RingHom.ker χ from g.l)
      (Ideal.mul_mem_mul (show w.y ∈ w.normals from Ideal.subset_span (by simp)) ht)
  have j := cubic_normal C Y q.1 e q.2
  have dx : χ (D (w.x-1)) ≠ 0 := by
    obtain ⟨i,k,r⟩ := f.dx
    rw [map_sub,D.map_one_eq_zero,sub_zero,sub_eq_iff_eq_add.mp r]
    norm_num [rate,g.x,g.t,g.a,g.b,g.c,g.l]
  have z : w.c ∈ w.normals := Ideal.subset_span (by simp)
  have x : χ (w.x-1) = 0 := by rw [map_sub,map_one,g.x,sub_self]
  exact transverse_normal D χ x dx f.dc hc z (fun _ h => h) j

namespace Trace

variable (p : Trace w D χ K)

structure Tilt : Prop where
  t : p.φ (w.t-1) = 0
  y : p.φ w.y = 0
  a : p.φ ((4+w.x)*w.a+w.x) = 0
  b : p.φ (w.b-(2+w.a)) = 0
  s : p.φ ((4+w.x)^2*(w.s+2*w.b)+4*w.x*(w.x+2)) = 0

theorem Tilt.point [Algebra.FiniteType ℂ A] (t : p.Tilt) (g : w.Star χ) (hx : p.slots.x ≠ 0) :
    ∃ ψ, w.HOne ψ := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  let z := (w.x-1)^2*(1+w.a)
  have u : ∀ c : ℂ, p.φ (z-algebraMap ℂ A c) ≠ 0 := by
    intro c h
    have k := p.eval h
    rw [map_sub,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply] at k
    have m : χ z = 1 := by norm_num [z,g.x,g.a]
    rw [m,sub_eq_zero] at k
    subst c
    have r := t.a
    simp only [z,map_add,map_sub,map_mul,map_one,map_ofNat,map_pow] at h r
    have l : p.φ w.x*(4*p.φ w.x-9) = 0 := by
      linear_combination (4+p.φ w.x)*h-(p.φ w.x-1)^2*r
    rcases mul_eq_zero.mp l with f|f
    · apply hx
      change p.coeff 2 w.x = 0
      rw [coeff,f,map_zero]
    have m : p.φ (4*w.x-9) = 0 := by rw [map_sub,map_mul,map_ofNat,map_ofNat,f]
    have k := p.eval m
    norm_num [map_ofNat,g.x] at k
  obtain ⟨ψ,h,e⟩ := p.specialize z u (by
    intro F _ _ σ e V hc hz
    have ht := e _ t.t
    have ha := e _ t.a
    have hb := e _ t.b
    have hs := e _ t.s
    simp only [z,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,sub_eq_zero,
      add_eq_zero_iff_eq_neg] at ht ha hb hs hz
    have r : (4+σ w.x)*(1+σ w.a) = 4 := by linear_combination ha
    obtain ⟨x,a⟩ := TiltCurve.finite_tilt hc r hz
    have A' : σ w.a ∈ V := by simpa using sub_mem a (one_mem V)
    have B : σ w.b ∈ V := by rw [hb]; exact add_mem (ofNat_mem V _) A'
    refine ⟨x,by rw [ht]; exact one_mem V,A',B,?_,by rw [e _ t.y]; exact zero_mem _⟩
    have v : σ w.s+2*σ w.b ∈ V := by
      apply divideScalar hc 16 (by decide)
      rw [Nat.cast_ofNat,show (16:F) = 4^2 by norm_num,← r,mul_pow,mul_right_comm,hs]
      exact mul_mem (neg_mem (mul_mem (mul_mem (ofNat_mem V _) x)
        (add_mem x (ofNat_mem V _)))) (pow_mem a _)
    simpa using sub_mem v (mul_mem (ofNat_mem V 2) B))
  have a := e _ t.a
  have b := e _ t.b
  have s := e _ t.s
  have v := e _ t.t
  simp only [z,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat] at h a b s v
  have x : ψ w.x = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    apply (mul_eq_zero.mp h).resolve_right
    intro r
    have bad : (4:ℂ) = 0 := by linear_combination (4+ψ w.x)*r-a
    norm_num at bad
  rw [x] at a s
  refine ⟨ψ,x,sub_eq_zero.mp v,?_,?_,?_,e _ t.y,e _ p.c,e _ p.l⟩
  · linear_combination a/5
  · linear_combination a/5+b
  linear_combination s/25-2*b-2*a/5

end Trace
end
end QS.RankTransverse.V.Fast.Angle.Chart
