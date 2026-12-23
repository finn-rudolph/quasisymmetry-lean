module

public import QS.Lib.ClockCurveExclusionAffine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Constant terms in the growing phase. A common constant for F, and merely real constants for K,
suffice. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {r L B d : ℂ} {p : EndPlace u}

theorem EndPlace.D_small (p : EndPlace u) {y : Ser} (ha : y ∈ u.E) (hr : y ∈ p.reg) :
    p.small (derivative ℂ y) := by
  obtain ⟨b,h⟩ := p.residue (u.mem_E.mp ha) hr u.nz p.pole.ne
  have hd := p.D_gt (sub_mem ha (C_mem _ _)) h
  rwa [map_sub,derivative_C,sub_zero] at hd

def baseline (u : Curve) (B L : ℂ) := (2*B-4*u.g*L)/u.n^2

def errF (u : Curve) (r B : ℂ) := u.scaledF-u.topF r-c B

structure RefineAt {u : Curve} (p : EndPlace u) (r L B d : ℂ) : Prop extends FullAt p r L where
  cK : conj d = d
  F₀ : u.errF r B * u.z ∈ p.reg
  K₀ : p.small (u.scaledK-u.topK r L-c d)

namespace RefineAt

variable (h : RefineAt p r L B d)
include h

theorem smallF : p.small (u.errF r B) := by
  have hh := (p.small_inv p.pole).mul h.F₀
  rwa [mul_comm (u.errF r B),inv_mul_cancel_left₀ u.nz] at hh

theorem smallA : p.small (u.scaledA-u.topA r L-
    c (-Complex.I*(d-B-2*u.g))) := by
  have ht := ((h.K₀.sub h.smallF).sub h.toFullAt.partner).mul (p.const (-Complex.I))
  convert ht using 1
  rw [u.scaledA_eq,topA,errF]
  simp only [map_mul,map_neg,map_sub,map_ofNat]
  ring

theorem regularK : u.scaledK-u.topK r L ∈ p.reg := by
  simpa only [sub_add_cancel] using p.reg.add_mem h.K₀.regular (p.const d)

omit h in
theorem J2_eq (hg : u.g ≠ 0) :
    c (4*u.g*u.n^2) * u.spinDef u.mu (u.baseline B L) =
    c (4*u.g)*(u.scaledK-u.topK r L) - 2*c (2*u.g*r)*(u.errF r B*u.z) -
      (u.errF r B + c (2*u.g*L))^2 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := u.cn
  have ht := (map_ne_zero c).mpr hg
  unfold spinDef mu baseline offset scaledK topK errF topF scaledF K
  simp only [map_mul,map_pow,map_div₀,map_ofNat,map_sub]
  field_simp
  ring

theorem J2 : u.spinDef u.mu (u.baseline B L) ∈ p.reg := by
  have hn := mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) h.ng) (pow_ne_zero 2 u.nn)
  have he : c (4*u.g*u.n^2)*u.spinDef u.mu (u.baseline B L) ∈ p.reg := by
    rw [J2_eq (r := r) h.ng]
    exact p.reg.sub_mem (p.reg.sub_mem (p.reg.mul_mem (p.const _) h.regularK)
      (p.reg.mul_mem (p.reg.mul_mem (ofNat_mem _ _) (p.const _)) h.F₀))
      (p.reg.pow_mem (p.reg.add_mem h.smallF.regular (p.const _)) _)
  exact p.cancel ((map_ne_zero c).mpr hn) (p.trivial _ hn) he

end RefineAt

end

end QS.ClockCurve.Curve
