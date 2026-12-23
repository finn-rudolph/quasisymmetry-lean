module

public import QS.Lib.ClockCurveExclusionTerms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two compactness relations at full speed. They require only common L and the two principal
parts at each pole. In particular the phase coefficient r can depend on the pole. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def defectG (L : ℂ) := u.G - c u.g*u.K - c (u.g*(L-2))*u.F

def defectE (L : ℂ) := u.cross - c ((1-L)/2)*u.scaledF

structure Affine (u : Curve) (L : ℂ) : Prop where
  G : ∃ a, u.defectG L = c a ∧ conj a = a
  E : ∃ a, u.defectE L = c a ∧ conj a = a

theorem c_cross : laurentConj u.cross = u.cross := by
  rw [cross,map_add,map_mul,map_mul,u.cK,u.cx,map_mul,u.cn',p,Y,conj_jet,conj_jet]

theorem defectE_eq (L : ℂ) :
    c (2*u.n)*u.defectE L = derivative ℂ u.scaledA +
      c u.n*(c L+1)*u.scaledF - 2*c u.n*u.scaledK := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := u.cross_eq
  rw [f,K] at he
  rw [defectE,scaledA,derivative_mul,← map_pow,derivative_C,map_pow,scaledF,scaledK]
  simp only [map_div₀,map_sub,map_mul,map_ofNat,map_one]
  linear_combination c u.n*he

theorem defectG_eq (L : ℂ) :
    c (u.n^2)*u.defectG L = u.scaledG - c u.g*u.scaledK -
      c (u.g*(L-2))*u.scaledF := by
  rw [defectG,scaledG,scaledK,scaledF,K,map_pow]
  ring

variable {u} {p : EndPlace u} {r L : ℂ}

theorem IntegralTop.defectE_reg (h : IntegralTop p r L) (hc : FullAt p r L) :
    u.defectE L ∈ p.reg := by
  have ha := p.stable _ (show u.scaledA - u.topA r L ∈ p.ring from
    ⟨sub_mem u.E_A (u.E_topA _ _),h.angle hc⟩)
  have hw : derivative ℂ (u.scaledA - u.topA r L) ∈ p.reg := ha.2
  rw [map_sub,u.D_topA] at hw
  have he := p.reg.sub_mem (p.reg.add_mem hw (p.reg.mul_mem (p.reg.mul_mem (p.const u.n)
    (p.reg.add_mem (p.const L) p.reg.one_mem)) hc.f_top))
    (p.reg.mul_mem (p.reg.mul_mem (ofNat_mem p.reg 2) (p.const u.n)) h.1)
  have hr : c (2*u.n)*u.defectE L ∈ p.reg := by
    rw [u.defectE_eq]
    convert he using 1
    unfold topF
    ring
  simpa only [mul_div_cancel_left₀ _ ((map_ne_zero c).mpr (mul_ne_zero two_ne_zero u.nn))]
    using p.div_const hr (2*u.n)

theorem IntegralTop.defectG_reg (h : IntegralTop p r L) (hc : FullAt p r L) :
    u.defectG L ∈ p.reg := by
  have he := p.reg.sub_mem (p.reg.sub_mem h.2 (p.reg.mul_mem (p.const u.g) h.1))
    (p.reg.mul_mem (p.const (u.g*(L-2))) hc.f_top)
  have hr : c (u.n^2)*u.defectG L ∈ p.reg := by
    rw [u.defectG_eq]
    convert he using 1
    unfold topG topK
    simp only [map_mul,map_pow,map_sub,map_ofNat,map_one]
    ring
  have hn : u.n^2 ≠ 0 := pow_ne_zero _ u.nn
  exact p.cancel ((map_ne_zero c).mpr hn) (p.trivial _ hn) hr

theorem affine (hg : conj u.g = u.g) (hL : conj L = L) (ho : u.Clean)
    (hG : Ordinary u.z u.G) (hE : Ordinary u.z u.cross)
    (hi : ∀ p : EndPlace u, ∃ r, FullAt p r L ∧ IntegralTop p r L) : u.Affine L := by
  constructor
  · refine u.phase.constant ?_ ?_ ?_
    · rw [defectG,map_sub,map_sub,u.cG,map_mul,u.cK,conj_c,hg,map_mul laurentConj,
        conj_c,map_mul (starRingEnd ℂ),map_sub,map_ofNat,hL,hg,u.cF]
    · intro p hp
      exact p.reg.sub_mem (p.reg.sub_mem (hG p hp) (p.reg.mul_mem (p.const _) (ho.1 p hp)))
        (p.reg.mul_mem (p.const _) (ho.2 p hp))
    · intro p hp
      obtain ⟨_,h₁,h₂⟩ := hi ⟨p,hp⟩
      exact h₂.defectG_reg h₁
  · refine u.phase.constant ?_ ?_ ?_
    · rw [defectE,map_sub,u.c_cross,map_mul,conj_c,map_div₀,map_sub,map_one,hL,map_ofNat,
        scaledF,map_mul laurentConj,map_pow,u.cn',u.cF]
    · exact fun p hp => p.reg.sub_mem (hE p hp) (p.reg.mul_mem (p.const _) (ho.scaledF_ord p hp))
    · intro p hp
      obtain ⟨_,h₁,h₂⟩ := hi ⟨p,hp⟩
      exact h₂.defectE_reg h₁

end
end QS.ClockCurve.Curve
