module

public import QS.Proofs.TransverseCenterClose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The isolated angular solution on x = y = 0. First eliminate
s+2b+2ab as a scalar logarithmic mode, then use the same two
resonances as for the three line solutions. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

def extraS (w : Chart A) := w.errS+(8*w.b)*w.errA
def extraA (w : Chart A) := (w.t+1)*w.errA-8*(w.t-1)
def extraB (w : Chart A) := 4*(w.b-2)+w.errA

namespace Trace

variable (p : Trace w D χ K) (f : w.Rules D) (g : w.Star χ)
  (hx : p.φ w.x = 0) (hy : p.φ w.y = 0)

include f hx hy in
theorem extra_rate :
    p.φ (D w.extraS) = p.φ (w.speedS-4*w.a)*p.φ w.extraS := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  obtain ⟨a,s⟩ := f.core
  have u := p.axis hx a
  have v := p.axis hx s
  rw [map_mul,map_ofNat,map_sub,map_mul] at u
  rw [map_mul,map_ofNat,map_sub,map_add,map_mul,map_mul] at v
  have U := sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left (by norm_num))
  have V := sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (by norm_num))
  rw [extraS,map_add,D.leibniz,D.leibniz,show D 8 = 0 from D.map_natCast 8,
    smul_zero,add_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul,f.db]
  simp only [map_add,map_mul,U,V]
  simp only [errA,errS,speedA,speedS,link,map_sub,map_mul,map_add,map_pow,map_neg,map_ofNat,hy]
  ring

include f g hx hy in
theorem extra_spin (t : w.Third D) (b : p.slots.b = 0) (a : p.slots.a = p.slots.v) :
    p.φ w.extraS = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have y (i) : p.coeff i w.y = 0 := by rw [coeff,hy,map_zero]
  have e := p.star_errors f hx t g
  have h := p.star_before f g hx
  have v : p.coeff 4 w.errA = 4*p.slots.v := by
    rw [errA,p.add,p.scale,y,add_zero,← a]; rfl
  rw [v,p.conic_four f g hx,QS.ParticularAlg.Fast.Branch.Signed.Slots.discr,b] at e
  apply p.atRate (n := 4) (p.extra_rate f hx hy)
    (by norm_num [speedS,map_ofNat,g.b,g.t,g.a,g.y])
  rw [extraS,p.add,p.product _ _ h.a,map_mul,map_ofNat,g.b,map_mul,map_ofNat,map_ofNat,v]
  linear_combination e

include f g hx hy in
theorem extra_match (t : w.Third D) (b : p.slots.b = 0) (a : p.slots.a = p.slots.v) :
    p.φ ((w.t+1)*w.a-2*(w.t-1)) = 0 ∧ p.φ ((w.t+1)*w.b-4) = 0 ∧
    p.φ ((w.t+1)^2*w.s+8*(3*w.t-1)) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have E := p.extra_spin f g hx hy t b a
  simp only [extraS,errS,errA,map_add,map_sub,map_mul,map_ofNat,map_pow,hy] at E
  have A := p.axis hx f.core.1
  rw [map_mul,map_ofNat,map_sub,map_mul] at A
  have U := sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left (by norm_num))
  let r := w.b*(w.t-1)+w.b*w.t+2-3*w.a-2*(w.t-1)
  let s := 2*(w.t-1)*(w.t-2)
  let k := w.b*w.t-3*w.a+2*(w.t-1)
  have HB : p.φ (D w.extraB) = p.φ (k*w.extraB+(-2)*w.extraA) := by
    rw [extraB,map_add,D.leibniz,show D 4 = 0 from D.map_natCast 4,smul_zero,
      add_zero,smul_eq_mul,map_sub,show D 2 = 0 from D.map_natCast 2,sub_zero,f.db]
    simp only [map_add,map_mul,U]
    simp only [k,extraA,errA,speedA,map_add,map_sub,map_mul,map_ofNat,map_one,map_neg,hy]
    apply mul_left_cancel₀ (by norm_num : (4:PowerSeries K) ≠ 0)
    linear_combination E
  have e : p.φ w.extraB = 0 := by
    refine p.coupled (e := w.extraA) (r := r) (s := s) (a := k) (t := -2)
      (by simp [s,g.t]) ?_ HB ?_ ?_
    · rw [extraA,map_sub,D.leibniz,D.leibniz,show D 8 = 0 from D.map_natCast 8,
        map_add,map_sub,D.map_one_eq_zero,f.dt]
      simp only [smul_eq_mul,map_add,map_mul,map_sub,U,f.dt,D.map_one_eq_zero]
      simp only [r,s,extraB,errA,speedA,map_add,map_mul,map_sub,map_pow,map_one,map_zero,map_ofNat,hy]
      ring
    · apply p.check (n := 4) (by norm_num [r,map_ofNat,g.t,g.a,g.b])
      have v : p.coeff 4 w.errA = 4*p.slots.v := by
        rw [errA,p.add,p.scale,show p.coeff 4 w.y = 0 by rw [coeff,hy,map_zero],add_zero,← a]; rfl
      rw [extraA,p.sub,p.product _ _ (p.star_before f g hx).a,v,p.scale,p.sub,
        show p.coeff 4 1 = 0 by rw [coeff,map_one,PowerSeries.coeff_one,ite_eq_right (by decide)],
        map_add,g.t,map_one,map_add,map_one]
      change (1+1)*(4*p.coeff 4 w.t)-8*(p.coeff 4 w.t-0) = 0
      ring
    apply p.check (n := 2) (by norm_num [k,map_ofNat,g.t,g.a,g.b])
    rw [extraB,p.add,p.scale,p.sub,p.num 2 2 (by decide),(p.star_before f g hx).a _ (by decide)]
    have low := p.b_low f g hx 2 (by decide) (by decide)
    change p.coeff 2 w.s = 0 at b
    rw [b,show p.coeff 2 w.y = 0 by rw [coeff,hy,map_zero]] at low
    linear_combination low
  have d := p.stable _ e
  rw [HB,map_add,map_mul,e,mul_zero,zero_add,map_mul,map_neg,map_ofNat] at d
  have j := (mul_eq_zero.mp d).resolve_left (by norm_num)
  simp only [extraA,extraB,errA,map_mul,map_add,map_sub,map_ofNat,map_one,map_pow,hy] at j e ⊢
  have h4 : (4:PowerSeries K) ≠ 0 := by norm_num
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ h4
    linear_combination j
  · apply mul_left_cancel₀ h4
    linear_combination (p.φ w.t+1)*e-j
  apply mul_left_cancel₀ (by norm_num : (16:PowerSeries K) ≠ 0)
  linear_combination (p.φ w.t+1)^2*E -
    8*(p.φ w.t+1)*p.φ w.b*j -
    8*(3*p.φ w.t-1)*((p.φ w.t+1)*e-j)

end Trace
end
end QS.RankTransverse.V.Fast.Angle.Chart
