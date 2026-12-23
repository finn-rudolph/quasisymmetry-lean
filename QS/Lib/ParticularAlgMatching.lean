module

public import QS.Lib.ParticularAlgHorizon
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The H2 branch at the tilt pole cannot match Q₂. -/

@[expose] public section

namespace QS.ParticularAlg.Speed

open Tilt TaylorField LaurentSeries

noncomputable section

variable {k n x p T i b pp d f H j F : Germ} {V : ValuationSubring Germ}

theorem fixed_num (m : ℕ) [m.AtLeastTwo] : Fixed (OfNat.ofNat m) := by
  unfold Fixed
  change relative 1 (m : Germ) = 0
  simp

private theorem eliminate (hj : Sign j) :
    slope k n p T i b H * (p+j*T) =
    2*(i^2-H-3*j*b)*(p+j*T)^2 + 2*(i^2-H+3*j*b)*norm p T + 6*n*k^2*b*(p+j*T) := by
  unfold slope Tilt.norm
  linear_combination (-2*(i^2-H)*T^2 + 12*b*p*T + 6*j*b*T^2)*hj.sq

namespace Forced

variable (r : Forced k n x p T i b pp d f H) (h : Pole k x V) (w : Horizon k n p T x j F V)
include r h w

theorem nonzero : F ≠ 0 := by
  intro h₀
  have hz := w.polar.mul ((Near.refl w.bounded).sub ((w.sign.fixed.near h).mul (Near.refl w.boundedT)))
  have he : (p+j*T)*(p-j*T) = norm p T := by
    unfold Tilt.norm
    linear_combination (-T^2)*w.sign.sq
  rw [he, h₀, zero_mul] at hz
  exact r.hg (h.eq r.hG (zero_mem _) hz)

theorem match_line :
    j*n*F = 2*(i^2-H-3*j*b)*F^2 + 2*(i^2-H+3*j*b)*norm p T + 6*n*k^2*b*F := by
  have hl := (r.line h w).2.mul w.polar
  rw [eliminate w.sign] at hl
  have ha := r.ri.fixed.sq.sub r.rH.fixed
  have hb := ((fixed_num 3).mul w.sign.fixed).mul r.rb.fixed
  have hc := ((fixed_num 2).mul (ha.add hb)).mem k
  have ht := (((fixed_num 2).mul (ha.sub hb)).mul w.fixed.sq).mem k
  have hy := mul_mem (mul_mem (mul_mem (ofNat_mem (alg k) 6) r.hm)
    (pow_mem (self_mem k) 2)) (r.rb.fixed.mem k)
  have hz := (h.base (((fixed_num 2).mul (ha.sub hb)).mem k)).mul (w.polar.pow 2)
  apply h.eq (((w.sign.fixed.mul r.rn.fixed).mul w.fixed).mem k)
    (add_mem (add_mem ht (mul_mem hc r.hG)) (mul_mem hy (w.fixed.mem k)))
  exact hl.symm.trans ((hz.add ((h.base hc).mul (h.base r.hG))).add ((h.base hy).mul w.polar))

theorem incompatible : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  let a := i^2-H
  have ra : RealConst a :=
    ⟨r.ri.fixed.sq.sub r.rH.fixed, by rw [show a = i^2-H from rfl, map_sub, map_pow,
      r.ri.real, r.rH.real]⟩
  have hb := ((fixed_num 3).mul w.sign.fixed).mul r.rb.fixed
  have he := r.match_line h w
  rw [r.G] at he
  have he' : 2 * (2*(a-3*j*b)*F^2 + 2*(a+3*j*b)*H - j*n*F) =
      (a+3*j*b - 12*n*b*F)*k^2 := by
    unfold a
    linear_combination -2*he
  have h₁ := (fixed_num 2).mul (((((fixed_num 2).mul (ra.fixed.sub hb)).mul w.fixed.sq).add
    (((fixed_num 2).mul (ra.fixed.add hb)).mul r.rH.fixed)).sub
    ((w.sign.fixed.mul r.rn.fixed).mul w.fixed))
  have h₂ := (ra.fixed.add hb).sub ((((fixed_num 12).mul r.rn.fixed).mul r.rb.fixed).mul w.fixed)
  obtain ⟨h₃, h₄⟩ := separate_k r.hk.ne_zero r.hs r.Dk h₁ h₂ he'
  apply w.sign.no_match r.rn r.hn ra r.rb r.rH (r.nonzero h w) (sub_eq_zero.mp h₄)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left two_ne_zero)).symm

end Forced

end

end QS.ParticularAlg.Speed
