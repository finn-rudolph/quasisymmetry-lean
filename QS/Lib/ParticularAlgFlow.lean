module

public import QS.Lib.ParticularAlgAcceleration
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialize the general estimates to the forced norm when
the two coefficients I²−H and b11 vanish. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Speed Tilt TaylorField LaurentSeries

noncomputable section

variable {v : ValuationSubring Germ} {k n x p T i b pp d f H j a e : Germ}

theorem forcedSpin (r : Forced k n x p T i b pp d f H) (hi : i^2 = H) (hb : b = 0) :
    spin p T = A (k^2) d n*x^2 + C (k^2) (norm p T) d*T +
      constantPart k n i pp d f (norm p T)*k^2/(4*n) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hh := r.rot
  rw [torque, beta, slope, offset, hi, hb] at hh
  have hn := r.hn
  have hk := r.hk.ne_zero
  have hg := r.hg
  have hc : C (k^2) (norm p T) d = H - 3*norm p T - d*k^2 := by
    rw [C, r.G]
    ring
  rw [hc, A]
  unfold spin D
  field_simp at hh ⊢
  linear_combination hh

theorem fixed_div (ha : Fixed a) (he : Fixed e) : Fixed (a/e) := by
  rw [Fixed, Derivation.leibniz_div, show relative 1 a = 0 from ha,
    show relative 1 e = 0 from he]
  simp

theorem dquot (u : Germ) (he : Fixed e) : D (u/e) = D u/e := by
  let E := relative 1
  have h : ∀ a, D a = E a := fun a => (div_one _).symm
  rw [h, h, E.leibniz_div, show E e = 0 from he]
  by_cases h₀ : e = 0
  · simp [h₀]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem buildFlow (r : Forced k n x p T i b pp d f H) (hi : i^2 = H) (hb : b = 0)
    (h : Pole k x v) (hc : Est v.valuation p x 1 T (-j)) :
    Flow v k n p T x j (norm p T) d (constantPart k n i pp d f (norm p T)*k^2/(4*n)) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h₂ := pow_mem (self_mem k) 2
  have hd := r.rd.fixed.mem k
  have hn := mul_mem (ofNat_mem (alg k) 4) r.hm
  have h₄ := fixed_num 4
  have hy : D (k^2) = 2*k^2*(p-x) := by
    rw [dsq, show D k = _ from r.Dk]
    ring
  have hm := (fixed_div (fixed_num 3) h₄).sub r.rd.fixed
  have ht := (fixed_div (show Fixed 1 from by simp [Fixed]) h₄).sub r.rd.fixed
  have hg : D (norm p T) = -(k^2)/2*(p-x) := by
    rw [r.G, map_sub, show D H = 0 from r.rH.fixed.D, dquot _ h₄, hy]
    ring
  refine ⟨h, hc, r.hm, r.Dk, r.hs, r.DX, rfl, r.hG, r.hg, div_mem (mul_mem r.part h₂) hn,
    div_mem (mul_mem (sub_mem hd (ofNat_mem _ 3)) (pow_mem h₂ 2)) hn, mul_mem (hm.mem _) h₂,
    add_mem (mul_mem (neg_mem (ofNat_mem _ 2)) r.hG) (mul_mem (ht.mem _) h₂),
    ?_, forcedSpin r hi hb, ?_, ?_, ?_, ?_⟩
  · rw [show D (norm p T) = _ from D_norm p T] at hg
    unfold radial R D
    linear_combination hg/2
  · rw [R, dquot _ h₄, map_neg, hy]
    ring
  · rw [A, dquot _ (h₄.mul r.rn.fixed), dmul, dsq, hy, show D (d-3) = 0 from
      (r.rd.fixed.sub (fixed_num 3)).D]
    ring
  · rw [M, dmul, show D (3/4-d) = 0 from hm.D, hy]
    ring
  · rw [C, map_add, dmul, dmul, map_neg, dnum 2, hg, show D (1/4-d) = 0 from ht.D, hy, M]
    ring

end

end QS.ParticularAlg.Joint
