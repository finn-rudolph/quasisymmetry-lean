module

public import QS.Proofs.TransverseAlgStages
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The remaining resonance at order three, after vanishing of the first tilt coefficient. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [CharZero F] [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  [CharZero F⸨X⸩] {w : Frame F} {c : Profile}

structure Initial (w : Frame F) (c : Profile) : Prop where
  v₁ : w.v.coeff 1 = 0
  x₁ : w.x.coeff 1 = 0
  x₂ : w.x.coeff 2 = 0
  u₂ : w.u.coeff 2 = 0
  v₂ : w.L (w.v.coeff 2) = 0
  x₃ : w.x.coeff 3 = 0
  v₃ : w.v.coeff 3 = 0
  u₃ : w.L (w.u.coeff 3) = algebraMap ℝ F (defect c)
  flat : c.higher 4 0 = 0

theorem solve_third {f : F} {L : Derivation ℂ F F} (n : Ends L f)
    (e : shift L (-1) (shift L 2 (L f)) = -2*algebraMap ℝ F (defect c)) :
    L f = algebraMap ℝ F (defect c) := by
  have m := stop_log n
  have t := cancel_log (m.shifted _) (by decide) e (by
    simp only [L.leibniz,map_neg,log_num L,log_real L,neg_zero,smul_zero,add_zero])
  have s := cancel_log m (by decide : (2:ℤ) ≠ 0) rfl t
  rw [shift,t,shift,s] at e
  push_cast at e
  linear_combination -e/2

theorem Rows.initial (h : Rows w c) : Initial w c := by
  have t := h.stage
  have v := t.v
  have x := (first h).zero
  have b : w.x.coeff 2 = 0 := by rw [t.x,x]; ring
  have u := t.u
  have z : w.L (w.v.coeff 2) = 0 := by rw [t.rate,x]; ring
  have a : w.x.coeff 3 = 0 := by
    apply cancel_shift (w.nil 3).1 (by decide : (2:ℤ) ≠ 0)
    rw [(w.riccati c h).2,x,v]; ring
  refine ⟨v,x,b,u,z,a,?_,?_,?_⟩
  · have e := ((w.readQ c).vanish h.Q).2.2
    simp only [v,x,b,u,z,a,map_zero,mul_zero,zero_mul,add_zero,zero_add,
      zero_pow (by decide : (2 : ℕ) ≠ 0),zero_pow (by decide : (3 : ℕ) ≠ 0)] at e
    have f : shift w.L 1 (shift w.L 2 (w.v.coeff 3)) = 0 := by
      simp only [shift,map_add,w.L.leibniz,w.L.map_intCast,map_zero,smul_eq_mul]
      push_cast
      linear_combination 3*e/8
    exact cancel_shift (w.nil 3).2.1 (by decide : (2:ℤ) ≠ 0)
      (cancel_shift ((w.nil 3).2.1.shifted _) (by decide : (1:ℤ) ≠ 0) f)
  · have e := ((w.readC c).vanish h.C).2.2
    simp only [v,x,b,u,z,map_zero,mul_zero,zero_mul,add_zero,zero_add,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] at e
    apply solve_third (w.nil 3).2.2
    simp only [shift,map_add,w.L.leibniz,w.L.map_intCast,smul_eq_mul,defect,profile,
      map_div₀,map_sub,map_mul,map_ofNat]
    push_cast
    linear_combination e
  · have e := ((w.readM c).vanish h.M).2.2
    simp only [v,x,b,z,map_zero,mul_zero,zero_mul,add_zero,zero_add,
      zero_pow (by decide : (2 : ℕ) ≠ 0),zero_pow (by decide : (3 : ℕ) ≠ 0)] at e
    apply (algebraMap ℝ F).injective
    rw [map_zero]
    linear_combination -e/24

end

end QS.RankTransverse.V.Fast
