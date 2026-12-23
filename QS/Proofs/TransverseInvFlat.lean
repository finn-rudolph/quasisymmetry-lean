module

public import QS.Proofs.TransverseInvLinear
public import QS.Data.TransverseInvEquations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The linear end with no distinguished parameter. The two regular remainders must be real
constants. The leading relations at zero determine both of them, and the Riccati equation then
integrates. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

structure Flat (z : Jet LField) (y t : ℝ) : Prop where
  tilt : z.c.e = -6-80*y
  cross : z.c.j = 0
  lift : (y = -1/9 ∧ (z.c.I+t)*(379*z.c.I+131*t) = 0) ∨
    (y = 5/583 ∧ (z.c.I+t)*(973973*z.c.I+9943617*t) = 0)
  parts : ∀ o : LField → ℚ, Over o → o z.K < 0 →
    OrdGe o (z.K*(z.T-algebraMap ℝ LField t)) 0 ∧
    OrdGe o (z.K*(z.p-2*z.X)) 0 ∧
    ∃ q : ℚ, 0 < q ∧ OrdGe o (z.r*z.X^2-algebraMap ℝ LField y) q

variable [CharZero LField] {z : Jet LField} {y t : ℝ}

theorem Flat.remainders (p : Flat z y t) (h : Moving z) :
    ∃ a b : ℝ, z.K*(z.p-2*z.X) = algebraMap ℝ LField a ∧
        z.K*(z.T-algebraMap ℝ LField t) = algebraMap ℝ LField b := by
  have w : ∀ o : LField → ℚ, Over o →
      OrdGe o (z.K*(z.p-2*z.X)) 0 ∧ OrdGe o (z.K*(z.T-algebraMap ℝ LField t)) 0 := by
    intro o ho
    rcases lt_or_ge (o z.K) 0 with hk|hk
    · exact ⟨(p.parts o ho hk).2.1, (p.parts o ho hk).1⟩
    obtain ⟨hx,hp,ht⟩ := h.finite.scaled ho hk
    rw [mul_sub, mul_sub, mul_left_comm z.K 2]
    have h2 := ho.ge 2
    rw [map_ofNat] at h2
    exact ⟨ho.ge_sub hp (ho.mul0 h2 hx), ho.ge_sub ht (ho.mul0 (Or.inr hk) (ho.ge _))⟩
  obtain ⟨a,ha⟩ := h.compact (realSeries.mul_mem h.realK (realSeries.sub_mem h.realp
    (realSeries.mul_mem (show (2:LField) ∈ realSeries from by simpa using realSeries.algebraMap_mem 2) h.realX))) (fun o ho => (w o ho).1)
  obtain ⟨b,hb⟩ := h.compact (realSeries.mul_mem h.realK (realSeries.sub_mem h.realT
    (realSeries.algebraMap_mem t))) (fun o ho => (w o ho).2)
  exact ⟨a,b,ha,hb⟩

theorem Flat.values (p : Flat z y t) (h : Moving z) :
    z.p = 2*z.X ∧ z.T = algebraMap ℝ LField t + 2*z.r := by
  obtain ⟨a,b,ha,hb⟩ := p.remainders h
  obtain ⟨o,ho,hk,hz⟩ := h.zero
  obtain ⟨J,hj,hx,hl⟩ := hz.2.2
  let m := algebraMap ℝ LField
  have e : m a + m (2-b)*J = z.K*(z.p-J*z.T) - 2*(z.K*z.X-J) + (J*m t)*z.K := by
    dsimp [m]
    rw [map_sub,map_ofNat,← ha,← hb]
    ring
  have k : OrdGe o z.K (o z.K) := Or.inr le_rfl
  have h2 := ho.ge 2
  rw [map_ofNat] at h2
  have hd : OrdGe o (m a + m (2-b)*J) (o z.K) := by
    rw [e]
    exact ho.ge_add (ho.ge_sub ((ho.ge_mul k hl).mono (by linarith))
      ((ho.ge_mul h2 hx).mono (by linarith)))
      ((ho.ge_mul (ho.mul0 (OrdGe.of_eq (ho.imaginary_order hj)) (ho.ge t)) k).mono (by linarith))
  obtain ⟨a0,b0⟩ := ho.imaginary hk hj hd
  rw [a0,map_zero] at ha
  rw [← sub_eq_zero.mp b0,map_ofNat] at hb
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (left_ne_zero_of_mul_eq_one h.unit)),
    by linear_combination z.r*hb - (z.T-algebraMap ℝ LField t)*h.unit⟩

theorem Flat.integrate (p : Flat z y t) (h : Moving z) :
    z.X^2 = algebraMap ℝ LField y*z.K - algebraMap ℝ LField t*z.r - z.r^2 := by
  obtain ⟨hp,ht⟩ := p.values h
  let m := algebraMap ℝ LField
  let u := z.r*z.X^2 + m t*z.r^2 + z.r^3
  have hu : z.D u = 0 := by
    simp only [u,m,h.der.add,h.der.mul,h.der.sq,h.der.cube,h.der.const,h.dr,h.dX,hp,ht]
    ring
  have hr : u ∈ realSeries :=
    realSeries.add_mem (realSeries.add_mem (realSeries.mul_mem h.realr
      (realSeries.pow_mem h.realX 2)) (realSeries.mul_mem (realSeries.algebraMap_mem _)
        (realSeries.pow_mem h.realr 2))) (realSeries.pow_mem h.realr 3)
  obtain ⟨w,hw⟩ := h.constant hr hu
  obtain ⟨o,ho,hk⟩ := moving_pole h.der h.changeK
  obtain ⟨q,hq,hx⟩ := (p.parts o ho (by linarith)).2.2
  have r : OrdGe o z.r 1 := OrdGe.of_eq (by rw [ho.recip h.toRates,hk,neg_neg])
  have eq : w-y = 0 := by
    apply ho.real_zero (lt_min hq (by norm_num : (0 : ℚ) < 1))
    rw [map_sub,← hw,show u-m y = z.r*z.X^2 - m y + (m t*z.r^2+z.r^3) by dsimp [u]; ring]
    exact ho.ge_add (hx.mono (min_le_left _ _))
      ((ho.ge_add ((ho.ge_mul (ho.ge t) (ho.ge_pow r 2)).mono (by norm_num : (1:ℚ) ≤ 0+↑(2:ℕ)*1))
        ((ho.ge_pow r 3).mono (by norm_num))).mono (min_le_right _ _))
  rw [sub_eq_zero.mp eq] at hw
  dsimp [u,m] at hw
  linear_combination z.K*hw - (z.X^2 + algebraMap ℝ LField t*z.r + z.r^2)*h.unit

end

end QS.RankTransverse.V
