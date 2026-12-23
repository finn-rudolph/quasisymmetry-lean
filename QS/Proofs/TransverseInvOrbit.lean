module

public import QS.Data.TransverseInvPolar
public import QS.Lib.MomentFieldOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Seven differential generators on G ≠ 0. Use the two Cartesian first derivatives and the signed
angular acceleration instead of the two polar rates and the derivative of the polar angular
rate. Thus the Q and C pivots are seen without taking a square root or using analytic
continuation. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

def Jet.turn (z : Jet F) : F :=
  z.T*z.D (z.D z.p) - z.p*z.D (z.D z.T)

def Jet.states (z : Jet F) : Set F :=
  {z.K,z.X,z.p,z.T,z.D z.p,z.D z.T,z.turn}

def Jet.orbit (z : Jet F) : IntermediateField ℝ F :=
  IntermediateField.adjoin ℝ z.states

theorem deriv_closed {D : F → F} (h : IsRealDeriv D) {s : Set F}
    (hs : ∀ u ∈ s, D u ∈ IntermediateField.adjoin ℝ s) :
    IsDerivOn (IntermediateField.adjoin ℝ s) D := by
  let S := IntermediateField.adjoin ℝ s
  refine ⟨?_,fun x _ y _ => h.add x y,fun x _ y _ => h.mul x y,h.const⟩
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem u hu => exact hs u hu
  | algebraMap c => rw [h.const]; exact S.zero_mem
  | add u v _ _ a b => rw [h.add]; exact S.add_mem a b
  | mul u v hu hv a b => rw [h.mul]; exact S.add_mem (S.mul_mem a hv) (S.mul_mem hu b)
  | inv u hu a =>
    by_cases hn : u = 0
    · rw [hn,inv_zero,h.zero]; exact S.zero_mem
    · rw [h.inv hn]
      exact S.mul_mem (S.neg_mem a) (pow_mem (S.inv_mem hu) 2)

theorem Flow.accel (h : Flow z) (hg : z.G ≠ 0) (hq : z.Q = 0)
    (S : IntermediateField ℝ F)
    (k : z.K ∈ S) (r : z.r ∈ S) (x : z.X ∈ S) (p : z.p ∈ S) (t : z.T ∈ S)
    (p1 : z.D z.p ∈ S) (t1 : z.D z.T ∈ S) (w : z.turn ∈ S) :
    z.D (z.D z.p) ∈ S ∧ z.D (z.D z.T) ∈ S := by
  have low := Jet.mem_lowQ S k r x p t p1 t1
  have g : z.G ∈ S := S.add_mem (pow_mem p 2) (pow_mem t 2)
  have a : z.p*z.D (z.D z.p) + z.T*z.D (z.D z.T) = (-3/8)*z.lowQ := by
    rw [Jet.topQ] at hq
    linear_combination (3/8)*hq
  have proj : z.p*z.D (z.D z.p) + z.T*z.D (z.D z.T) ∈ S := by
    rw [a]
    exact S.mul_mem (S.div_mem (S.neg_mem (ofNat_mem _ 3)) (ofNat_mem _ 8)) low
  constructor
  · have eq : z.D (z.D z.p) =
        (z.p*(z.p*z.D (z.D z.p) + z.T*z.D (z.D z.T)) + z.T*z.turn) / z.G := by
      apply (eq_div_iff hg).mpr
      rw [Jet.G,Jet.turn]
      ring
    rw [eq]
    exact S.div_mem (S.add_mem (S.mul_mem p proj) (S.mul_mem t w)) g
  · have eq : z.D (z.D z.T) =
        (z.T*(z.p*z.D (z.D z.p) + z.T*z.D (z.D z.T)) - z.p*z.turn) / z.G := by
      apply (eq_div_iff hg).mpr
      rw [Jet.G,Jet.turn]
      ring
    rw [eq]
    exact S.div_mem (S.sub_mem (S.mul_mem t proj) (S.mul_mem p w)) g

theorem Flow.orbit (h : Flow z) (hg : z.G ≠ 0) (hq : z.Q = 0) (hc : z.C = 0) :
    IsDerivOn z.orbit z.D := by
  let S := z.orbit
  have sub : z.states ⊆ S := IntermediateField.subset_adjoin ℝ _
  have k : z.K ∈ S := sub (by simp [Jet.states])
  have r : z.r ∈ S := by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
      (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm)]
    exact S.inv_mem k
  have x : z.X ∈ S := sub (by simp [Jet.states])
  have p : z.p ∈ S := sub (by simp [Jet.states])
  have t : z.T ∈ S := sub (by simp [Jet.states])
  have p1 : z.D z.p ∈ S := sub (by simp [Jet.states])
  have t1 : z.D z.T ∈ S := sub (by simp [Jet.states])
  have w : z.turn ∈ S := sub (by simp [Jet.states])
  obtain ⟨p2,t2⟩ := h.accel hg hq S k r x p t p1 t1 w
  have low := Jet.mem_lowC S k r x p t p1 t1 p2 t2
  have eq : z.D z.turn = z.D z.T*z.D (z.D z.p) - z.D z.p*z.D (z.D z.T) - z.lowC := by
    rw [Jet.topC] at hc
    rw [Jet.turn,h.der.sub,h.der.mul,h.der.mul]
    linear_combination hc
  apply deriv_closed h.der
  intro u hu
  simp only [Jet.states,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [h.dK]; exact S.mul_mem (S.mul_mem (ofNat_mem _ 2) k) (S.sub_mem p x)
  · rw [h.dX]
    exact S.sub_mem (S.add_mem (pow_mem x 2) (S.mul_mem (S.mul_mem (ofNat_mem _ 2) r) t))
      (pow_mem r 2)
  · exact p1
  · exact t1
  · exact p2
  · exact t2
  · rw [eq]; exact S.sub_mem (S.sub_mem (S.mul_mem t1 p2) (S.mul_mem p1 t2)) low

end

end QS.RankTransverse.V
