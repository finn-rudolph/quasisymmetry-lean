module

public import QS.Proofs.TransverseAlgSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The signed polynomial at a simultaneous pole with n=1. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc Tilt

def spin (z : Jet F) := -2*z.G+(1/4-d z)*z.K
def aux (z : Jet F) := (3/4-d z)*z.K
def rot (z : Jet F) (j u : F) := j*(u*z.K-spin z)
def vel (z : Jet F) (u : F) := -2-(d z+u)*z.K/z.G
def turn (z : Jet F) (j u : F) := -j*vel z u
def dotD (z : Jet F) (u : F) := (-2*z.K-z.K*vel z u)/4
def rotD (z : Jet F) (j u : F) :=
  4*j*u*z.K - 2*j*aux z + spin z*turn z j u
def turnD (z : Jet F) (j u : F) :=
  (dotD z u*(-j)-(-z.K/4)*turn z j u+rotD z j u+rot z j u*vel z u)/z.G
def rotDD (z : Jet F) (j u : F) :=
  (16+4*vel z u)*j*u*z.K+aux z*(-j*(4+2*vel z u)+4*turn z j u)+spin z*turnD z j u

def result (z : Jet F) (j u : F) :=
  initial z.K z.G 1 (-j) (vel z u) (turn z j u) (turnD z j u) (-z.K/4) (dotD z u)
    (rotDD z j u)

variable {z : Jet F} {v : QS.MixedArc.Place F} {J j u : F} {H : ℝ} {m : ℚ}

set_option maxHeartbeats 1200000 in -- clear K and G to compare the normalized cubic terms
theorem polynomial (hk : z.K ≠ 0) (hg : z.G ≠ 0) (j u : F) :
    4*z.G^2*result z j u = -j*z.K^3*test (ratio z) (d z) u := by
  simp only [result,initial,rotDD,turnD,rotD,turn,vel,dotD,rot,spin,aux,test,ratio]
  field_simp
  ring

namespace SignedPole

variable (h : SignedPole v z J H m j)
include h

theorem diff_p (c : Chart h.scale z 1 (-j) (-z.K/4) (rot z j u)) :
    Lead h.scale 2 (z.D z.p) (vel z u) := by
  refine c.diff_p.replace rfl ?_
  unfold rot spin vel
  field_simp [h.g.ne]
  linear_combination (u*z.K - (-2*z.G+(1/4-d z)*z.K))*4*h.signed

theorem diff_T (c : Chart h.scale z 1 (-j) (-z.K/4) (rot z j u)) :
    Lead h.scale 2 (z.D z.T) (turn z j u) := by
  refine c.diff_T.replace rfl ?_
  unfold rot spin turn vel
  field_simp [h.g.ne]
  ring

theorem diff_R (c : Chart h.scale z 1 (-j) (-z.K/4) (rot z j u)) :
    Lead h.scale 2 (z.D (radial z)) (dotD z u) := by
  refine (c.diff_R h.state.toFlow h.fixed (h.diff_p c)).replace rfl ?_
  unfold dotD
  ring

theorem diff_TT (c : Chart h.scale z 1 (-j) (-z.K/4) (rot z j u))
    (e : Lead h.scale 2 (z.D (area z)) (rotD z j u)) :
    Lead h.scale 3 (z.D (z.D z.T)) (turnD z j u) := by
  refine (c.diff2 h.state.toFlow (h.diff_p c) (h.diff_T c) (h.diff_R c) e).replace rfl ?_
  unfold turnD
  rw [mul_one]

theorem test_bound (c : Chart h.scale z 1 (-j) (-z.K/4) (rot z j u))
    (e : Lead h.scale 2 (z.D (area z)) (rotD z j u))
    (f : Lead h.scale 3 (z.D (z.D (area z))) (rotDD z j u)) :
    v.Bound (test (ratio z) (d z) u) (m-1) := by
  have a : v.Bound (result z j u) (m-1) :=
    c.compare h.state (h.diff_p c) (h.diff_T c) (h.diff_TT c e) (h.diff_R c) e f
  have b := ((v.num 4).mul (h.g.pow 2)).bound.mul a
  rw [polynomial h.k.ne h.g.ne] at b
  have l := h.j_unit.neg.mul (h.k.pow 3)
  have t := b.div l
  rw [mul_div_cancel_left₀ _ l.ne] at t
  exact t.mono (by norm_num)

end SignedPole

end Joint

end

end QS.RankTransverse.V
