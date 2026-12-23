module

public import QS.Proofs.PlaceMixtureUniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Quadratic pole comparison. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open PressurePlace.Spin
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f : F} {h : Curve F k}
  {t n r g X P U A B W : ℂ}

def quadCoef (n g X : ℂ) := n^2/(4*g*X^2)

theorem quad_inv (hn : n ≠ 0) (hg : g ≠ 0) (hx : X ≠ 0) (ht : t^2 = g) :
    quadCoef n g X * (principal n t X)^2 = 1 := by
  unfold quadCoef principal
  field_simp
  rw [ht]
  <;> ring

theorem AtPole.square (l : AtPole v k x p Y n r g X P U A B W)
    (hv : IsPlace v) (hk : 1 < v k) (hn : n ≠ 0) (hg : g ≠ 0) (hx : X ≠ 0) :
    v (k^2 - algebraMap ℂ F (quadCoef n g X) * (param n k x -
      algebraMap ℂ F (offset n g X A))^2) ≤ 1 := by
  obtain ⟨j,t,_,ht,_,hh⟩ := l.data
  let z := param n k x - algebraMap ℂ F (offset n g X A)
  let c := principal n t X
  have he : v (z-algebraMap ℂ F c*k) ≤ 1 := by
    rw [map_mul] at hh
    exact (le_mul_of_one_le_left zero_le hk.le).trans hh
  have hr := reg_mul (hv.const_le (quadCoef n g X)) (v.map_add_le (reg_pow he 2)
    (reg_mul (hv.const_le (2*c)) hh))
  have hu : algebraMap ℂ F (quadCoef n g X) * algebraMap ℂ F c ^ 2 = 1 := by
    rw [← map_pow,← map_mul,quad_inv hn hg hx ht,map_one]
  rw [← v.map_neg]
  convert hr using 2
  rw [map_mul (algebraMap ℂ F) 2 c,map_ofNat]
  unfold z c at *
  linear_combination k^2*hu

theorem param_reg (f : FiniteData n k x p Y) (m : Motion h n x p Y)
    (hv : IsPlace v) (hk : v k ≤ 1) : v (param n k x) ≤ 1 :=
  v.map_add_le (v.map_add_le (f.z_reg hv hk m.nn m.nk)
    (reg_mul (hv.const_le _) (reg_pow hk 2))) (hv.const_le _)

theorem quadratic (f : FiniteData n k x p Y) (m : Motion h n x p Y)
    (hg : g ≠ 0) (hx : X ≠ 0) (l : Pole.All k fun w => AtPole w k x p Y n r g X P U A B W) :
    ∃ b : ℂ, k^2 = algebraMap ℂ F (quadCoef n g X) * (param n k x -
      algebraMap ℂ F (offset n g X A))^2 + algebraMap ℂ F b := by
  have hr (w : Valuation F ℤᵐ⁰) (hv : IsPlace w) : w (k^2 - algebraMap ℂ F (quadCoef n g X) *
      (param n k x - algebraMap ℂ F (offset n g X A))^2) ≤ 1 := by
    rcases le_or_gt (w k) 1 with hk|hk
    · exact w.map_sub_le (reg_pow hk 2) (reg_mul (hv.const_le _)
        (reg_pow (w.map_sub_le (param_reg f m hv hk) (hv.const_le _)) 2))
    exact (l w hv hk).square hv hk m.nn hg hx
  obtain ⟨b,hb⟩ := h.constant hr
  exact ⟨b,by linear_combination hb⟩

end
end QS.PressurePlace.LiftJet.Spin
