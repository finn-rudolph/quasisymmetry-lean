module

public import QS.Proofs.PlaceMixtureDerivative
public import QS.Proofs.PlaceMixtureQuadratic
public import QS.Proofs.PlaceMixtureSlopes
public import QS.Lib.ParticularPlaceShapeReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Compactness gives a possibly nonzero constant for the differential expression `diffPart`. If
nonzero it would select the same j at every pole. Then K x − j n (K − f/2) is constant.
Conjugation of this identity of real germs makes K x constant, impossible. No conjugate
valuation or real second-order coefficient is required. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open PressurePlace.Spin Pole Rows Cert Face TaylorField
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t n r g X P U A B W l a μ β c : ℂ}

theorem conjugate (hj : j^2 = -1) : starRingEnd ℂ j = -j := by
  have hh : (starRingEnd ℂ j)^2 = j^2 := by rw [← map_pow,hj,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with he|he
  · have hr := Tilt.of_conj he
    rw [← hr] at hj
    have hu : j.re^2 = -1 := by exact_mod_cast hj
    nlinarith [sq_nonneg j.re]
  exact he

theorem not_same (m : Motion h n x p Y) (f : FiniteData n k x p Y)
    (hk : laurentConj k = k) (hx : laurentConj x = x) (hn : starRingEnd ℂ n = n)
    (hj : j^2 = -1) (all : All k fun w => w (signPart n j k x) ≤ 1) :
    False := by
  have hr (w : Valuation F ℤᵐ⁰) (hw : IsPlace w) : w (signPart n j k x) ≤ 1 := by
    rcases le_or_gt (w k) 1 with hm|hm
    · exact w.map_sub_le (f.regular hw hm).1 (reg_mul (hw.const_le _) (w.map_sub_le
        (reg_pow hm 2) (reg_div_unit_or_pole (param_reg f m hw hm) hw.two.ge)))
    exact all w hw hm
  obtain ⟨b,hb⟩ := h.constant hr
  unfold signPart at hb
  have he : k^2*x + algebraMap ℂ F (j*n)*(k^2 - param n k x / 2) =
      algebraMap ℂ F (starRingEnd ℂ b) := by
    rw [param_eq m.nn k x m.nk,← map_ofNat (algebraMap ℂ F) 2] at hb ⊢
    apply Subtype.ext
    have h₁ := congrArg (fun q : F => laurentConj (q : ℂ⸨X⸩)) hb
    push_cast at h₁ ⊢
    simp only [Tilt.coe_const,map_mul,map_add,map_div₀,map_sub,map_inv₀,map_pow,
      map_ofNat,Tilt.conj_const,hk,hx,hn,conjugate hj,map_neg,neg_mul,sub_neg_eq_add] at h₁ ⊢
    convert h₁ using 1
    ring
  have hh : k^2*x = algebraMap ℂ F ((b+starRingEnd ℂ b)/2) := by
    rw [map_div₀,map_add,map_ofNat]
    linear_combination (hb+he)/2
  obtain ⟨w,hw,hm⟩ := h.pole h.diff_k_ne
  have hu := hr w hw
  have ht := param_eq m.nn k x m.nk
  have hs : w x < 1 := by
    have h₀ := small_of_reg_div_pole (hw.const_le ((b+starRingEnd ℂ b)/2)) (sq_pole hm)
    rw [← hh,mul_div_cancel_left₀ _ (pow_ne_zero _ m.nk)] at h₀
    exact h₀
  have hK := sq_pole hm
  have h₀ : w (k^2 - param n k x/2) ≤ 1 := by
    have ha := w.map_sub_le (show w (k^2*x) ≤ 1 by rw [hh]; exact hw.const_le _) hu
    unfold signPart at ha
    rw [sub_sub_cancel,map_mul,hw.const_eq (mul_ne_zero (sign_ne hj) m.nn),one_mul] at ha
    exact ha
  have hi : w ((k^2)⁻¹) ≤ 1 := by
    simpa [one_div] using reg_div_unit_or_pole (show w 1 ≤ 1 by simp) hK.le
  have ha := w.map_add_le (reg_mul hw.two.le h₀) (w.map_add_le
    (reg_mul (reg_mul (show w (k^2*x) ≤ 1 by rw [hh]; exact hw.const_le _) hs.le)
      (hw.const_le ((n^2)⁻¹))) hi)
  rw [ht] at ha
  apply hK.not_ge
  convert ha using 2
  ring

theorem slope_relation (m : Motion h (e 2) x p Y) (f : FiniteData (e 2) k x p Y)
    (R : Relations (e 2) r g l a μ β k x p Y) (hi : e 2*e 3 = 1)
    (hQ : eval (jet h x p Y e) rowQ = 0) (ng : g ≠ 0) (nr : r ≠ 0) (nx : X ≠ 0)
    (hk : laurentConj k = k) (hx : laurentConj x = x) (hn : starRingEnd ℂ (e 2) = e 2)
    (all : All k fun w => AtPole w k x p Y (e 2) r g X P U A B W) :
    diffPart h x p (e 2) r (rate r X P) = 0 := by
  let V := rate r X P
  let D := g/e 2*(B-(1+r)*A+V*X*(P-X))
  have hr (w : Valuation F ℤᵐ⁰) (hw : IsPlace w) : w (diffPart h x p (e 2) r V) ≤ 1 := by
    rcases le_or_gt (w k) 1 with hm|hm
    · have h₁ := (f.regular hw hm).1
      have h₂ := w.map_sub_le (bounded_deriv f hw hm) h₁
      rw [← mul_sub] at h₂
      exact w.map_sub_le (w.map_sub_le h₂ (reg_mul (hw.const_le r) h₁))
        (reg_mul (hw.const_le _) (derivative_reg m f R hi hQ ng hw hm))
    obtain ⟨j,t,hj,ht,L,-⟩ := (all w hw hm).data
    exact (L.part m hw hm hj nr nx ht).reg hw
  obtain ⟨b,hb⟩ := h.constant hr
  by_cases hz : b = 0
  · exact hb.trans (by rw [hz,map_zero])
  have hs {w : Valuation F ℤᵐ⁰} (hw : IsPlace w) (hm : 1 < w k)
      {j t : ℂ} (hj : j^2 = -1) (ht : t^2 = g)
      (L : Jets w k x p Y j t (e 2) r X P U A B W) : b/D = j := by
    have he := L.part m hw hm hj nr nx ht
    rw [show diffPart h x p (e 2) r (rate r X P) = _ from hb] at he
    have hh : b = j*D := (limit_const w b).unique he hw
    exact (div_eq_iff (right_ne_zero_of_mul (hh ▸ hz : j*D ≠ 0))).mpr hh
  obtain ⟨w,hw,hm⟩ := h.pole h.diff_k_ne
  obtain ⟨j,t,hj,ht,L,-⟩ := (all w hw hm).data
  exfalso
  apply not_same (j := b/D) m f hk hx hn (by rw [hs hw hm hj ht L,hj])
  intro u hu h₀
  obtain ⟨i,z,hi',hz',L',-⟩ := (all u hu h₀).data
  rw [hs hu h₀ hi' hz' L']
  exact L'.sign m hu h₀ hi'

end
end QS.PressurePlace.LiftJet.Spin
