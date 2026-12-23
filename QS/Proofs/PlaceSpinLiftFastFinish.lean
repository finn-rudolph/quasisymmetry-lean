module

public import QS.Proofs.PlaceSpinLiftFastEqs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The sign A/n is imaginary. Reality removes the two odd terms,
so t is independent of every local choice, including the place. -/

public section

namespace QS.PressurePlace.LiftJet.I

open Pole Rows
open scoped LaurentSeries WithZero

private theorem delta_real {q : PressureProfiles} {a : ℂ} (ha : 2*a^2 = -1)
    (he : (delta q : ℂ) = (dCoef q-7)/12 + a*q.b 1 1) :
    q.b 1 1 = 0 ∧ dCoef q = 12*(delta q : ℂ)+7 := by
  let D := 2 - 4 * q.b 2 0 + 2 * q.b 0 2 - q.pp
  have hd : dCoef q = D := by unfold D dCoef; push_cast; rfl
  have hb := (Fast.no_real (x := delta q) (y := (D-7)/12) (z := q.b 1 1) ha
    (by push_cast; rw [←hd]; exact he)).2
  rw [hb,Complex.ofReal_zero,mul_zero,add_zero] at he
  exact ⟨hb,by linear_combination -12*he⟩

private theorem finish {q : PressureProfiles} {a t : ℂ} (ha : 2*a^2 = -1)
    (hn : (q.n : ℂ) ≠ 0) (hd : dCoef q = 12*(delta q : ℂ)+7)
    (hm : (q.n : ℂ)*(84*(a*((q.b 0 3 : ℂ)-q.b 2 1)) -
        (72*(delta q : ℂ)^2+156*delta q+47)+60*((q.b 1 2 : ℂ)-q.b 3 0))-12*q.j₂ = 0)
    (hc : (q.n : ℂ)*(24*(a*((q.b 0 3 : ℂ)-q.b 2 1)) +
        (32*(delta q : ℂ)^2-78*delta q-49)-6*q.b 2 0+(16*(q.b 1 2 : ℂ)-24*q.b 3 0)) +
      2*((q.j₂ : ℂ)+(q.n : ℂ)^2*t) = 0) :
    t = Fast.spinConst q ∧
    Ccoef q = -Hcoef q/5 - dCoef q^2/120 - dCoef q/10 + 13/40 +
      a * (7*((q.b 0 3 : ℂ) - q.b 2 1)/5) := by
  have he : Ccoef q = -Hcoef q/5 - dCoef q^2/120 - dCoef q/10 + 13/40 +
      a * (7*((q.b 0 3 : ℂ) - q.b 2 1)/5) := by
    rw [hd]
    unfold Ccoef Hcoef
    field_simp
    linear_combination -4000 * hm
  let H := q.j₂ / q.n
  let D := 2 - 4 * q.b 2 0 + 2 * q.b 0 2 - q.pp
  have hD : dCoef q = D := by unfold D dCoef; push_cast; rfl
  have hH : Hcoef q = H := by unfold H Hcoef; push_cast; rfl
  have hb := (Fast.no_real (x := q.b 3 0 - q.b 1 2)
    (y := -H/5-D^2/120-D/10+13/40) (z := 7*(q.b 0 3-q.b 2 1)/5) ha
      (by push_cast; rw [←hD,←hH]; exact he)).2
  have hz : (q.b 0 3 : ℂ) - q.b 2 1 = 0 := by
    rw [← Complex.ofReal_sub,Complex.ofReal_eq_zero]
    linear_combination 5*hb/7
  rw [hz,mul_zero] at hm hc
  refine ⟨?_,he⟩
  unfold Fast.spinConst Hcoef
  rw [hd]
  field_simp
  linear_combination 40500*hc - 16200*hm

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {y A P t X V U Z : ℂ}

theorem errors (l : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) y A 0 t 2 X P 0 0 1 0)
    (m : Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) y A P t 3 V U Z 0 0 1) :
    v (k * ((p-x) - algebraMap ℂ F y * k)) ≤ 1 ∧
    v (k^2 * (Y - algebraMap ℂ F t)) ≤ 1 := by
  have hk := l.localData.motion.nk
  have hv := l.localData.place
  have hp := ((read l.frame.nf).mpr l.speed).reg hv
  have ht := ((read m.frame.nf).mpr m.spin).reg hv
  constructor
  · convert hp using 2
    simp [base]
    field_simp
  · convert ht using 2
    simp [base]
    field_simp

theorem common {d : PressureData} {s : ℝ} {a t : ℂ}
    (hn : (d.profiles.n : ℂ) ≠ 0)
    (ha : 2*(a/(d.profiles.n : ℂ))^2 = -1)
    (he : (delta d.profiles : ℂ) = (dCoef d.profiles-7)/12 + a/d.profiles.n*d.profiles.b 1 1)
    {Y₀ : ℂ}
    (l : Chart h v x p Y (constants d s) k⁻¹ (k⁻¹^2) (k⁻¹^3) Y₀ a P t 3 X V U 0 0 1) :
    t = Fast.spinConst d.profiles ∧
    Ccoef d.profiles = -Hcoef d.profiles/5 - dCoef d.profiles^2/120 - dCoef d.profiles/10 + 13/40 +
      a / d.profiles.n * (7*((d.profiles.b 0 3 : ℂ) - d.profiles.b 2 1)/5) := by
  obtain ⟨hb,hd⟩ := delta_real ha he
  apply finish ha hn hd
  all_goals
    have hh := three l ha (show (d.profiles.b 1 1 : ℂ) = 0 by rw [hb,Complex.ofReal_zero])
      (by unfold delta at hd; rw [Complex.ofReal_sub] at hd; exact hd)
    unfold delta
    rw [Complex.ofReal_sub]
  · exact hh.1
  · exact hh.2

end QS.PressurePlace.LiftJet.I
