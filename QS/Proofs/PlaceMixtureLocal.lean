module

public import QS.Proofs.PlaceMixtureFirst
public import QS.Proofs.ParticularPlaceTilts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Recover the local equations directly from the actual pole and
the real-profile comparisons, without invoking spin_fine again. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Cert Face Rows Pole
open scoped LaurentSeries WithZero

noncomputable section

def branch (r : ℂ) : Case := if r = -1 then .full else .slow

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t r : ℂ}

theorem toCommon (l : Local h v x p Y e)
    (hj : j^2 = -1) (hx : HasLimit v x (j*e 2))
    (hl : HasLimit v (p-x) (j*e 2*r)) (ht : HasLimit v (Y/k) t)
    (hp : SpinProfile (e 27-e 25) (coef e) (e 32/e 2) (e 28-e 30) r (t^2)) :
    Common h v x p Y e j t (branch r) := by
  have ht0 : t ≠ 0 := by intro hh; exact hp.2.1 (by rw [hh]; norm_num)
  have hn := l.motion.nn
  have hh := (div_eq_zero_iff.mp hp.1).resolve_right hn
  have hv := l.motion.spinning_chart l.place l.pole hx hl ht
  have hE := spin_gap l.inv hj (E := e 27-e 25-j*e 26) (by ring)
    (hv.vanish spinQ_bound l.q)
  unfold spinGap at hE
  have he : e 27-e 25 = 1/2+r+(1+4*r)*t^2 := by
    rcases hp.2.2 with ⟨rfl,he,_⟩|⟨rfl,he,_,hg⟩
    · linear_combination he
    rw [hg,he]; norm_num
  have hb : e 26 = 0 := by
    apply mul_left_cancel₀ (sign_ne hj)
    linear_combination he-hE/2
  have hm := l.m
  rw [clean_eval] at hm
  have hC := spin_shift l.inv hj (E := e 27-e 25) (by ring) hb (hv.vanish spinM_bound hm)
  rw [div_eq_inv_mul] at ht
  rcases hp.2.2 with ⟨rfl,ha,hc,hd⟩ | ⟨rfl,ha,hc,hg⟩
  · have hs := hC.1 rfl ha
    unfold shiftCoef at hs
    rw [branch,ite_eq_left rfl]
    refine ⟨⟨l,hj,ht0,by simp [Case.g],?_,hx,hl,ht⟩,.inl rfl,hb,hh,?_,?_,fun _ => hd⟩
    · rw [hb,Case.speed]; linear_combination he
    · apply mul_left_cancel₀ (sign_ne hj)
      linear_combination hc-hs
    · rw [Case.shift]; linear_combination hc
  have hs := hC.2 rfl hg ha
  unfold shiftCoef at hs
  rw [branch,ite_eq_right (by norm_num)]
  refine ⟨⟨l,hj,ht0,by norm_num [Case.g,hg],?_,hx,hl,ht⟩,.inr rfl,hb,hh,?_,?_,by simp⟩
  · rw [hb,Case.speed]; linear_combination he
  · apply mul_left_cancel₀ (sign_ne hj)
    linear_combination hc-hs
  · rw [Case.shift]; linear_combination hc

theorem at_orbit {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    {w : Valuation (d.germField s) ℤᵐ⁰} {g : ℂ}
    (hv : IsPlace w) (hk : 1 < w (d.coord s 0))
    (hf : Sp d.profiles w (d.coord s 0) (d.germX s)
      (d.coord s 2 - d.germX s) (d.coord s 3) r g) :
    ∃ c j t, (∀ i, i < 39 → constants d s i = c i) ∧ t^2 = g ∧
      Common a.curve w (d.germX s) (d.coord s 2) (d.coord s 3) c j t (branch r) ∧
      eval (jet a.curve (d.germX s) (d.coord s 2) (d.coord s 3) c) exactN = 0 := by
  obtain ⟨c,l,hn,he⟩ := extend (inputs a hv hk)
  obtain ⟨hp,j,t,hj,hx,hl,ht,rfl⟩ := hf
  refine ⟨c,j,t,he,rfl,toCommon l hj ?_ ?_ ht ?_,hn⟩
  · rw [← he 2 (by decide)]; exact hx
  · rw [← he 2 (by decide)]; exact hl
  unfold coef
  rw [← he 2 (by decide),← he 25 (by decide),← he 27 (by decide),← he 37 (by decide),
    ← he 32 (by decide),← he 28 (by decide),← he 30 (by decide)]
  unfold delta at hp
  rw [Complex.ofReal_sub] at hp
  exact hp

end
end QS.PressurePlace.LiftJet.Spin
