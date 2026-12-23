module

public import QS.Lib.ClockEndBalanceMatchedBase
import Mathlib.Tactic.Linarith

/-! Choose the earliest variation including the extra matched oscillator,
the tilt correction and any prescribed reference. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Matched

open ActiveClock IntermediateField LaurentSeries

variable {u : Curve} {w : EndPlace u} {t : ℂ} (h : Matched w t)
include h

theorem choose {e : Ser} (he : Grid.Good w e) (hn : e ≠ 0) (hl : 2*w.o e ≤ -3*w.o u.k) :
    ∃ (f : Grid w) (a b v j r : ℂ), w.o f.e ≤ w.o e ∧ Trial f t a b v j ∧
      AtValue w (e/f.e) r ∧ ¬(a = 0 ∧ b = 0 ∧ v = 0 ∧ j = 0 ∧ r = 0) := by
  have hp : AtValue w u.P (EndPlace.rate u (w.index u.k)) := w.speed_near
  have hk := h.fast.sign.hk
  have hc : u.cosMode 2 2/(u.K*u.k) ∈ u.E := div_mem (u.modes (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).1
    (mul_mem (pow_mem u.state.1 2) u.state.1)
  obtain ⟨x,hx,i,k,ex⟩ := Grid.prepare hk (div_mem (u.E_closed _ u.state.1) u.state.1) hp
  obtain ⟨y,hy,l,m,ey⟩ := Grid.prepare hk (div_mem u.state.2.2.2.2.2 u.state.1) h.fast.spin
  obtain ⟨z,hz,o,p,ez⟩ := Grid.prepare hk hc h.fast.pair.hb
  obtain ⟨d,hd,q,s,ed⟩ := Grid.prepare hk (EndPlace.correction_mem u.state.1) h.correction
  obtain ⟨f,a,b,v,j,r,hf,ha,hb,hv,hj,hr,hg⟩ := select_five hk hx hy hz hd he hn (by linarith)
  have h₁ := mul_ne_zero Complex.I_ne_zero u.nn
  have h₂ := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 u.nn)) h.fast.nt
  have h₃ := mul_ne_zero Complex.I_ne_zero h.fast.nt
  refine ⟨f,a/(Complex.I*u.n),b/t,v/(Complex.I*u.n^2*t),j/(Complex.I*t),r,hf,
    ⟨h,by linarith,?_,?_,?_,?_⟩,hr,?_⟩
  · rw [mul_div_cancel₀ _ h₁]
    exact ⟨i,k,_,ha,by rw [mul_div_cancel₀ _ f.nz]; exact ex⟩
  · rw [mul_div_cancel₀ _ h.fast.nt]
    exact ⟨l,m,_,hb,by rw [mul_div_cancel₀ _ f.nz]; exact ey⟩
  · rw [← mul_assoc (Complex.I*u.n^2),mul_div_cancel₀ _ h₂]
    exact ⟨o,p,_,hv,by rw [mul_div_cancel₀ _ f.nz]; exact ez⟩
  · rw [mul_div_cancel₀ _ h₃]
    exact ⟨q,s,_,hj,by rw [mul_div_cancel₀ _ f.nz]; exact ed⟩
  rintro ⟨hₐ,hᵦ,hv₀,hj₀,hr₀⟩
  exact hg ⟨(div_eq_zero_iff.mp hₐ).resolve_right h₁,(div_eq_zero_iff.mp hᵦ).resolve_right h.fast.nt,
    (div_eq_zero_iff.mp hv₀).resolve_right h₂,(div_eq_zero_iff.mp hj₀).resolve_right h₃,hr₀⟩

end QS.ClockCurve.Curve.Rates.Indicial.Matched
