module

public import QS.Lib.ClockEndBalanceIndicialPrecision
public import QS.Lib.ClockEndBalanceMatchedMissing
import Mathlib.Tactic.Linarith

/-! Recover the same integral precision as in the unmatched cases,
including for the normalized second oscillator itself. -/

public section

namespace QS.ClockCurve.Curve.Rates.Indicial.Matched

open ActiveClock MomentField IntermediateField

variable {u : Curve} {w : EndPlace u} {t : ℂ} (h : Matched w t)
include h

theorem approx {x : Ser} {d : ℂ} (hx : x ∈ u.E) (hd : AtValue w x d)
    (axis : ∀ {f : Grid w}, Trial f t 0 0 0 0 → f.Has x d 0) :
    Approx w 1 x d := by
  have hk := h.fast.sign.hk
  obtain ⟨r,hg,l,m,hr⟩ := Grid.prepare hk hx hd
  have he : 2*depth w 1 ≤ -3*w.o u.k := by unfold depth; split <;> linarith
  have hv : Higher w.o r (depth w 1) := by
    by_cases hn : r = 0
    · exact Or.inl hn
    right
    by_contra! hz
    obtain ⟨f,a,b,z,j,v,hf,ha,hv,hn⟩ := h.choose hg hn (by linarith)
    have h₀ : u.cosMode 1 1 = 0 := (inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) h.absent).1
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha.vanish (by
      rw [h₀,zero_div,zero_div]
      exact Coupled.zero (Or.inl rfl))
    have ho : f.Has x d v := ⟨l,m,_,hv,by rw [mul_div_cancel₀ _ f.nz]; exact hr⟩
    exact hn ⟨rfl,rfl,rfl,rfl,ho.unique (axis ha)⟩
  have hm : Higher w.o (c m*u.k⁻¹^2) (depth w 1) := by
    have hh := w.law.ge_mul (w.mem.mp (w.const m))
      (OrdGe.of_eq (rfl : w.o (u.k⁻¹^2) = _))
    apply Higher.of_ge hh
    rw [w.law.pow (inv_ne_zero u.nk),w.law.inv u.nk,Nat.cast_ofNat]
    linarith
  refine ⟨l,?_⟩
  rw [hr,add_assoc,add_sub_cancel_left]
  exact hm.add w.law hv

theorem precision : Precision w 1 t := by
  refine ⟨h.approx u.state.2.2.2.1 h.fast.sign.hx (fun ha => ha.tilt),
    h.approx (div_mem (u.E_closed _ u.state.1) u.state.1) w.speed_near ?_,
    h.approx (div_mem u.state.2.2.2.2.2 u.state.1) h.fast.spin ?_⟩
  · intro f ha
    simpa only [mul_zero] using ha.rate
  intro f ha
  simpa only [mul_zero] using ha.spin

theorem second : Approx w 1 (u.cosMode 2 2/(u.K*u.k)) (Complex.I*(u.n^2*(5*t/18))) := by
  apply h.approx _ h.fast.pair.hb
  · intro f ha
    simpa only [mul_zero] using ha.vcos
  exact div_mem (u.modes (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).1
    (mul_mem (pow_mem u.state.1 2) u.state.1)

end QS.ClockCurve.Curve.Rates.Indicial.Matched
