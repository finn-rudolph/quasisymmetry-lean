module

public import QS.Lib.ClockSpinBounds
public import QS.Lib.ClockSpinSecond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the actual normalized first and second coefficients
at each end. The normalization is independent of the signs of t and n. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries IntermediateField Slice

noncomputable section

variable {u : Curve} {w : EndPlace u} {t a b x y z : ℂ}

def slow (u : Curve) (t a b x y z : ℂ) : Params u := ⟨Complex.I,t,2/3,3/2,a,b,x,y,z⟩

theorem Base.recover (h : Base w t) : ∃ a b x y z, Second w (slow u t a b x y z) := by
  have hm := P_mem u
  have hy := div_mem u.state.2.2.2.2.2 u.state.1
  have hb := h.below
  obtain ⟨p,hp⟩ := w.residue (u.mem_E.mp (mul_mem u.state.1 (sub_mem hm
    (C_mem _ (speed₀ u))))) hb.1 u.nz w.pole.ne
  obtain ⟨r,hr⟩ := w.residue (u.mem_E.mp (mul_mem u.state.1 (sub_mem hy
    (C_mem _ t)))) hb.2 u.nz w.pole.ne
  rw [mul_comm u.k] at hp hr
  obtain ⟨hp',hr'⟩ := h.above hp hr
  obtain ⟨d,hd⟩ := Two.pick w hm hp'
  obtain ⟨e,he⟩ := Two.pick w hy hr'
  have hx : ((u.x-c (-Complex.I*u.n))*u.k-c (-Complex.I*t*(3/2)))*u.k ∈ w.reg := by
    convert h.second_tilt using 1
    simp only [tiltDiff,Curve.tilt,map_mul,map_neg]
    ring
  obtain ⟨l,hl⟩ := Two.pick w u.state.2.2.2.1 hx
  have hh := hd.add hl
  rw [← u.pn] at hh
  let j := -Complex.I
  have nj : j ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have ht := h.nt
  have hn := u.nn
  refine ⟨(p+j*t*(3/2))/(j*t),r*u.n/t^2,l*u.n/j,(d+l)*u.n/j,e*u.n^2/t,
    h.hk,h.hs.2.1,⟨Complex.I_sq,h.hs.1.1,h.hs.1.2.1⟩,?_,?_,?_⟩
  · change Two w _ _ _ (j*(l*u.n/j)/u.n)
    rwa [mul_div_cancel₀ _ nj,mul_div_cancel_right₀ _ hn]
  · change Two w _ (Complex.I*u.n*(2/3-1)) (j*t*((p+j*t*(3/2))/(j*t))) (j*((d+l)*u.n/j)/u.n)
    rw [mul_div_cancel₀ _ (mul_ne_zero nj ht),mul_div_cancel₀ _ nj,mul_div_cancel_right₀ _ hn]
    convert hh using 1
    rw [speed₀]
    ring
  · change Two w _ t (t^2*(r*u.n/t^2)/u.n) (t*(e*u.n^2/t)/u.n^2)
    rwa [mul_div_cancel₀ _ (pow_ne_zero 2 ht),mul_div_cancel_right₀ _ hn,mul_div_cancel₀ _ ht,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]

variable {ρ : Params u}

theorem Second.first_input (h : Second w ρ) : Input (standard w) ρ.env first (masked u.d u.s) := by
  refine ⟨h.pole,?_⟩
  intro i hi
  obtain ⟨hh,_⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp valid i (List.mem_range.mpr hi))
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  change Jet w _ (Packed.val ρ.env (Lift.packed (slot i).hi))
    (Packed.val ρ.env (Lift.packed (slot i).mid))
  rw [Lift.packed_eval _ ha,Lift.packed_eval _ hb]
  have hv : ρ.Has (Two w) _ _ := ρ.slots h.modes (Two.const w) h.x_slot h.p_slot h.y_slot i hi
  exact Two.low hv h.pole

theorem Second.lift (h : Second w (slow u t a b x y z)) (hs : u.Slow) (ht : t^2 = -1)
    {k m : ℤ} {row : Cert.CPoly} {target : Form}
    (hc : testFirst k row m slowRules target = true)
    (he : Cert.eval (masked u.d u.s) row = 0) :
    target.val (slow u t a b x y z).env = 0 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hc
  exact h.base.result (h.first_input.both (d := k) hv he).2
    (Params.slow_rules hs rfl rfl ht) hc

end

end QS.ClockCurve.Curve.SpinJet
