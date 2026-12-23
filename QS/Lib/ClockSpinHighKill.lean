module

public import QS.Lib.ClockSpinHighData
public import QS.Lib.ClockSpinHighRow
public import QS.Lib.ClockSpinHighCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Algebra eliminating growth faster than k. At bounded x the
two alternatives depend on whether Y/k² has nonzero limit. -/

public section

namespace QS.ClockCurve.Curve.Ridge

open ActiveClock Slice

variable {u : Curve} {w : EndPlace u}

theorem Input.eval_face {s : Bool} {e B : Ser} {q : ℂ} {v : ℕ → ℂ}
    (hi : Input w s e B q v) {d n : ℤ} {row : Cert.CPoly} {f g : Form}
    (h : check s d n row f g = true) (he : Cert.eval (masked u.d u.s) row = 0) :
    f.val v + q*g.val v = 0 := by
  obtain ⟨hh,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hh
  have hv := hi.vanish h₀ he
  have ok (l : Cert.CPoly) : Packed.Gives v (Packed.raw l) (Cert.eval v l) := fun _ => rfl
  rwa [← (ok _).checked (Lift.embed v f) h₁,← (ok _).checked (Lift.embed v g) h₂]

theorem Input.steep_false {e B : Ser} {r v : ℂ}
    (hi : Input w true e B (-1/(2*u.n)) (vals u 1 1 r v)) : False := by
  have hh := hi.eval_face steepQ (SpinJet.eqQ _)
  simp only [steep,qSlope,Form.prod,Form.cube,Form.sq,h,Form.val] at hh
  push_cast at hh
  rw [show p.val (vals u 1 1 r v) = 1 by change r^0*1 = 1; ring,
    show y.val (vals u 1 1 r v) = 1 by change v^0*1 = 1; ring] at hh
  change -4*(1*1*(1*1))+(-1/(2*u.n))*(-12*(1*1*1*(1*1*u.n))) = 0 at hh
  have hn := u.nn
  field_simp at hh
  norm_num at hh

private theorem algebra {n x P v q : ℂ} (hn : n ≠ 0)
    (hd : 2*n*q + x^2 + n^2 = 0) (hr : q = 0 ∨ v = 2*P)
    (hq : 2*n^2-4*(P+x)*x-12*n*q-4*x*v-16*(P+x)*v+16*v^2 = 0)
    (hc : 12*n^2-60*x^2-48*(P+x)*x-264*n*q-204*x*v-192*(P+x)*v+192*v^2 = 0)
    (hm : 348*n^2-252*x^2-984*(P+x)*x+384*(P+x)^2-2232*n*q-1056*x*v-
      3552*(P+x)*v+3744*v^2 = 0) : False := by
  rcases hr with rfl | rfl
  · have hx : x ≠ 0 := by
      intro hz
      rw [hz] at hd
      exact pow_ne_zero 2 hn (by linear_combination hd)
    have hs : v = -4*x/13 := by
      apply mul_left_cancel₀ hx
      linear_combination (hq - hc/12 - hd)/13
    rw [hs] at hq hm
    have hp : P = -47*x/26 := by
      apply mul_left_cancel₀ hx
      linear_combination 13*(hq - 2*hd)/12
    rw [hp] at hm
    exact pow_ne_zero 2 hx (by linear_combination 169*(hm - 348*hd)/40884)
  · have he : P*x = 2*n^2/13 := by linear_combination hq/26 - hc/312 - 5*hd/26
    have hx : x^2 = -110*n^2/91 := by
      linear_combination 719*hq/546 - 20*hc/819 - hm/252 + 68*hd/273
    have hp : P^2 = 27*n^2/728 := by
      linear_combination hq/546 - 151*hc/52416 + hm/4032 - 101*hd/1092
    have hf := mul_pow P x 2
    rw [he,hx,hp] at hf
    apply pow_ne_zero 4 hn
    linear_combination hf / (4/169+110*27/(91*728))

theorem Input.flat_false {B : Ser} {ξ P v q : ℂ}
    (hi : Input w false 1 B q (vals u ξ (P+ξ) 0 v))
    (hd : 2*u.n*q + ξ^2 + u.n^2 = 0) (hr : q = 0 ∨ v = 2*P) : False := by
  let Z := vals u ξ (P+ξ) 0 v
  have hq := hi.eval_face flatQ (SpinJet.eqQ _)
  have hc := hi.eval_face flatC (SpinJet.eqC _)
  have hm := hi.eval_face flatM (SpinJet.eqM _)
  change qForm.val Z + q*qSlope.val Z = 0 at hq
  change cForm.val Z + q*cSlope.val Z = 0 at hc
  change mForm.val Z + q*mSlope.val Z = 0 at hm
  have hp : p.val Z = P+ξ := by change (0:ℂ)^0*(P+ξ) = _; ring
  have hy : y.val Z = 1 := by change v^0*1 = (1:ℂ); ring
  have ha : a.val Z = v := by change v^1*1 = v; ring
  have hb : b.val Z = v^2 := by change v^2*1 = v^2; ring
  have hd' : Z 6 = 0 := by change (0:ℂ)^1*(P+ξ) = 0; ring
  simp only [qForm,steep,qSlope,cForm,cSlope,mForm,mSlope,Form.prod,Form.sum,Form.cube,
    Form.sq,Form.val,h,hp,hy,ha,hb,hd',show x.val Z = ξ from rfl,
    show Z 1 = 1 from rfl,show n.val Z = u.n from rfl] at hq hc hm
  push_cast at hq hc hm
  apply algebra u.nn hd hr
  · linear_combination hq
  · linear_combination hc
  · linear_combination hm

end QS.ClockCurve.Curve.Ridge
