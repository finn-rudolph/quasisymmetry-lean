module

public import QS.Lib.ClockPhaseChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Dividing by K removes the degree-two part of the remainder.
At infinity the quotient tends to 2ie. Reality forces e = 0.
The linear part now forces d = 0 and the constant is n⁴. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
variable {e m : ℂ}

def rem (u : Curve) (r e d m : ℂ) :=
  2*c e * c u.g*X u r*U u r - 4*c d * c u.g*X u r + c m

theorem rem_top (u : Curve) (hv : v.o u.z < 0) :
    Near v (rem u r e d m / u.z^2) (2*e*u.g*r*(Complex.I*r)) := by
  obtain ⟨hx,hy⟩ := low_end r hv
  have hh := ((((near_two v).mul (Near.const v e)).mul (Near.const v u.g)).mul hx).mul hy
  have hi := v.small_inv hv
  have hl := hi.mul (v.reg.mul_mem (v.reg.mul_mem
    (v.reg.mul_mem (ofNat_mem _ 4) (v.const d)) (v.const u.g)) hx.reg)
  have hc := (hi.mul hi.regular).mul (v.const m)
  have h := (hh.sub (Near.zero.mpr hl)).add (Near.zero.mpr hc)
  rw [sub_zero,add_zero] at h
  convert h using 1
  unfold rem
  field_simp [u.nz]

theorem rem_zero (h : Frame u r 2) (he : conj e = e) (hd : conj d = d) (hm : conj m = m)
    (ho : Ordinary u.z (rem u r e d m / u.K)) : e = 0 ∧ d = 0 ∧ m = 0 := by
  have hr : laurentConj (rem u r e d m / u.K) = rem u r e d m / u.K := by
    simp only [rem,map_div₀,map_add,map_sub,map_mul,map_ofNat,conj_c,U_star,X_star,u.cK,
      hm,he,hd,h.real]
  have hi (v : Place) (hv : v.o u.z < 0) :
      Near v (rem u r e d m / u.K) (2*e*u.n^2*Complex.I) := by
    have hg := h.common.coeff.ng
    have hr := h.common.coeff.nr
    have hn := u.nn
    have hh := (rem_top (r := r) (e := e) (d := d) (m := m) u hv).mul
      ((h.endK hv).inv (div_ne_zero (mul_ne_zero hg (pow_ne_zero _ hr)) (pow_ne_zero _ hn)))
    convert hh using 1
    · field_simp [u.nz,u.nK]
    · field_simp
  obtain ⟨x,hx,hx'⟩ := u.phase.constant hr ho (fun v hv => (hi v hv).reg)
  obtain ⟨v,hv⟩ := u.phase.pole
  have hy := hi v hv
  rw [hx] at hy
  have hh := (Near.const v x).eq hy
  rw [hh,map_mul,map_mul,map_mul,map_ofNat,map_pow,he,u.n_conj,Complex.conj_I] at hx'
  have he' : e = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 u.nn) Complex.I_ne_zero)
    linear_combination -hx'/4
  rw [he',mul_zero,zero_mul,zero_mul] at hh
  rw [hh,map_zero,div_eq_zero_iff] at hx
  have hz := hx.resolve_right u.nK
  rw [rem,he',map_zero,mul_zero,zero_mul,zero_mul,zero_mul,zero_sub] at hz
  have hl := (Near.const v (4*d*u.g)).mul (low_end r hv).1
  have hm' : 4*c d*c u.g * X u r = c m := by linear_combination -hz
  rw [map_mul,map_mul,map_ofNat,← mul_div_assoc,hm'] at hl
  have hi' : v.small (c m/u.z) := by
    rw [div_eq_mul_inv,mul_comm]; exact (v.small_inv hv).mul (v.const _)
  have hd' := hl.eq (Near.zero.mpr hi')
  have dn : d = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hd').resolve_right
    h.common.coeff.nr)).resolve_right h.common.coeff.ng)).resolve_left (by norm_num)
  rw [dn,map_zero,mul_zero,zero_mul,zero_mul] at hm'
  exact ⟨he',dn,(map_eq_zero c).mp hm'.symm⟩

theorem Two.impossible (p : Two u a b) (h : Frame u r L) {k : ℂ} (ht : Tests u k) : False := by
  have he := p.index h ht
  subst L
  obtain ⟨d,hd,hK⟩ := h.square
  obtain ⟨e,he,hJ⟩ := h.reverse ht hK (fun _ hv => p.good h ht hv)
  let m := u.n^4+e^2-d^2-d*u.g*(4*radius r-4)
  have hm : conj m = m := by
    simp only [m,radius,map_add,map_sub,map_mul,map_pow,map_ofNat,he,hd,h.real,u.n_conj,
      starRingEnd_self_apply]
    ring
  have ho : Ordinary u.z (rem u r e d m/u.K) := by
    intro v hv
    have hr := (p.good h ht hv).2
    have hx := (low_ord r hv).2
    convert v.reg.sub_mem (v.reg.mul_mem (v.reg.pow_mem (v.const u.n) 4) hr)
      (v.reg.mul_mem (v.reg.pow_mem (v.const u.n) 2)
        (v.reg.add_mem (v.reg.mul_mem (v.const u.g) (v.reg.pow_mem hx 2)) (v.const d))) using 1
    have ha := congrArg (fun x : Ser => x^2) hJ
    unfold rem m
    simp only [map_add c,map_sub c,map_mul c,map_pow c,map_ofNat c]
    field_simp [u.nK]
    linear_combination -ha + (c u.g*U u r^2 + c d)*hK + c d*c u.g*norm_X u r
  obtain ⟨h₁,h₂,h₃⟩ := rem_zero h he hd hm ho
  exact pow_ne_zero 4 u.nn (by unfold m at h₃; rw [h₁,h₂] at h₃; linear_combination h₃)

end
end QS.ClockCurve.Curve.PhaseTest
