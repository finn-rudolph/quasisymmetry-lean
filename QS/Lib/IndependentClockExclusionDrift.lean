module

public import QS.Lib.IndependentClockExclusionCross
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Normalized differential equations for the first residue field.
The new independent coordinate has strictly positive derivative
order, although the original coefficient x need not. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

variable (u : Site) (r : Bool)

def rate := c (orientation r*u.N)
def H := u.k⁻¹
def normalized (z : Ser) := derivative ℂ z / u.rate r

theorem rate_ne : u.rate r ≠ 0 :=
  HahnSeries.C_ne_zero (mul_ne_zero (j_ne r) u.N_ne)

theorem rate_sq : (u.rate r)^2 = -u.n^2 := by
  rw [rate,← map_pow,mul_pow,j_sq,map_mul,map_neg,map_one,map_pow]
  change -1*(u.n^2) = _
  ring

theorem normalized_clock : u.normalized r (u.clock r) = u.clock r := by
  rw [normalized,u.clock_D]
  exact mul_div_cancel_left₀ _ (u.rate_ne r)

theorem normalized_H : u.normalized r u.H = (u.X r - u.U r)*u.H := by
  rw [normalized,H,derivative_inv u.kn,u.dk]
  unfold U X P rate
  field_simp [u.kn]
  ring

theorem normalized_X :
    u.normalized r (u.X r) = (u.X r)^2-1+u.H^4-2*u.H*u.T/u.n := by
  have hd : derivative ℂ (u.rate r) = 0 := derivative_C _
  have hn := u.rate_ne r
  change derivative ℂ (u.x/u.rate r)/u.rate r =
    (u.x/u.rate r)^2-1+u.H^4-2*u.H*u.T/u.n
  rw [div_eq_mul_inv u.x,derivative_mul,derivative_inv hn,hd,neg_zero,zero_mul,mul_zero,add_zero,
    show derivative ℂ u.x*(u.rate r)⁻¹/u.rate r = derivative ℂ u.x/(u.rate r)^2 by ring,← div_eq_mul_inv u.x,div_pow]
  rw [u.rate_sq,u.dx]
  unfold T H
  field_simp [u.kn,u.nz]
  ring

theorem normalized_free (hf : u.free) :
    u.normalized r (u.freeTilt r) =
      2*(u.H^4 - 2*u.H*u.T/u.n)/(u.X r+1)^2 / u.clock r^2 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn := (u.free_unit r hf).2.2.1
  have ht := u.clock_ne r
  have hv := u.rate_ne r
  have hd := (div_eq_iff hv).mp (u.normalized_X r)
  have hc := (div_eq_iff hv).mp (u.normalized_clock r)
  rw [normalized,freeTilt,div_eq_mul_inv _ (u.clock r^2),div_eq_mul_inv (u.X r-1),
    derivative_mul,derivative_mul,derivative_inv hn,derivative_inv (pow_ne_zero _ ht),
    map_add,map_sub,derivative_one,hd,sq (u.clock r),derivative_mul,hc]
  field_simp [u.nz]
  ring

theorem drift_small (hf : u.free) (hy : OrdGe u.o u.Y (-1)) :
    OrdGe u.o (u.normalized r (u.freeTilt r)) 1 := by
  have hx := (u.free_unit r hf).2
  have ht := u.clock_unit r
  have hi : OrdGe u.o u.H 1 := .of_eq (by rw [H,u.ho.inv u.kn,u.ok,neg_neg])
  have hb : OrdGe u.o u.T 0 := (u.ho.ge_div hy u.kn).mono (by rw [u.ok]; norm_num)
  have he := u.ho.ge_div (u.ho.ge_mul (u.ho.ge_mul (u.bounded (ofNat_mem _ 2)) hi) hb) u.nz
  have hh : OrdGe u.o (u.H^4 - 2*u.H*u.T/u.n) 1 :=
    u.ho.ge_sub ((u.ho.ge_pow hi 4).mono (by norm_num)) (he.mono (by rw [u.no]; norm_num))
  rw [u.normalized_free r hf]
  exact (u.ho.ge_div (u.ho.ge_div (u.ho.ge_mul (u.bounded (ofNat_mem _ 2)) hh)
    (pow_ne_zero _ hx.2.1)) (pow_ne_zero _ ht.2.1)).mono
    (by rw [u.ho.pow hx.2.1,u.ho.pow ht.2.1,hx.2.2,ht.2.2]; norm_num)

end
end QS.ClockExclusion.Site
