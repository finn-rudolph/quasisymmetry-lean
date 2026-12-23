module

public import QS.Lib.IndependentClockExclusionHeavyValues
public import QS.Lib.IndependentClockExclusionLocalD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.IntermediateField

/-! Divide all three balances by the square of the signed clock
rate. The right-hand sides are integral polynomials, to permit direct
specialization in the valuation ring. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock LaurentSeries TaylorField MomentField

noncomputable section

variable (u : Site) (r : Bool)

def logSpin := u.h/u.rate r
def forcing := u.W/(u.rate r)^2

theorem rate_mem : u.rate r ∈ u.F := C_mem _ _
theorem rate_ord : u.o (u.rate r) = 0 := u.unit (u.rate_mem r) (u.rate_ne r)

theorem scaled_derivative (y : Ser) :
    u.normalized r (y/u.rate r) = derivative ℂ y/(u.rate r)^2 := by
  have hd : derivative ℂ (u.rate r) = 0 := derivative_C _
  rw [normalized,div_eq_mul_inv y,derivative_mul,derivative_inv (u.rate_ne r),hd]
  ring

theorem scaled_W (hy : u.Y ≠ 0) :
    u.normalized r (u.forcing r) =
      (u.logSpin r-2*u.U r+2*u.X r)*u.forcing r := by
  have hn : derivative ℂ u.n = 0 := derivative_C _
  have hd : derivative ℂ (u.rate r) = 0 := derivative_C _
  have hw : derivative ℂ u.W = (u.h-2*u.p+2*u.x)*u.W := by
    rw [W,div_eq_mul_inv,derivative_mul,derivative_inv (pow_ne_zero _ u.kn),
      derivative_mul,hn,sq,derivative_mul,u.dk]
    unfold Site.h P
    field_simp [u.kn,hy]
    ring
  rw [forcing,normalized,div_eq_mul_inv u.W,derivative_mul,
    derivative_inv (pow_ne_zero _ (u.rate_ne r)),hw,sq,derivative_mul,hd]
  change _ = (u.h/u.rate r-2*(u.p/u.rate r)+2*(u.x/u.rate r)) * _
  ring

theorem scaled_X :
    Higher u.o (u.normalized r (u.X r)-((u.X r)^2-1+2*u.forcing r)) 0 := by
  have hs : Higher u.o ((u.k^4)⁻¹) 0 := by
    right
    rw [u.ho.inv (pow_ne_zero _ u.kn),u.ho.pow u.kn,u.ok]
    norm_num
  rw [u.normalized_X,forcing,u.rate_sq]
  convert hs using 1
  unfold H T W
  field_simp [u.kn,u.nz]
  ring

variable {u} {b : ℚ}

theorem remove_rate_sq {y : Ser} (he : Higher u.o ((u.rate r)^2*y) 0) :
    Higher u.o y 0 :=
  kill (pow_mem (u.rate_mem r) 2) (pow_ne_zero _ (u.rate_ne r)) he

namespace Heavy

variable (h : u.Heavy b)
include h

theorem scaled_q :
    Higher u.o (4*u.normalized r (u.logSpin r) -
      (2*u.U r*u.X r+8*u.U r*u.logSpin r+2*u.X r*u.logSpin r-
        8*u.logSpin r^2+6*u.forcing r+1)) 0 := by
  have hh := h.q
  rw [show u.n^2 = -(u.rate r)^2 by rw [u.rate_sq,neg_neg]] at hh
  apply remove_rate_sq r
  apply kill (ofNat_mem _ 2) two_ne
  convert hh using 1
  rw [logSpin,u.scaled_derivative,forcing,eQ,qMain]
  rw [show u.U r = u.p/u.rate r from rfl,show u.X r = u.x/u.rate r from rfl]
  field_simp [u.rate_ne r]
  ring

theorem scaled_m :
    Higher u.o (8*u.normalized r (u.U r) -
      (32*u.U r^2-20*u.U r*u.X r-48*u.U r*u.logSpin r-21*u.X r^2-
        26*u.X r*u.logSpin r+64*u.logSpin r^2+2)) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hh := (h.q.mul_ge u.ho (u.bounded (u.rational (31/2)))).mono
    (show (0:ℚ) ≤ 0+0 by norm_num)
  have ht := hh.sub u.ho h.m
  rw [show u.n^2 = -(u.rate r)^2 by rw [u.rate_sq,neg_neg]] at ht
  apply remove_rate_sq r
  convert ht using 1
  rw [show u.U r = u.p/u.rate r from rfl,show u.X r = u.x/u.rate r from rfl,
    logSpin]
  rw [u.scaled_derivative,eQ,eM,qMain,mMain]
  push_cast
  field_simp [u.rate_ne r]
  ring

theorem scaled_c :
    Higher u.o (13*u.logSpin r*u.X r+5*u.X r^2+10*u.forcing r-1) 0 := by
  have hh := h.curl
  rw [show u.n^2 = -(u.rate r)^2 by rw [u.rate_sq,neg_neg]] at hh
  apply remove_rate_sq r
  convert hh using 1
  rw [show u.X r = u.x/u.rate r from rfl,logSpin,forcing]
  field_simp [u.rate_ne r]
  ring

end Heavy
end
end QS.ClockExclusion.Site
