module

public import QS.Lib.ClockMixedPoleChart
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! No change of phase is needed for either ordinary profile.
Reality of L uses the nonzero pivot in the correction equation. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock PressureRowModel
open scoped ComplexConjugate

noncomputable section

def params (u : Curve) (r L t h : ℂ) : Parameters :=
  ⟨u.n,u.g,t,r,L,h,fun i => (vars u.d i u.s : ℂ),u.amp⟩

variable {u : Curve} {r L t h : ℂ}

theorem Root.real_L (hr : Root u.g) (hc : u.Coeff r L) (hb : u.B = 0) : conj L = L := by
  have he : 6*(2*u.g-1)*(u.g+1) ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · have h₃ := (mul_eq_zero.mp h₁).resolve_left (by norm_num)
      have hg : u.g = 1/2 := by linear_combination h₃/2
      rcases hr with hf | hl <;> norm_num [fastEq,linearEq,hg] at *
    · have hg := eq_neg_of_add_eq_zero_left h₂
      rcases hr with hf | hl <;> norm_num [fastEq,linearEq,hg] at *
  have hg := u.real_g.mpr hb
  have hd : conj u.D₀ = u.D₀ := by rw [u.star_D,hb,mul_zero,sub_zero]
  have hw : conj u.W = u.W := by rw [W,map_mul,u.n_conj,Complex.conj_ofReal]
  have e := hc.m
  unfold correction at e
  have es := congrArg (starRingEnd ℂ) e
  simp only [map_zero,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,hg,hd,hw,
    Complex.conj_ofReal] at es
  apply mul_left_cancel₀ he
  linear_combination es - e

theorem valid (hr : Root u.g) (hc : u.Coeff r L) (hb : u.B = 0) (ht : t^2 = u.g)
    (hh : conj h = h) (hm : u.present 2 2) : (params u r L t h).Valid := by
  have hg := u.real_g.mpr hb
  have hc' := hc.real_C hg
  have hd : u.D₀ = (params u r L t h).D₀ := by
    rw [D₀,hb,mul_zero,zero_add]
    rfl
  refine ⟨u.nn,hc.ng,hc.nr,ht,u.n_conj,hg,hr.real_L hc hb,hh,
    fun _ _ _ => Complex.conj_ofReal _,hb,hc',?_,?_,?_,?_,hc.f,u.amp22.mpr hm,?_⟩
  · have he := u.Δ_eq
    rw [hb,mul_zero,sub_zero] at he
    exact he
  · have he := hc.profile
    rw [hc',mul_zero,sub_zero] at he
    exact he
  · have he := hc.a
    rw [first,hd] at he
    exact he
  · have he := hc.b
    rw [second,hd] at he
    exact he
  · have he := hc.m
    rw [correction,hd] at he
    exact he

structure Approx {u : Curve} (w : EndPlace u) (m : ℕ) (j : JetData) : Prop where
  x : Fits w m u.x j.x
  P : Fits w m u.P j.P
  y : Fits w m (u.Y/u.k) j.y
  Z : Fits w m (u.z/u.k) j.Z

namespace Approx

variable {w : EndPlace u} {m : ℕ} {j : JetData} (a : Approx w m j)
include a

theorem p : Fits w m u.p j.p := by rw [u.pn]; exact a.P.add a.x

theorem inv : Fits w m u.k⁻¹ j.h := by
  have he := (Fits.phase w m).mul a.Z
  simpa only [JetData.h,q,← mul_div_assoc,inv_mul_cancel₀ u.nz,one_div] using he

theorem ric (r L t h : ℂ) : Polynomial.X^(m+1) ∣ j.ric (params u r L t h) := by
  have hr := ((a.x.pow 2).add (((Fits.num w m u.n).pow 2).mul
    ((Fits.one w m).sub (a.inv.pow 4)))).add (((Fits.num w m (2*u.n)).mul a.y).mul a.inv)
  have he := (a.x.D u.state.2.2.2.1).sub hr
  have heq : LaurentSeries.derivative ℂ u.x =
      u.x^2+c u.n^2*(1-u.k⁻¹^4)+c (2*u.n)*(u.Y/u.k)*u.k⁻¹ := by
    rw [u.Dx,K,map_mul,map_ofNat,inv_pow]
    have hn := u.nk
    field_simp
  rw [heq,sub_self] at he
  exact he.vanishes

theorem link (r L t h : ℂ) : Polynomial.X^(m+1) ∣ j.link (params u r L t h) := by
  have he := ((a.Z.D (div_mem u.E_z u.state.1)).add (a.P.mul a.Z)).sub
    ((Fits.num w m (Complex.I*u.n)).mul a.Z)
  have heq : LaurentSeries.derivative ℂ (u.z/u.k) + u.P*(u.z/u.k) =
      c (Complex.I*u.n)*(u.z/u.k) := by
    rw [div_eq_mul_inv,TaylorField.derivative_mul,TaylorField.derivative_inv u.nk,u.Dz,Curve.P]
    have hn := u.nk
    field_simp
    ring
  rw [heq,sub_self] at he
  exact he.vanishes

end Approx

end

end QS.ClockCurve.Curve.Mixed
