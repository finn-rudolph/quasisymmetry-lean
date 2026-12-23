module

public import QS.Lib.ClockCurveExclusionHalfTop
public import QS.Lib.ClockCurveExclusionRefineRate
import QS.Lib.ClockCurveExclusionUnitBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Error after the constant term of F. The resonant Riccati
identity determines the derivative of the second tilt coefficient
to O(1/k), which gives the same precision in F after its constant.
No third-order indicial calculation is needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {r L t B : ℂ}

theorem EndPlace.cancel_reg (w : EndPlace u) {x y : Ser}
    (hn : x ≠ 0) (ho : w.o x = 0) (h : x*y ∈ w.reg) : y ∈ w.reg :=
  w.cancel hn ho h

theorem EndPlace.next_bound {x : Ser} (hm : x ∈ u.E) (hs : w.small x)
    (hd : u.k*derivative ℂ x ∈ w.reg) : u.k*x ∈ w.reg := by
  by_cases hn : x = 0
  · exact Or.inl (by rw [hn,mul_zero])
  obtain ⟨hne,ho⟩ := w.derivative_exact hm hn (hs.resolve_left hn).ne'
  have he := (w.mem.mp hd).resolve_left (mul_ne_zero u.nk hne)
  right
  rwa [w.law.mul _ _ u.nk hn,← ho,← w.law.mul _ _ u.nk hne]

namespace Expansion

variable (h : Expansion w r L t)
include h

theorem k_bound (ht : t ≠ 0) (hr : r ≠ 0) (hi : IntegralTop w r L) :
    u.k*(c u.n*u.k+c (t*r)*u.z+c (t*L)) ∈ w.reg := by
  have hn := mul_ne_zero two_ne_zero u.nn
  apply w.cancel_reg ((map_ne_zero c).mpr hn) (w.trivial _ hn)
  have hh := w.reg.sub_mem hi.1 (h.K_linear ht hr)
  convert hh using 1
  simp only [map_mul,map_ofNat,map_neg,map_div₀]
  have h₁ := u.nk
  have h₂ := (map_ne_zero c).mpr ht
  have h₃ := (map_ne_zero c).mpr hr
  field_simp
  ring

theorem p_bound (ht : t ≠ 0) (hr : r ≠ 0) (hi : IntegralTop w r L) :
    u.k*(u.firstSpeed-c (Complex.I*t*L)) ∈ w.reg := by
  have hq := h.k_bound ht hr hi
  have hm : u.k*(c u.n*u.k+c (t*r)*u.z+c (t*L)) ∈ u.E :=
    mul_mem u.state.1 (add_mem (add_mem (mul_mem (C_mem _ _) u.state.1)
      (mul_mem (C_mem _ _) u.E_z)) (C_mem _ _))
  have hd := (w.stable _ (show u.k*(c u.n*u.k+c (t*r)*u.z+c (t*L)) ∈ w.ring from ⟨hm,hq⟩)).2
  apply w.cancel_reg u.cn (w.trivial _ u.nn)
  convert w.reg.sub_mem hd (w.reg.mul_mem
    (w.reg.add_mem w.P_mem (w.const (Complex.I*u.n))) hq) using 1
  simp only [firstSpeed,derivative_mul,map_add,derivative_C,u.Dz,
    show derivative ℂ u.k = u.P*u.k by rw [P,div_mul_cancel₀ _ u.nk],map_mul]
  ring

theorem y_bound (ht : t ≠ 0) (hi : IntegralTop w r L) :
    u.k*(u.Y-c t*u.k-c (t^2*(2-L)/u.n)) ∈ w.reg := by
  have hn := mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 u.nn)) ht
  apply w.cancel_reg ((map_ne_zero c).mpr hn) (w.trivial _ hn)
  convert w.reg.sub_mem (w.reg.sub_mem hi.2 (w.reg.mul_mem (w.const u.g) hi.1))
    h.G_linear using 1
  have hh := u.nk
  field_simp
  ring

def jet2 (u : Curve) (t : ℂ) := u.k*(u.tilt+c (2*Complex.I*t))

theorem tilt_bound (ht : t ≠ 0) (hr : r ≠ 0) (hi : IntegralTop w r L) :
    u.k*derivative ℂ (jet2 u t) ∈ w.reg := by
  have hp := w.reg.add_mem h.speed.regular (w.const (Complex.I*t*L))
  rw [sub_add_cancel] at hp
  have hm := w.reg.mul_mem (w.reg.add_mem (w.reg.mul_mem (ofNat_mem _ 2) hp)
    h.regtilt) h.riccati
  have hy := w.reg.mul_mem (w.const (2*u.n)) (h.y_bound ht hi)
  have hn := w.reg.mul_mem (w.reg.pow_mem (w.const u.n) 2) (w.inv_mem h.hk.le)
  have hx := w.reg.mul_mem (w.const (2*Complex.I*t))
    (w.reg.add_mem (h.p_bound ht hr hi) h.riccati)
  rw [jet2,next_rate]
  convert w.reg.sub_mem (w.reg.sub_mem (w.reg.add_mem hm hy) hn) hx using 1
  have hd : c u.n*c (t^2*(2-L)/u.n) = c t^2*(2-c L) := by
    rw [← map_mul,mul_div_cancel₀ _ u.nn,map_mul,map_pow,map_sub,map_ofNat]
  have hh : u.k*u.K⁻¹ = u.k⁻¹ := by
    have hh' := u.nk
    rw [K]
    field_simp
  simp only [firstSpeed,tilt,map_mul,map_ofNat]
  linear_combination 2*u.k*hd + 2*u.k*c t^2*(2-c L)*ci_sq - c u.n^2*hh

theorem second_tilt (ht : t ≠ 0) (hr : r ≠ 0) (hi : IntegralTop w r L) :
    ∃ x, u.k*(jet2 u t-c x) ∈ w.reg := by
  have hm : jet2 u t ∈ u.E := mul_mem u.state.1 (add_mem u.tilt_E (C_mem _ _))
  obtain ⟨x,hx⟩ := w.residue (u.mem_E.mp hm) h.riccati u.nz w.pole.ne
  refine ⟨x,EndPlace.next_bound (sub_mem hm (C_mem _ _)) hx ?_⟩
  rw [map_sub,derivative_C,sub_zero]
  exact h.tilt_bound ht hr hi

theorem constant_F (ht : t ≠ 0) (hr : r ≠ 0) (hi : IntegralTop w r L) :
    ∃ d, u.k*u.errF r d ∈ w.reg := by
  obtain ⟨x,hx⟩ := h.second_tilt ht hr hi
  refine ⟨2*u.g*(L-1)-Complex.I*u.n*x,?_⟩
  have hh := w.reg.mul_mem h.riccati (w.reg.sub_mem h.regtilt (w.const (2*Complex.I*t)))
  have hn := w.reg.mul_mem (w.reg.pow_mem (w.const u.n) 2) (w.inv_mem h.hk.le)
  have hp := w.reg.add_mem (w.reg.mul_mem (w.const (2*Complex.I*u.n)) hx)
    (w.reg.mul_mem (w.const (4*t)) (h.k_bound ht hr hi))
  apply w.cancel_reg ((map_ne_zero c).mpr (two_ne_zero : (2:ℂ) ≠ 0)) (w.trivial _ two_ne_zero)
  convert w.reg.sub_mem (w.reg.add_mem hh hn) hp using 1
  have he : u.k*u.K⁻¹ = u.k⁻¹ := by
    rw [K]
    have hk := u.nk
    field_simp
  simp only [jet2,errF,topF,← h.spin,map_mul,map_pow,map_ofNat,map_sub,map_one]
  linear_combination u.k*u.scaledF_eq + c u.n^2*he +
    (4*c t^2*u.k+4*c t*c u.n*u.k^2)*ci_sq

theorem next_F (ht : t ≠ 0) (hr : r ≠ 0) (hi : IntegralTop w r L)
    (hs : w.small (u.errF r B)) : u.errF r B*u.z ∈ w.reg := by
  obtain ⟨d,hd⟩ := h.constant_F ht hr hi
  have hh := (w.small_inv h.hk).mul hd
  rw [inv_mul_cancel_left₀ u.nk] at hh
  have he : w.small (c (d-B)) := by
    convert hs.sub hh using 1
    simp only [map_sub,errF]
    ring
  rw [sub_eq_zero.mp he.const_zero] at hd
  have hm : u.z/u.k ∈ w.reg := Or.inr (by
    rw [w.law.div u.nz u.nk,h.eq_ord ht hr,sub_self])
  convert w.reg.mul_mem hd hm using 1
  have hn := u.nk
  field_simp

end Expansion

theorem Affine.refine_at (he : u.Affine L) (hL : conj L = L) (hB : conj B = B)
    (hc : FullAt w r L) (hi : IntegralTop w r L) (hs : w.small (u.errF r B))
    (hf : u.errF r B*u.z ∈ w.reg) : ∃ d, RefineAt w r L B d := by
  obtain ⟨a,ha,ha'⟩ := he.E
  refine ⟨((L+1)*B-2*a)/2,hc,?_,hf,?_⟩
  · rw [map_div₀,map_sub,map_mul,map_mul,map_add,hL,hB,ha',map_one,map_ofNat]
  have hd := w.D_small (sub_mem u.E_A (u.E_topA r L)) (hi.angle hc)
  rw [map_sub,u.D_topA] at hd
  have hh := hd.add (hs.mul (w.const (u.n*(L+1))))
  have hn := mul_ne_zero two_ne_zero u.nn
  apply Higher.cancel w.law ((map_ne_zero c).mpr hn) (w.trivial _ hn)
  have hg := u.defectE_eq L
  rw [ha,map_mul,map_ofNat] at hg
  unfold Place.small at hh
  convert hh using 1
  simp only [errF,map_mul,map_add,map_ofNat,map_div₀,map_one,map_sub]
  rw [mul_sub (2*c u.n),mul_comm 2 (c u.n),mul_assoc (c u.n) 2 (_/2),
    mul_div_cancel₀ _ two_ne]
  linear_combination hg

end

end QS.ClockCurve.Curve
