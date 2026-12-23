module

public import QS.Lib.ClockCurveExclusionOrbitEnd
public import QS.Lib.ClockCurveExclusionCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Separate the local spin estimates from compactness. The logarithmic calculation supplies just the
leading and constant terms. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField ActiveClock MomentField IntermediateField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def f := 2*u.F

def cross := u.K * u.x * u.p + c u.n*u.Y

def spinDiff (r v : ℂ) :=
  derivative ℂ u.K - 2*c (u.n*r)*u.A - c v*derivative ℂ u.f

def spinDef (a b : ℂ) := u.K - c a*(u.offset b)^2

def RatesOrd := Ordinary u.z (derivative ℂ u.K) ∧ Ordinary u.z (derivative ℂ u.f)

theorem c_f : laurentConj u.f = u.f := by rw [f,map_mul,map_ofNat,u.cF]

theorem f_mem : u.f ∈ u.E := by
  have hk : u.K ∈ u.E := pow_mem u.state.1 2
  have hx := u.state.2.2.2.1
  exact mul_mem (ofNat_mem _ 2) (div_mem (add_mem (mul_mem hk (add_mem (one_mem _)
    (div_mem (pow_mem hx 2) (pow_mem (C_mem u.E u.n) 2)))) (inv_mem hk)) (ofNat_mem _ 2))

theorem cross_eq : 2*u.cross = c u.n*derivative ℂ u.A + c u.n^2*(u.f-2*u.K) := by
  have hn := u.cn
  have hk := u.nK
  have h₂ := two_ne
  rw [cross,A,div_eq_mul_inv,derivative_mul,derivative_inv hn,derivative_C,
    derivative_mul,u.DK,u.Dx,u.pn,f,F]
  field_simp
  ring

theorem cf_rate : laurentConj (derivative ℂ u.f) = derivative ℂ u.f := by
  rw [← derivative_laurentConj,u.c_f]

theorem f_rate {p : Place} (h : Ordinary u.z (derivative ℂ u.f))
    (hp : u.f ∈ p.reg) : derivative ℂ u.f ∈ p.reg := by
  rcases lt_trichotomy (p.o u.z) 0 with h₀|h₀|h₀
  · exact (EndPlace.mk p h₀).D_ge u.f_mem hp
  · exact h p h₀
  · have hl : p.bar.o u.z < 0 := by rw [u.phase.flip]; exact neg_neg_of_pos h₀
    have hh := (EndPlace.mk p.bar hl).D_ge u.f_mem
      (show u.f ∈ p.bar.reg from p.bar_mem.mpr (by rwa [u.c_f]))
    have hd := p.bar_mem.mp (show derivative ℂ u.f ∈ p.bar.reg from hh)
    rwa [u.cf_rate] at hd

theorem c_diff {r v : ℂ} (hr : conj r = r) (hv : conj v = v) :
    laurentConj (u.spinDiff r v) = u.spinDiff r v := by
  rw [spinDiff,map_sub,map_sub,← derivative_laurentConj,u.cK,map_mul,map_mul,map_ofNat,
    conj_c,map_mul,hr,u.n_conj,u.cA,map_mul laurentConj,conj_c,hv,u.cf_rate]

theorem c_def {a b : ℂ} (ha : conj a = a) (hb : conj b = b) :
    laurentConj (u.spinDef a b) = u.spinDef a b := by
  rw [spinDef,map_sub,u.cK,map_mul,conj_c,ha,map_pow,offset,map_sub,map_mul,map_ofNat,
    u.cF,conj_c,hb]

structure SpinTop (u : Curve) (r a v b : ℂ) : Prop where
  nr : r ≠ 0
  na : a ≠ 0
  cr : conj r = r
  ca : conj a = a
  cv : conj v = v
  cb : conj b = b
  J2 : ∀ p : EndPlace u, u.spinDef a b ∈ p.reg
  J3 : ∀ p : EndPlace u, ∃ e : ℂ, conj e = -e ∧ p.small (u.spinDiff r v - c e)

end

end QS.ClockCurve.Curve
