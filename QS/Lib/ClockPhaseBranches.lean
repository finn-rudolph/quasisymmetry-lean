module

public import QS.Lib.ClockPhaseGlobal
public import QS.Lib.ClockPhaseZero
public import QS.Lib.ClockPhaseUnit
public import QS.Lib.ClockPhaseSlowResult
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two uses of the same pole count. In the Laurent case poles must
be over K=0. In the other case all poles have the value 4I₂², since a pole over
K=0 forces I₂=0. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem laurent_regular (ht : u.LaurentA r L) (hv : v.o u.z = 0) : u.A ∈ v.reg := by
  have hp (w : Place) (hw : w.o u.z = 0) : u.topA r L ∈ w.reg :=
    w.reg.mul_mem (w.reg.neg_mem (w.const _)) (w.reg.sub_mem
      (w.reg.add_mem (w.reg.mul_mem (w.const _) (w.reg.pow_mem (Or.inr hw.ge) _))
        (w.reg.mul_mem (w.const _) (Or.inr hw.ge)))
      (w.reg.mul_mem (w.const _) (Or.inr hw.ge)))
  have hb : laurentConj (u.topA r L) ∈ v.reg := by
    rw [← v.bar_mem]
    apply hp
    rw [u.phase.flip,hv,neg_zero]
  obtain ⟨a,_,he⟩ := ht
  have hh := v.reg.add_mem (v.reg.add_mem (v.const a) (hp v hv)) hb
  rw [← he,scaledA] at hh
  simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 u.cn)] using
    v.reg.mul_mem (v.reg.pow_mem (v.inv_const u.n) 2) hh

theorem bad_zero (h : Frame u r L) (hp : Bad u v) (ha : u.A ∈ v.reg) : v.small u.K := by
  by_contra hn
  have hu := le_of_not_gt (fun e => hn (Or.inr e))
  have hr := v.div_mem (v.reg.add_mem (v.reg.add_mem
    (v.reg.pow_mem (h.ordinary hp.1).1 2) (v.reg.pow_mem ha 2)) v.reg.one_mem) hu
  apply hp.2
  rw [← u.F_id,mul_right_comm,mul_div_cancel_right₀ _ u.nK] at hr
  simpa only [map_ofNat,mul_div_cancel_left₀ _ two_ne] using v.div_const hr 2

theorem Frame.multiple (h : Frame u r L) (hp : Bad u v) (ht : u.LaurentA r L) : False := by
  apply exclude h hp (k := 0)
  refine ⟨map_zero _,fun _ hb => Near.zero.mpr (bad_zero h hb (laurent_regular ht hb.1)),?_⟩
  intro w hw
  have ha := laurent_regular ht hw.1
  have hz := bad_zero h hw ha
  obtain ⟨j,hj⟩ := h.zero_signed hw hz
  refine ⟨j,hj,?_⟩
  by_cases hd : w.small (derivative ℂ u.K)
  · exact Or.inl ⟨hd,hz⟩
  obtain ⟨hg,hq,_⟩ := zero_test h hw hj ⟨hz,hd⟩ (u.real_g.mp h.real)
  exact Or.inr ⟨hg,hq⟩

theorem Frame.at_residue (h : Frame u r L) (hp : Bad u v) (hd : u.d₀ = 3) :
    Near v u.K (4*(u.d.profiles.I₂:ℂ)^2) ∧ ∃ j, Signed u v j ∧
      ((v.small (derivative ℂ u.K) ∧ v.small u.K) ∨ (v.small u.G ∧ v.small (PhaseTest.q u j/u.K))) := by
  have hb := u.real_g.mp h.real
  rcases ((v.mem.mp (h.ordinary hp.1).1).resolve_left u.nK).eq_or_lt with hu|hz
  · obtain ⟨j,hj⟩ := h.unit_signed hp hu.symm
    obtain ⟨hk,he⟩ := unit_test h hp hu.symm hj hb hd
    exact ⟨hk,j,hj,Or.inr he⟩
  have hz' : v.small u.K := Or.inr hz
  obtain ⟨j,hj⟩ := h.zero_signed hp hz'
  have hv (hi : (u.d.profiles.I₂:ℂ) = 0) : Near v u.K (4*(u.d.profiles.I₂:ℂ)^2) := by
    simpa only [hi,zero_pow (by decide : 2 ≠ 0),mul_zero,Near.zero] using hz'
  by_cases hm : v.small (derivative ℂ u.K)
  · have hi := (PhaseSlow.slow_test h hp hj hz' hm).2
    exact ⟨hv hi,j,hj,Or.inl ⟨hm,hz'⟩⟩
  obtain ⟨hg,hq,hi⟩ := zero_test h hp hj ⟨hz',hm⟩ hb
  exact ⟨hv hi,j,hj,Or.inr ⟨hg,hq⟩⟩

theorem Frame.residue (h : Frame u r L) (hp : Bad u v) (hd : u.d₀ = 3) : False := by
  apply exclude h hp (k := 4*(u.d.profiles.I₂:ℂ)^2)
  exact ⟨by rw [map_mul,map_ofNat,map_pow,Complex.conj_ofReal],
    fun _ hw => (h.at_residue hw hd).1,fun _ hw => (h.at_residue hw hd).2⟩

end
end QS.ClockCurve.Curve.PhaseTest
