module

public import QS.Lib.ClockUnitPlaceLayer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two imaginary parts at m=1 give B and then C₂₁. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

namespace Tuned

open Form
open scoped ComplexConjugate

variable {j U V : ℂ} {w : Sample u v} {z : ℕ → ℂ} (e : Tuned w j)

include e

theorem cj : conj j = -j := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.js.trans Complex.I_sq.symm) with h | h <;>
    rw [h] <;> simp

theorem project {f : Form} (hp : (Lift.projected f).val (point w j U V 1 z) = 0) :
    f.val (point w j U V 1 z) = 0 := by
  change w.k*w.k * (((-1:ℤ):ℂ) * (j * (w.k*w.k * f.val (point w j U V 1 z)))) = 0 at hp
  rw [← pow_two] at hp
  have hp := (mul_eq_zero.mp hp).resolve_left w.kn
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_eq_zero] at hp
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (Sample.j_ne e.js))).resolve_left w.kn

theorem B_zero (hp : Lift.detN.val (point w j U V 1 z) = 0) : u.B = 0 := by
  simp only [Lift.detN,prod,sum,Lift.B,Lift.I,Lift.J,Lift.N,Lift.delta,Form.sq,Form.val] at hp
  push_cast at hp
  change -7056*(u.B*u.B)+(-48816*(j*(u.B*(u.n*u.n)))+(-34128*((u.d.profiles.I₂:ℂ)*u.n)+
    (56448*(((u.d.profiles.b 0 2:ℂ)+ -1*u.d.profiles.b 2 0)*
      (u.d.profiles.b 0 2+ -1*(u.d.profiles.b 2 0:ℂ)))+
    (42336*u.d.profiles.b 2 0+(-21168*u.d.profiles.b 0 2+(28224*u.d.profiles.b 1 2+7056)))))) = 0 at hp
  have hc := congrArg (starRingEnd ℂ) hp
  have hb : conj u.B = u.B := Complex.conj_ofReal _
  simp only [map_add,map_mul,map_neg,map_one,map_ofNat,map_zero,hb,u.n_conj,e.cj,
    Complex.conj_ofReal] at hc
  apply mul_left_cancel₀ (mul_ne_zero (Sample.j_ne e.js) (pow_ne_zero 2 u.nn))
  linear_combination (hc-hp)/97632

theorem C_zero (hb : u.B = 0) (hp : Lift.detM.val (point w j U V 1 z) = 0) : u.C₂₁ = 0 := by
  let X := point w j U V 1 z
  have hB : Lift.B.val X = 0 := hb
  have hK : Lift.K.val X = w.k^2 := (pow_two _).symm
  change Lift.detM.val X = 0 at hp
  simp only [Lift.detM,prod,sum,hB,hK,Lift.I,Lift.J,Lift.N,Lift.delta,Form.sq,Form.val,
    zero_mul,mul_zero,zero_add] at hp
  push_cast at hp
  change 432*((u.d.profiles.I₂:ℂ)*u.n)+(9216*
    (((u.d.profiles.b 0 2:ℂ)+ -1*u.d.profiles.b 2 0)*
      (u.d.profiles.b 0 2+ -1*(u.d.profiles.b 2 0:ℂ)))+(864*u.d.profiles.b 0 2+
    (-1728*u.d.profiles.b 2 0+(4608*u.d.profiles.b 1 2+
      (-1008+ -2160*(j*(u.C₂₁*w.k^2))))))) = 0 at hp
  have hk : conj (w.k^2) = w.k^2 := by
    rw [e.k,hb]
    simp [map_ofNat]
  have hc := congrArg (starRingEnd ℂ) hp
  have hC : conj u.C₂₁ = u.C₂₁ := Complex.conj_ofReal _
  simp only [map_add,map_mul,map_neg,map_one,map_ofNat,map_zero,hk,hC,u.n_conj,e.cj,
    Complex.conj_ofReal] at hc
  apply mul_left_cancel₀ (mul_ne_zero (Sample.j_ne e.js) w.kn)
  linear_combination (hc-hp)/4320

end Tuned

theorem Variation.integer {j U V : ℂ} {w : Sample u v} (h : Variation w j r 1 true)
    (hc : Lift.Checks) (hk : First v r u.k w.k (w.k*U)) (hq : At v (component u j / S u / r) V) :
    u.B = 0 ∧ u.C₂₁ = 0 := by
  obtain ⟨z,hi⟩ := h.input hk hq
  obtain ⟨hM,hN⟩ := Lift.projections h hi
  have hb := h.toTuned.B_zero (h.toTuned.project (Lift.read h.toTuned hN hc.projectN))
  exact ⟨hb,h.toTuned.C_zero hb (h.toTuned.project (Lift.read h.toTuned hM hc.projectM))⟩

end

end QS.ClockCurve.Curve.UnitPlace
