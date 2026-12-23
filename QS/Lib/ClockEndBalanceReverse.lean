module

public import QS.Lib.ClockEndBalanceReverseCode
public import QS.Lib.ClockEndBalanceStationaryRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The N and M combination fixes the first-wave amplitude at
negative half speed and is already impossible at negative unit
speed. Thus a single further C₄₂ coefficient suffices. -/

public section

namespace QS.ClockCurve.Curve.Rates.Stationary

open ActiveClock RowLift Slice.Lift Cap.Boundary Envelope

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b l m : ℂ} (f : Stationary w s t a b l m)
include f

theorem reverse_rule (hs : s = -1) (j : Packed.Rule) (hj : j ∈ Reverse.rules) :
    j.Holds (finite w s t a b l m).env := by
  let z := finite w s t a b l m
  by_cases he : j ∈ reduce u₀
  · exact Point.reduced f.fit (Point.q_bounded f.fit rfl) _ he
  have h₁ : j ≠ prof u₀ := by intro e; exact he (by simp [reduce,e])
  have h₂ : j ∉ elementary := fun ht => he (by simp [reduce,standard,ht])
  have hv : j = Reverse.orient ∨ j = halfA ∨ j = Reverse.unitB := by
    simpa [Reverse.rules,h₁,h₂,or_assoc] using hj
  rcases hv with rfl|rfl|rfl
  · change Packed.Gives z.env (Packed.const (-1)) (((1:ℤ):ℂ)*((s:ℂ)*1))
    simpa [hs] using Packed.num z.env (-1)
  · change Packed.Gives z.env (asPacked Cap.Boundary.A) (((2:ℤ):ℂ)*((w.index u.k:ℂ)*(a*1)))
    have hh : 2*(w.index u.k:ℂ)*a = a := by
      by_cases ha : a = 0
      · rw [ha,mul_zero]
      rw [show 2*(w.index u.k:ℂ) = 1 by exact_mod_cast f.pair.ma ha,one_mul]
    rw [Int.cast_ofNat,mul_one,← mul_assoc,hh]
    exact embed z.env _
  · change Packed.Gives z.env (asPacked Cap.Boundary.B) (((1:ℤ):ℂ)*((w.index u.k:ℂ)*(b*1)))
    have hh : (w.index u.k:ℂ)*b = b := by
      by_cases hb : b = 0
      · rw [hb,mul_zero]
      have ht := f.pair.mb hb
      rw [show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div]] at ht
      rw [show (w.index u.k:ℂ) = 1 by exact_mod_cast (show w.index u.k = 1 by linarith),one_mul]
    rw [Int.cast_one,one_mul,mul_one,hh]
    exact embed z.env _

theorem reverse_eq (hs : s = -1) (hM : testM = true) (hN : testN = true)
    (hR : Reverse.test = true) :
    -96*(2*(w.index u.k:ℂ)+1)*(w.index u.k+1)^2 + 444*a - 72*l + 216*m = 0 := by
  let z := finite w s t a b l m
  have hf : z.Fits w := f.fit
  have ht := Point.bounded hf rfl
  unfold testM Cap.check at hM
  unfold testN at hN
  have hm : Reverse.m.val z.env = 0 := ht.equation (d := 2) (l := jet_M_0) hf.signed.hk
    (Bool.and_eq_true_iff.mp hM).1 z.m_zero
  have hn : Reverse.n₃.val z.env = 0 := ht.equation (d := 4) (l := jet_N_0) hf.signed.hk
    (Bool.and_eq_true_iff.mp hN).1 (show Cert.eval z.jets jet_N_0 = 0 from u.four_rows.2)
  have hh := ((Packed.num z.env 1152).mul (embed z.env Reverse.combine)).rewriteAll (f.reverse_rule hs)
  have he := hh.checked (embed z.env Reverse.target) hR
  have hv : Reverse.row.val z.env = 0 := by
    simpa [Reverse.combine,Reverse.target,Form.prod,Form.val,Form.cube,Form.sq,hm,hn,
      z.j_val,z.n_val,z.u.nn,Complex.I_ne_zero,eq_comm] using he
  simp only [Reverse.row,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,z.r_val,z.a_val,
    show Rates.U.val z.env = l from rfl,show Rates.V.val z.env = m from rfl,
    show z.r = w.index u.k from rfl,show z.a = a from rfl] at hv
  push_cast at hv
  linear_combination hv

end QS.ClockCurve.Curve.Rates.Stationary
