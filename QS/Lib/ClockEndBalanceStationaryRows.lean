module

public import QS.Lib.ClockEndBalanceStationaryCode
public import QS.Lib.ClockEndBalanceRatesOrigin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The stationary part of C₄₃ after subtraction of the M equation. -/

public section

namespace QS.ClockCurve.Curve.Rates.Stationary

open ActiveClock Slice.Lift Cap.Boundary Envelope

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b l m : ℂ}

theorem first_val (z : Point) : first.val z.env =
    -48*z.a^2-60*z.a-144*(z.r:ℂ)^2+192*z.r*z.s-72+
    144*(z.u.C₀-Complex.I*z.s*z.u.C₂₁) := by
  have h₀ : z.env 28 - z.env 30 = z.u.C₀ := rfl
  have h₁ : z.env 29 = z.u.C₂₁ := rfl
  rw [← h₀]
  simp only [first,Form.prod,Form.sum,Form.val,Form.sq,z.a_val,z.r_val,z.s_val,z.j_val,h₁]
  push_cast
  ring

theorem second_val (z : Point) : second.val z.env =
    -576*z.a^2-684*z.a-192*(z.r:ℂ)^3-1248*(z.r:ℂ)^2*z.s+1920*z.r-768*z.s+
      1728*(z.s*z.u.C₀-Complex.I*z.u.C₂₁)-72*z.l+216*z.m := by
  have h₀ : z.env 28 - z.env 30 = z.u.C₀ := rfl
  have h₁ : z.env 29 = z.u.C₂₁ := rfl
  have hu : Rates.U.val z.env = z.l := rfl
  have hv : Rates.V.val z.env = z.m := rfl
  rw [← h₀]
  simp only [second,Form.prod,Form.sum,Form.val,Form.sq,Form.cube,z.a_val,z.r_val,
    z.s_val,z.j_val,h₁,hu,hv]
  push_cast
  ring

variable (f : Stationary w s t a b l m) (hn : s = -1 → a = 0 ∧ b = 0)
include f hn

theorem positive : (s:ℂ)*a = a ∧ (s:ℂ)*b = b := by
  have hs : s = 1 ∨ s = -1 := f.fit.signed.sign
  rcases hs with h|h
  · simp [h]
  · simp [(hn h).1,(hn h).2]

theorem rule (j : Packed.Rule) (hj : j ∈ rules) : j.Holds (finite w s t a b l m).env := by
  let z := finite w s t a b l m
  rcases List.mem_append.mp hj with h|h
  · exact Point.reduced f.fit (Point.q_bounded f.fit rfl) _ h
  have he : j = positiveA ∨ j = positiveB ∨ j = halfA := by simpa using h
  rcases he with rfl|rfl|rfl
  · change Packed.Gives z.env (asPacked Cap.Boundary.A) (((1:ℤ):ℂ)*((s:ℂ)*(a*1)))
    rw [Int.cast_one,one_mul,mul_one,(f.positive hn).1]
    exact embed z.env _
  · change Packed.Gives z.env (asPacked Cap.Boundary.B) (((1:ℤ):ℂ)*((s:ℂ)*(b*1)))
    rw [Int.cast_one,one_mul,mul_one,(f.positive hn).2]
    exact embed z.env _
  · change Packed.Gives z.env (asPacked Cap.Boundary.A) (((2:ℤ):ℂ)*((w.index u.k:ℂ)*(a*1)))
    have hh : 2*(w.index u.k:ℂ)*a = a := by
      by_cases ha : a = 0
      · rw [ha,mul_zero]
      rw [show 2*(w.index u.k:ℂ) = 1 by exact_mod_cast f.pair.ma ha,one_mul]
    rw [Int.cast_ofNat,mul_one,← mul_assoc,hh]
    exact embed z.env _

theorem first_eq (hm : testM = true) :
    -48*a^2-60*a-144*(w.index u.k:ℂ)^2+192*w.index u.k*s-72+
      144*(u.C₀-Complex.I*s*u.C₂₁) = 0 := by
  let z := finite w s t a b l m
  have he : z.Fits w := f.fit
  have hs := Point.bounded he rfl
  have ht := hs.checked he.signed.hk hm (f.rule hn) z.m_zero
  have h₁ : first.val z.env = 0 := by
    simpa [Form.prod,Form.val,Form.sq,z.n_val,z.u.nn] using ht
  rw [first_val] at h₁
  exact h₁

theorem second_eq (hm : testM = true) (hn' : testN = true) :
    -96*(2*(w.index u.k:ℂ)-s)*(w.index u.k-s)^2+36*a-72*l+216*m = 0 := by
  let z := finite w s t a b l m
  have he : z.Fits w := f.fit
  have hs := Point.bounded he rfl
  unfold testN at hn'
  obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hn'
  let p := Cap.plug Chart.bounded.src low.wt 4 RowLift.jet_N_0
  have hl : p.val z.env = 0 := hs.equation (d := 4) (l := RowLift.jet_N_0) he.signed.hk hb
    (show Cert.eval z.jets RowLift.jet_N_0 = 0 from u.four_rows.2)
  have hL := ((Packed.num z.env 288).mul (embed z.env p)).rewriteAll (f.rule hn)
  have hR := (embed z.env goalN).rewriteAll (f.rule hn)
  have hv := hL.checked hR ht
  rw [hl,mul_zero] at hv
  have h₂ : second.val z.env = 0 := by
    simpa [goalN,Form.prod,Form.val,Form.sq,Form.cube,z.n_val,z.j_val,z.u.nn,Complex.I_ne_zero] using hv.symm
  rw [second_val] at h₂
  dsimp only [z,finite] at h₂
  have h₁ := f.first_eq hn hm
  have h₄ : s = 1 ∨ s = -1 := f.fit.signed.sign
  rcases h₄ with e|e
  · rw [e,Rat.cast_one] at h₁ h₂ ⊢
    linear_combination h₂-12*h₁
  · have ha := (hn e).1
    rw [e,Rat.cast_neg,Rat.cast_one,ha] at h₁ h₂ ⊢
    linear_combination h₂+12*h₁

end QS.ClockCurve.Curve.Rates.Stationary
