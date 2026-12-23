module

public import QS.Proofs.TransverseAlgRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Derivative estimates for coefficients on the curvature field and the Riccati error in the
signed comparison. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc Tilt

variable {z : Jet F} {v : QS.MixedArc.Place F} {J j : F} {H : ℝ} {m : ℚ}
variable {s : Scale v} {p t R S p1 : F}

namespace Pole

variable (h : Pole v z J H m)
include h

theorem ed {a : F} (ha : a ∈ unitBase J z.K) : z.euler a ∈ unitBase J z.K := by
  rw [base_eq] at ha ⊢
  exact h.state.base_euler h.moving h.imag _ ha

theorem dE (a : F) : z.D a = (z.p-z.X)*z.euler a := by
  rw [Jet.euler,mul_div_cancel₀]
  intro e
  exact h.moving (by rw [h.state.dK,e,mul_zero])

theorem dA : z.D (A z) = 4*(z.p-z.X)*A z := by
  have f := h.state
  simp only [A,d,f.der.div_ofNat,f.der.mul,f.der.sub,f.der.sq,f.der.ofNat,f.der.const,f.dK]
  ring

theorem dSpin : z.D (spin z) = 2*(z.p-z.X)*aux z := by
  have f := h.state
  have e := h.fixed
  rw [offset,f.der.add,f.der.div_ofNat,f.dK] at e
  simp only [spin,aux,d,f.der.mul,f.der.add,f.der.sub,f.der.neg,f.der.ofNat,
    f.der.div_ofNat,f.der.const,f.der.one,f.dK]
  linear_combination -2*e

theorem dAux : z.D (aux z) = 2*(z.p-z.X)*aux z := by
  have f := h.state
  simp only [aux,d,f.der.mul,f.der.sub,f.der.ofNat,f.der.div_ofNat,f.der.const,f.dK]
  ring

theorem rate (c : Chart s z p t R S) : Lead s 1 (z.p-z.X) p := by
  have x : Lead s 1 z.X 0 := Lead.low (h.pair.pole.bound.mono
    (by push_cast; linarith [s.gap]))
  simpa using c.lp.sub x

theorem rateD (c : Chart s z p t R S) (dp : Lead s 2 (z.D z.p) p1) :
    Lead s 2 (z.D (z.p-z.X)) p1 := by
  rw [h.state.der.sub]
  simpa using dp.sub (c.dX h.state.toFlow)

theorem coeffD (c : Chart s z p t R S) {a : F} (ha : a ∈ unitBase J z.K) :
    Lead s 1 (z.D a) (p*z.euler a) := by
  rw [h.dE a]
  exact (h.rate c).mul (.same s (h.reg (h.ed ha)))

theorem coeffDD (c : Chart s z p t R S) (dp : Lead s 2 (z.D z.p) p1)
    {a : F} (ha : a ∈ unitBase J z.K) :
    Lead s 2 (z.D (z.D a)) (p1*z.euler a+p*(p*z.euler (z.euler a))) := by
  rw [h.dE a,h.state.der.mul]
  exact ((h.rateD c dp).mul (.same s (h.reg (h.ed ha)))).add
    ((h.rate c).mul (h.coeffD c (h.ed ha)))

theorem d2X : z.D (z.D z.X) =
    2*z.X*z.D z.X + (2*z.D z.r*z.T+2*z.r*z.D z.T) - 2*z.r*z.D z.r := by
  rw [h.state.dX,h.state.der.sub,h.state.der.add,h.state.der.sq,h.state.der.mul,
    h.state.der.mul,h.state.der.sq,h.state.der.ofNat,h.state.dX]
  ring

end Pole

namespace SignedPole

variable (h : SignedPole v z J H m j)
include h

theorem dx_bound (l : 2 ≤ m) : v.Bound (z.D z.X) (-m) := by
  rw [h.state.dX]
  exact (((h.pair.pole.bound.pow 2).mono (by norm_num; linarith)).add
    ((((v.num 2).mul h.r).mul h.big).bound.mono (by linarith))).sub
      ((h.r.bound.pow 2).mono (by norm_num; linarith))

theorem ddx_bound (l : 2 ≤ m) (dt : v.Bound (z.D z.T) (-2*m)) :
    v.Bound (z.D (z.D z.X)) (-2*m) := by
  have a := ((v.num 2).mul h.r).mul h.slope
  have r : v.Bound (z.D z.r) (-m) := by
    rw [h.state.dr]
    exact a.neg.bound.mono (by linarith)
  rw [h.d2X]
  have b := ((v.num 2).mul h.r).bound
  have c := (((v.num 2).bound.mul r).mul h.big.bound).mono (by linarith : -2*m ≤ 0 + -m + -m)
  exact (((((v.num 2).mul h.pair.pole).bound.mul (h.dx_bound l)).mono (by linarith)).add
    (c.add ((b.mul dt).mono (by linarith)))).sub ((b.mul r).mono (by linarith))

theorem large (hs : v.Bound (area z) (-m)) (n : A z ≠ 0) : 2 ≤ m := by
  have e := ((h.unit h.mem_A n).mul (h.pair.pole.pow 2)).le (h.zed hs)
  norm_num at e
  linarith

theorem axd (hs : v.Bound (area z) (-m)) :
    Lead h.scale 2 (A z*z.X*z.D z.X) 0 := by
  apply Lead.low
  by_cases a : A z = 0
  · rw [a,zero_mul,zero_mul]; exact v.zero _
  exact (((h.reg h.mem_A).mul h.pair.pole.bound).mul (h.dx_bound (h.large hs a))).mono
    (by simp only [scale,Nat.cast_ofNat]; linarith)

theorem axdd (hs : v.Bound (area z) (-m)) :
    Lead h.scale 3 (A z*((z.D z.X)^2 + z.X*z.D (z.D z.X))) 0 := by
  apply Lead.low
  by_cases a : A z = 0
  · rw [a,zero_mul]; exact v.zero _
  have l := h.large hs a
  have t := (h.diff_T (h.chart hs)).bound
  have dt : v.Bound (z.D z.T) (-2*m) := by simpa [scale] using t
  have b := h.pair.pole.bound.mul (h.ddx_bound l dt)
  have c := ((h.dx_bound l).pow 2).mono (by norm_num <;> linarith : -1 + -2*m ≤ ↑(2:ℕ)* -m)
  exact ((h.reg h.mem_A).mul (c.add b)).mono (by simp only [scale,Nat.cast_ofNat]; linarith)

end SignedPole

end Joint

end

end QS.RankTransverse.V
