module

public import QS.Proofs.TransverseAlgDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Compute the signed rotation jets before specializing at the pole. This last comparison has
precision one higher than the contact. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc Tilt

variable {z : Jet F} {v : QS.MixedArc.Place F} {J j : F} {H : ℝ} {m : ℚ}

namespace SignedPole

variable (h : SignedPole v z J H m j)
include h

theorem rot1 (hs : v.Bound (area z) (-m)) :
    z.D (area z) = 4*(z.p-z.X)*(A z*z.X^2) + 2*(A z*z.X*z.D z.X) +
      2*(z.p-z.X)*aux z*z.T + spin z*z.D z.T + z.D (rem z) := by
  have f := h.state
  rw [h.eq hs]
  simp only [f.der.mul,f.der.add,f.der.sq,h.dA,h.dSpin]
  ring

theorem rot2 (hs : v.Bound (area z) (-m)) :
    z.D (z.D (area z)) =
      (4*z.D (z.p-z.X)+16*(z.p-z.X)^2)*(A z*z.X^2)
      + 16*(z.p-z.X)*(A z*z.X*z.D z.X)
      + 2*(A z*((z.D z.X)^2 + z.X*z.D (z.D z.X)))
      + 2*(z.D (z.p-z.X)+2*(z.p-z.X)^2)*aux z*z.T
      + 4*(z.p-z.X)*aux z*z.D z.T
      + spin z*z.D (z.D z.T) + z.D (z.D (rem z)) := by
  have f := h.state
  rw [h.rot1 hs]
  simp only [f.der.mul,f.der.add,f.der.sq,f.der.ofNat,h.dA,h.dSpin,h.dAux]
  ring

theorem rot1_lead (hs : v.Bound (area z) (-m)) :
    Lead h.scale 2 (z.D (area z)) (rotD z j (angle z j)) := by
  have c := h.chart hs
  have w := h.rate c
  have k := Lead.same h.scale (h.reg h.mem_aux)
  have g := Lead.same h.scale (h.reg h.mem_spin)
  have a := (((Lead.num h.scale 4).mul w).mul (h.ax hs)).add
    ((Lead.num h.scale 2).mul (h.axd hs))
  have b := (a.add ((((Lead.num h.scale 2).mul w).mul k).mul h.t)).add
    (g.mul (h.diff_T c))
  refine (b.add (h.coeffD c h.mem_rem).lift).replace (h.rot1 hs).symm ?_
  unfold rotD
  ring

theorem rot2_lead (hs : v.Bound (area z) (-m)) :
    Lead h.scale 3 (z.D (z.D (area z))) (rotDD z j (angle z j)) := by
  have c := h.chart hs
  have w := h.rate c
  have dw := h.rateD c (h.diff_p c)
  have k := Lead.same h.scale (h.reg h.mem_aux)
  have g := Lead.same h.scale (h.reg h.mem_spin)
  have a := (((Lead.num h.scale 4).mul dw).add ((Lead.num h.scale 16).mul w.sq)).mul (h.ax hs)
  have b := (a.add (((Lead.num h.scale 16).mul w).mul (h.axd hs))).add
    ((Lead.num h.scale 2).mul (h.axdd hs))
  have d := dw.add ((Lead.num h.scale 2).mul w.sq)
  have e := (b.add ((((Lead.num h.scale 2).mul d).mul k).mul h.t)).add
    ((((Lead.num h.scale 4).mul w).mul k).mul (h.diff_T c))
  have f := e.add (g.mul (h.diff_TT c (h.rot1_lead hs)))
  refine (f.add (h.coeffDD c (h.diff_p c) h.mem_rem).lift).replace (h.rot2 hs).symm ?_
  unfold rotDD
  ring

theorem cmp (hs : v.Bound (area z) (-m)) :
    v.Bound (test (ratio z) (d z) (angle z j)) (m-1) :=
  h.test_bound (h.chart hs) (h.rot1_lead hs) (h.rot2_lead hs)

theorem eq_angle :
    z.euler (angle z j) =
      angle z j * (2 + 2*(z.D z.X/z.X)/(z.p-z.X) - z.euler z.p/z.p) := by
  have f := h.state
  have t : z.D j = 0 := f.der.deriv_eq_zero_of_sq_eq_neg_one h.signed
  simp only [Jet.euler,angle,f.der.div (mul_ne_zero (by norm_num : (4:F) ≠ 0) h.pole.ne),
    d,f.der.sq,f.der.mul,f.der.sub,f.der.neg,f.der.ofNat,f.der.const,t,f.dK]
  field_simp [h.pole.ne,h.pair.pole.ne,h.slope.ne]
  ring

theorem log_p (hs : v.Bound (area z) (-m)) :
    v.Small (z.euler z.p/z.p - vel z (angle z j)) 0 := by
  have p := h.diff_p (h.chart hs)
  have b : v.Bound (z.D z.p-z.p^2*vel z (angle z j)) (-m-1) :=
    p.err.mono (by simp only [scale,Nat.cast_ofNat]; linarith)
  have e := (h.pair.pole.mul h.pole).bound.mul p.coeff
  have q := ((b.add (e.mono (by linarith))).div h.slope).div h.pole
  rw [show (z.D z.p - z.p^2*vel z (angle z j) + z.X*z.p*vel z (angle z j)) /
      (z.p-z.X)/z.p = z.euler z.p/z.p - vel z (angle z j) by
        rw [Jet.euler]; field_simp [h.pole.ne,h.slope.ne]; ring] at q
  exact q.small (by linarith [h.lt])

theorem limit (hs : v.Bound (area z) (-m)) :
    v.Small (ratio z*z.euler (angle z j) -
      4*angle z j*(ratio z + d z + angle z j)) 0 := by
  have q : v.Small (z.D z.X/z.X/(z.p-z.X)) 0 := by
    rw [h.state.dX]
    have a := ((v.num 2).mul h.r).mul h.big
    have l := h.lt
    have b : v.Small (z.X^2+2*z.r*z.T-z.r^2) (-m-1) :=
      (((h.pair.pole.pow 2).bound.small (by norm_num; linarith)).add
        (a.bound.small (by linarith))).sub ((h.r.bound.pow 2).small (by norm_num; linarith))
    exact ((b.div h.pair.pole).div h.slope).mono (by linarith)
  have f := (((v.num 2).bound.mulS q).mono (by norm_num : (0:ℚ) ≤ 0+0)).sub (h.log_p hs)
  have k := (h.reg (units h.pair h.norm).1).mul (h.angle_bound hs)
  have t := (k.mulS f).mono (by norm_num : (0:ℚ) ≤ 0+0+0)
  convert t using 1
  rw [h.eq_angle,vel,ratio]
  field_simp [h.k.ne,h.g.ne,h.pole.ne,h.slope.ne,h.pair.pole.ne]
  ring

theorem data (hs : v.Bound (area z) (-m)) : Data v z J m :=
  ⟨h.big.bound,j,h.signed,h.mem,h.angle_bound hs,h.cmp hs,fun _ => h.limit hs⟩

end SignedPole

end Joint

end

end QS.RankTransverse.V
