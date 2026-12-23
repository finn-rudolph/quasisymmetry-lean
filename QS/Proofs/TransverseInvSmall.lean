module

public import QS.Proofs.TransverseInvSignedLaws
public import QS.Proofs.TransverseInvReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A bounded X and a pole of p. Use the determinant of Q and C with columns V and U. The second
coefficient of Q is a unit, so it suffices to exclude spin orders g ≤ θ + ord p. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

variable {L : Type*} [Field L] [CharZero L] {f : Frame L} {m g θ : ℚ}

theorem Initial.first (h : Initial f m g θ) (u : f.U = 0) (d : Params L) :
    signedBaseQ d f = 2*d.K*m := by
  norm_num [signedBaseQ,u,h.P,falling]

set_option maxHeartbeats 1800000 in -- evaluate the two leading signed C coefficients
theorem Initial.determinant (h : Initial f m g θ) (u : f.U = 0) (d : Params L) :
    signedFrontQ d f*signedBaseC d f - signedBaseQ d f*signedFrontC d f =
      48*f.I*d.K*(m:L)*((g-θ:ℚ):L)*((g*(g-m-3*θ)+4*θ*m : ℚ):L) := by
  have q : signedFrontQ d f = 8*(g:L)*(g-θ) := by
    norm_num [signedFrontQ,u,h.E,h.P,h.B,falling]
    <;> ring
  have b : signedBaseC d f = 6*f.I*d.K*m*((m:L)-θ) := by
    norm_num [signedBaseC,
      u,h.T,h.P,falling]
    <;> ring
  have c : signedFrontC d f = 24*f.I*(2*(m:L)-g)*((g:L)-θ)*((g:L)-2*θ) := by
    norm_num [signedFrontC,
      u,h.E,h.P,h.B,falling]
    <;> ring
  rw [h.first u d,q,b,c]
  push_cast
  ring

theorem Initial.invertible (h : Initial f m g θ) (u : f.U = 0) (d : Params L)
    (k : d.K ≠ 0) (p : m < 0) (r : 0 ≤ g) (b : g ≤ θ+m) :
    signedFrontQ d f*signedBaseC d f - signedBaseQ d f*signedFrontC d f ≠ 0 := by
  have t : 0 < θ := by linarith
  have l : g - θ ≠ 0 := by linarith
  have c : g*(g-m-3*θ)+4*θ*m ≠ 0 := by
    apply ne_of_lt
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos r (by linarith))
      (mul_neg_of_pos_of_neg (by positivity) p)
  have j : f.I ≠ 0 := by
    intro i
    have e := h.I
    simp [i] at e
  rw [h.determinant u d]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) j) k) (Rat.cast_ne_zero.mpr p.ne)) (Rat.cast_ne_zero.mpr l))
    (Rat.cast_ne_zero.mpr c)

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {o : F → ℚ}

theorem Over.column (v : Over o) {a b x y : v.W} (eq : x*a+y*b = 0)
    (ny : y.val ≠ 0) (nb : residue v.W b ≠ 0) : o x.val ≤ o y.val := by
  have b0 : b.val ≠ 0 := fun e => nb (by rw [show b = 0 from Subtype.ext e,map_zero])
  have ob : o b.val = 0 := by
    rcases (v.mem_valuationSubring.mp b.property).resolve_left b0 |>.eq_or_lt with h|h
    · exact h.symm
    exact (nb (v.red_pos ⟨_,h,Or.inr le_rfl⟩)).elim
  have e : x.val*a.val = -(y.val*b.val) := congrArg Subtype.val (eq_neg_of_add_eq_zero_left eq)
  have d := v.ge_mul (show OrdGe o x.val (o x.val) from Or.inr le_rfl)
    (v.mem_valuationSubring.mp a.property)
  rw [e,add_zero] at d
  have l := d.resolve_left (neg_ne_zero.mpr (mul_ne_zero ny b0))
  rwa [v.neg (mul_ne_zero ny b0),v.mul _ _ ny b0,ob,add_zero] at l

variable {z : Jet F} {J I u : F} {σ : ℚ}

theorem PlaceData.small_absurd (p : PlaceData z o J u θ σ) (hq : z.Q = 0) (hc : z.C = 0)
    (hk : o z.K = 0) (a : 0 < θ+o z.p) (x : OrdGe o z.X 0) (w : Signed z o J I) : False := by
  let v := p.over
  letI : CharZero (ResidueField v.W) := v.char
  obtain ⟨d,hd,k⟩ := p.params hk
  obtain ⟨s,hs,h⟩ := p.frame w a.le (x.mono w.pole.le)
  have mv : v.W.subtype s.V = (z.frame I u⁻¹).V := congrArg Frame.V hs
  have mu : v.W.subtype s.U = (z.frame I u⁻¹).U := congrArg Frame.U hs
  have q : s.V*signedFrontQ d s+s.U*signedBaseQ d s = 0 := by
    apply v.W.subtype_injective
    rw [map_add,map_mul,map_mul,map_signedFrontQ,map_signedBaseQ,hd,hs,mv,mu,map_zero]
    exact w.val_Q p.flow u⁻¹ hq
  have c : s.V*signedFrontC d s+s.U*signedBaseC d s = 0 := by
    apply v.W.subtype_injective
    rw [map_add,map_mul,map_mul,map_signedFrontC,map_signedBaseC,hd,hs,mv,mu,map_zero]
    exact w.val_C p.flow u⁻¹ hc
  have eu : s.U.val = u⁻¹*z.p := congrArg Frame.U hs
  have ev : s.V.val = z.p*z.minus I := congrArg Frame.V hs
  have nu : s.U.val ≠ 0 := by rw [eu]; exact mul_ne_zero (inv_ne_zero p.u_ne) w.p
  have nv : s.V ≠ 0 := fun e => mul_ne_zero w.p w.b (ev.symm.trans (congrArg Subtype.val e))
  have ou : o s.U.val = θ+o z.p := by
    rw [eu,v.mul _ _ (inv_ne_zero p.u_ne) w.p,p.tilt_ord]
  have ov : o s.V.val = o z.G := by rw [ev]; exact w.orderV v u⁻¹
  have r : (s.map (residue v.W)).U = 0 := v.red_pos ⟨_,a,OrdGe.of_eq ou⟩
  have nb : residue v.W (signedBaseQ d s) ≠ 0 := by
    rw [map_signedBaseQ,h.first r]
    exact mul_ne_zero (mul_ne_zero two_ne_zero k) (Rat.cast_ne_zero.mpr w.pole.ne)
  have b := v.column q nu nb
  rw [ov,ou] at b
  have dt : signedFrontQ d s*signedBaseC d s-signedBaseQ d s*signedFrontC d s = 0 := by
    apply mul_left_cancel₀ nv
    linear_combination signedBaseC d s*q - signedBaseQ d s*c
  have e := congrArg (residue v.W) dt
  rw [map_sub,map_mul,map_mul,map_signedFrontQ,map_signedBaseC,map_signedBaseQ,
    map_signedFrontC,map_zero] at e
  exact h.invertible r _ k w.pole w.regular b e

end

end QS.RankTransverse.V
