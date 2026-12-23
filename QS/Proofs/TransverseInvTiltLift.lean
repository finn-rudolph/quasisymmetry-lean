module

public import QS.Proofs.TransverseInvRoot
public import QS.Proofs.TransverseInvDrift
public import QS.Proofs.TransverseInvDominant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! In a linear chart the coefficient of X follows from the coefficient of K(p-2X). Apply the
power rule twice to X²/K minus its residue. This works even if one of the first coefficients
vanishes. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable [CharZero LField] {z : Jet LField} {o : LField → ℚ} {y : ℝ}
variable {J u v : LField} {θ σ : ℚ} {w : Lift}

theorem PlaceData.improve {a : ℚ} {x : LField} (p : PlaceData z o J u θ σ)
    (m : x ∈ z.curve J) (b : Higher o x 0) (d : OrdGe o (z.D x) a) : OrdGe o x (a+θ) := by
  by_cases n : x = 0
  · exact Or.inl n
  obtain ⟨k,e⟩ := p.leading m n (b.lt n).ne'
  exact Or.inr (by linarith [d.resolve_left k])

theorem Oriented.lag_bounds (h : Oriented z o y v) (p : PlaceData z o J u θ σ)
    {F : LField} {a : ℝ} (q : OrdGe o (z.K*F-algebraMap ℝ LField a*v) 0) :
    OrdGe o (z.K*F) (o v) ∧ OrdGe o F (-o v) := by
  have k := left_ne_zero_of_mul_eq_one p.flow.unit
  have t := h.pole
  have b : OrdGe o (z.K*F) (o v) := by
    have r := p.over.times (p.over.ge a) (show OrdGe o v (o v) from Or.inr le_rfl)
    simpa only [sub_add_cancel] using p.over.ge_add (q.mono t.le) r
  have c := p.over.ge_div b k
  rw [mul_div_cancel_left₀ _ k,← h.order] at c
  exact ⟨b,c.mono (by linarith)⟩

def Jet.offset (z : Jet LField) (y : ℝ) := z.r*z.X^2-algebraMap ℝ LField y

theorem Path.offset (h : Path z) (y : ℝ) :
    z.D (z.offset y) =
      2*z.r*(z.X*(2*z.r*z.T-z.r^2) - (z.r*z.X^2)*lag z) := by
  rw [Jet.offset,h.der.sub,h.der.mul,h.der.const,h.der.sq,h.dr,h.dX,lag]
  linear_combination 2*z.r*z.X^2*(z.p-2*z.X)*h.unit

theorem Path.offset_next (h : Path z) (y d : ℝ) (v : LField) :
    z.D (z.offset y-z.r*algebraMap ℝ LField (y*d)) =
      2*z.r*(z.X*(2*z.r*z.T-z.r^2) - z.offset y*lag z -
        algebraMap ℝ LField y*(lag z-algebraMap ℝ LField d*v) +
        algebraMap ℝ LField (y*d)*(z.p-z.X-v)) := by
  rw [h.der.sub,h.offset,h.der.mul,h.dr,h.der.const,Jet.offset,map_mul]
  ring

set_option maxHeartbeats 900000 in -- the inequalities involve two successive leading orders
theorem Path.tilt_lift (h : Path z) (p : PlaceData z o J u θ σ)
    (a : LinearEnd z o y) (b : Oriented z o y v)
    (t : OrdGe o (w.spin z-algebraMap ℝ LField w.a*v) 0)
    (l : OrdGe o (lag z-algebraMap ℝ LField w.d*v) 0) :
    OrdGe o (v^2*(z.X-v)-algebraMap ℝ LField (y*w.d/2)*v) 0 := by
  let c := algebraMap ℝ LField
  have r := p.over
  have hv := b.pole
  have hk := b.order
  have g : OrdGe o v (o v) := Or.inr le_rfl
  obtain ⟨lb,dl⟩ := b.lag_bounds p (F := z.p-2*z.X) l
  have st := (b.lag_bounds p (F := z.T-c w.t) t).2
  have T : OrdGe o z.T 0 := by
    simpa only [sub_add_cancel,c] using r.ge_add (st.mono (by linarith : 0 ≤ -o v)) (r.ge w.t)
  obtain ⟨m,e,d⟩ := b.leading
  have hx := r.add_exact b.nz rfl d e
  rw [show v+(z.X-v) = z.X by ring] at hx
  have hp := r.add_exact hx.1 hx.2 dl (by linarith)
  rw [show z.X+(z.p-2*z.X) = z.p-z.X by ring] at hp
  have sp := p.speed_order (by linarith)
  have ht : θ = -o v := by linarith [hp.2]
  have R := OrdGe.of_eq (r.recip h.toRates)
  have X := OrdGe.of_eq hx.2
  have m0 : z.offset y ∈ z.curve J :=
    sub_mem (mul_mem p.reciprocal (pow_mem p.X 2)) ((z.curve J).algebraMap_mem y)
  have b0 : Higher o (z.offset y) 0 := a.2.2
  have reg : OrdGe o (z.X*(2*z.r*z.T-z.r^2)) 0 := by
    have rt := r.ge_mul (r.times (r.num 2) R) T
    exact (r.ge_mul X (r.ge_sub rt ((r.square R).mono (by linarith)))).mono (by linarith)
  have first : OrdGe o (z.offset y) (-(2*o v)) := by
    have off := r.ge_add b0.ge (r.ge y)
    rw [Jet.offset,sub_add_cancel] at off
    have i := r.ge_sub (reg.mono hv.le) (r.times off lb)
    have j := r.ge_mul (r.times (r.num 2) R) i
    have dj : OrdGe o (z.D (z.offset y)) (-o z.K + o v) := by rw [h.offset y]; exact j
    exact (p.improve m0 b0 dj).mono (by linarith)
  have half : OrdGe o (z.X-v) (-o v) := by
    have e2 := r.add_exact (mul_ne_zero two_ne_zero b.nz)
      (show o (2*v) = o v by rw [r.mul _ _ two_ne_zero b.nz,r.numOrd 2,zero_add]) d e
    rw [show 2*v+(z.X-v) = z.X+v by ring] at e2
    have i := r.ge_mul first (show OrdGe o z.K (o z.K) from Or.inr le_rfl)
    rw [show z.offset y*z.K = (z.X-v)*(z.X+v) by
      rw [Jet.offset]; linear_combination z.X^2*h.unit + b.root] at i
    have j := r.ge_div i e2.1
    rw [mul_div_cancel_right₀ _ e2.1,e2.2] at j
    exact j.mono (by linarith)
  have L : OrdGe o (z.p-z.X-v) 0 := by
    rw [show z.p-z.X-v = z.p-2*z.X+(z.X-v) by ring]
    exact (r.ge_add dl half).mono (by linarith)
  have second : OrdGe o (z.offset y-z.r*c (y*w.d)) (-(3*o v)) := by
    have i := r.ge_sub reg ((r.ge_mul first lb).mono (by linarith))
    have j := r.ge_add (r.ge_sub i (r.mul0 (r.ge y) l)) (r.mul0 (r.ge (y*w.d)) L)
    have d2 := r.ge_mul (r.times (r.num 2) R) j
    have dd : OrdGe o (z.D (z.offset y-z.r*algebraMap ℝ LField (y*w.d))) (-o z.K + 0) := by
      rw [h.offset_next y w.d v]
      exact d2
    have small : Higher o (-(z.r*c (y*w.d))) 0 :=
      ⟨_,by linarith,r.ge_neg (r.ge_mul R (r.ge (y*w.d)))⟩
    have sm : Higher o (z.offset y-z.r*c (y*w.d)) 0 := by
      rw [sub_eq_add_neg]
      exact b0.add r small
    exact (p.improve (sub_mem m0 (mul_mem p.reciprocal ((z.curve J).algebraMap_mem _)))
      sm dd).mono (by linarith)
  have i := r.ge_mul second (show OrdGe o z.K (o z.K) from Or.inr le_rfl)
  have j := r.ge_sub (i.mono (by linarith : -o v ≤ -(3*o v)+o z.K))
    ((r.square half).mono (by linarith))
  have eq : v^2*(z.X-v)-c (y*w.d/2)*v =
      v*((z.offset y-z.r*c (y*w.d))*z.K-(z.X-v)^2)/2 := by
    dsimp only [c]
    rw [Jet.offset,map_div₀,map_ofNat]
    linear_combination (-v*(z.X^2-algebraMap ℝ LField (y*w.d))/2)*h.unit - (v/2)*b.root
  rw [eq]
  exact (r.ge_div (r.ge_mul g j) two_ne_zero).mono (by rw [r.numOrd 2]; linarith)

end

end QS.RankTransverse.V
