module

public import QS.Lib.ClockCurveBranchRules
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

public section
namespace QS.ClockCurve.Curve.Branch.Check

open ActiveClock Packed Slice.Lift
open scoped ComplexConjugate

variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B} (h : Has z l)
variable (hr : conj z.u.g = z.u.g)

include h hr in
theorem justify {pre post : List Packed.Rule} (hp : Valid z pre) (hq : Valid z post) :
    Valid z (rules pre post) := by
  have ht := h.nt
  have hg := h.coeff.ng
  have hn := z.u.nn
  have ht' := fixed h hr
  unfold rules
  refine app (app (app (app (app (app (app (app (app (app (app (app hp
    (rep _ ?_)) (rep _ ?_)) (rep _ ?_)) (rep _ ?_)) ht') ht') ht') ht')
    (rep _ ?_)) hq) (rep _ ?_)) (rep _ ?_)
  · apply holds; norm_num [Point.env,Form.val]
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(z.t*(z.t⁻¹*1)))
    simpa only [mul_one,mul_inv_cancel₀ ht] using num z.env 1
  · change Gives z.env (Packed.v 49) (((1:ℤ):ℂ)*(z.t*(z.t*1)))
    rw [Int.cast_one,one_mul,mul_one,← pow_two,h.spin]
    exact var z.env 49
  · change Gives z.env (Packed.v 50) (((1:ℤ):ℂ)*(z.t⁻¹*(z.t⁻¹*1)))
    rw [Int.cast_one,one_mul,mul_one,← pow_two,inv_pow,h.spin]
    exact var z.env 50
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(z.u.g*(z.u.g⁻¹*1)))
    simpa only [mul_one,mul_inv_cancel₀ hg] using num z.env 1
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(z.u.n*(z.u.n⁻¹*1)))
    simpa only [mul_one,mul_inv_cancel₀ hn] using num z.env 1
  · change Gives z.env (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using num z.env (-1)

include h hr in
theorem apply_eq {pre post : List Packed.Rule} (hp : Valid z pre) (hq : Valid z post)
    {p : Packed} (hc : Gives z.env p 0) {f : Form} (he : eqn pre post p f = true) :
    f.val z.env = 0 := by
  have ha := ((num z.env den).mul hc).rewriteAll (rs := rules pre post) (justify h hr hp hq)
  have hb := (num z.env den).mul (embed z.env f)
  exact (mul_left_cancel₀ (by norm_num [den] : ((den:ℤ):ℂ) ≠ 0) (ha.checked hb he)).symm

theorem mult {p : Packed} (hp : Gives z.env p 0) (n : ℤ) :
    Gives z.env (mul n p) 0 := by simpa only [mul,mul_zero] using (num z.env n).mul hp

theorem valid2 (hs : z.s = 2) (hd : z.δ = 1) (hc : z.χ = 0) : Valid z at2 := by
  apply app
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> apply holds <;> norm_num [Point.env,hd,hc,Form.val]
  apply rep
  apply holds
  norm_num [Point.env,hs,Form.val]

theorem validP (hg : z.u.g = -1) (hd : z.u.d₀ = 26/3) : Valid z resonant := by
  refine app (app (rep _ ?_) (rep _ ?_)) (rep _ ?_) <;> apply holds <;>
    norm_num [Point.env,hg,hd,Form.val]

theorem valid3 (hd : z.u.d₀ = 3) : Valid z deg3 := by
  apply rep; apply holds
  norm_num [Point.env,hd,Form.val]

theorem validF (hg : z.u.g = -1/4) : Valid z frac := by
  refine app (rep _ ?_) (rep _ ?_) <;> apply holds <;> norm_num [Point.env,hg,Form.val]

theorem validI (hd : z.δ = 0) (hc : z.χ = 0) (hx : z.x = 0) : Valid z middle := by
  intro j hj
  simp only [middle,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl <;> apply holds <;> norm_num [Point.env,hd,hc,hx,Form.val]

theorem valid5 (hs : z.s = 5/2) (hd : z.δ = 0) (hc : z.χ = 1) (hx : z.x = -8) :
    Valid z at5 := by
  apply app
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> apply holds <;> norm_num [Point.env,hd,hc,hx,Form.val]
  apply rep; apply holds
  norm_num [Point.env,hs,Form.val]

theorem validL (hp : Valid z at5)
    (hu : z.k = 24*z.u.W/5+5*z.L-32*z.u.d₀/5+317/30)
    (hv : z.y = 24*z.u.W/5+12*z.L-12*z.u.d₀/5-164/15) : Valid z late := by
  refine app hp ?_
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl <;> apply holds <;>
    norm_num [Point.env,hu,hv,Form.sum,Form.val,W,L,d₀] <;> ring

end QS.ClockCurve.Curve.Branch.Check
