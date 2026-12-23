module

public import QS.Proofs.AlgStarBand
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The mixed band at the actual Laurent germs. Use cW, before
restricting to the section, to retain the extra equation when all
three of x, Y and 1-t² are nonzero. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open Cert Symbols PressurePlace

noncomputable section

variable {w : Polar} {u : Signed w} (f : u.Regular) (v : ℕ → ℂ)
  (hn : w.n*algebraMap ℂ Germ (v 3) = 1) (ha : v 19 = 0)

include hn ha in
theorem top_scaled :
    4*(w.c^3*Cert.eval (w.input v) top) =
    Form.value (fun i => w.c^Tests.weight i*w.input v i) mixedBand := by
  have he : Form.value (fun i => w.c^Tests.weight i*w.input v i) discarded = 0 := by
    simp only [discarded,Form.value,Form.scale,Polar.input,Tilt.initial,Tilt.input,
      Tests.weight,ha,map_zero,zero_mul,mul_zero,one_mul,pow_zero,hn,Int.cast_one,
      sub_self,add_zero]
  rw [MTest.scaled _ _ hom bound,← add_zero (Form.value _ mixedBand),← he,
    ← Form.value,← Form.checked _ band_ok,
    eval_mulP _ _ _ (by decide +kernel),eval_cons,mono_zero,eval_nil]
  norm_num

theorem h_val : Form.value v hForm = 16*profileH v := by
  simp only [hForm,profileH,profileD,Form.sq,Form.scale,Form.value]
  push_cast
  ring

def product (f : u.Regular) (v : ℕ → ℂ) : u.horizon :=
  correction u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (algebraMap ℂ _ (profileD v))
    (algebraMap ℂ _ (profileH v)) (f.δ u.a₀)

include hn ha in
theorem product_val :
    4*(w.c^3*Cert.eval (w.input v) top) = (product f v).val := by
  let z := fun i => w.c^Tests.weight i*w.input v i
  have hd : Form.value z Symbols.profile = algebraMap ℂ Germ (profileD v) := by
    simp only [z,Symbols.profile,Form.value,Form.scale,Polar.input,Tilt.initial,Tilt.input,
      Tests.weight,pow_zero,one_mul,profileD,map_sub,map_add,map_mul,map_intCast]
  have hh : Form.value z hForm = 16*algebraMap ℂ Germ (profileH v) := by
    rw [← map_ofNat (algebraMap ℂ Germ) 16,← map_mul,← h_val]
    simp only [hForm,Form.sq,Form.scale,Form.value,hd,map_mul,map_add,map_sub,
      map_intCast]
    simp only [z,Tests.weight,Polar.input,Tilt.initial,Tilt.input,pow_zero,one_mul,profileD]
  have hx : z 4 = w.x := by change w.c^1*w.X = w.X*w.c; rw [pow_one,mul_comm]
  have ht : z 12 = w.v := by change w.c^1*w.T = w.T*w.c; rw [pow_one,mul_comm]
  have hp : z 5 = 1 := by change w.c^1*w.p = 1; rw [pow_one,w.cp u.hp]
  have hk : z 0^2 = w.Y*(1-u.t^2) := by
    change (w.c^1*w.k)^2 = w.Y*(1-u.t^2)
    rw [pow_one,mul_pow,w.coefficient u.hp,Polar.coef,t,mul_pow,u.sign]
    ring
  have he : z 6 = w.a-u.b*u.t := by rw [u.rate]; exact w.p1 u.hp
  have hm : z 12*z 13 = u.t*(u.b-w.a*u.t) := by
    rw [ht,show z 13 = w.M from w.t1 u.hp,Polar.M]
    rw [mul_sub,mul_comm u.t u.b,u.rate,show u.t*(w.a*u.t) = w.a*u.t^2 by ring,t,mul_pow,u.sign]
    ring
  have hb : u.b^2 = -w.B^2 := by rw [Signed.b,mul_pow,show (-u.J)^2 = -1 by rw [← u.sign]; ring]; ring
  have hs : u.t*u.s = w.v*w.S := by
    unfold t s
    linear_combination -w.v*w.S*u.sign
  have hq : z 7 = w.D w.a+(w.a-u.b*u.t)*w.a+w.a^2+u.b^2-u.t*(u.s+2*w.a*u.b) := by
    rw [show z 7 = w.P from w.p2 u.hp,w.da u.hp,Polar.P,Polar.H,Polar.N,hb,mul_add,
      hs,show u.t*(2*w.a*u.b) = 2*w.a*(u.b*u.t) by ring,u.rate,Polar.L]
    ring
  rw [top_scaled v hn ha]
  change Form.value z mixedBand = _
  simp only [product,correction,Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_sub,
    Subalgebra.coe_pow,Subalgebra.coe_neg]
  simp only [mixedBand,Form.sq,Form.scale,Form.value,hd,hh,hm,hq,he,hp,hx]
  rw [← pow_two (z 0),hk]
  change _ = correction w.x u.t w.a u.b u.s w.Y (algebraMap ℂ Germ (profileD v))
    (algebraMap ℂ Germ (profileH v)) (w.D w.a)
  unfold correction
  rw [ht,show w.v*w.v = -(u.t^2) by rw [t,mul_pow,u.sign]; ring]
  push_cast
  ring

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
