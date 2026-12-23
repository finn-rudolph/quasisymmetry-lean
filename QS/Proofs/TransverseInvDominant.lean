module

public import QS.Proofs.TransverseInvPlaceData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite nonzero K comparison. After using Riccati on the cubic term T G, the only terms
that can dominate in Q are 4 D²G and 2 X²G if the relative speed has lower order of growth. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

def Jet.remainder (z : Jet F) : F :=
  let I := algebraMap ℝ F z.c.I
  let j := algebraMap ℝ F z.c.j
  let e := algebraMap ℝ F z.c.e
  let P := algebraMap ℝ F z.c.P
  2*z.K*z.D z.p + ((4*I^2-6*z.K)*z.X-4*z.r*j)*z.p +
    (4*j*z.X + (4*z.r*I^2+4*e-12))*z.T + z.K*(2-e)*z.X^2 +
    (z.r*(2-e)+4*I-2*P)

set_option maxHeartbeats 1000000 in -- regroup the differential identity for Q
theorem Flow.grouped (h : Flow z) (hq : z.Q = 0) :
    4*z.D (z.D z.G) + 2*z.X^2*z.G =
      (8*z.p+2*z.X)*z.D z.G +
      (4*z.X*(z.p-z.X)+6*z.D z.X-2*z.r^2+8*z.r*algebraMap ℝ F z.c.I)*z.G -
      4*z.r*z.cross - z.remainder := by
  simp only [Jet.G,h.der.add,h.der.sq,h.der.mul,h.der.ofNat,h.dX,Jet.cross,Jet.remainder]
  rw [Jet.Q] at hq
  linear_combination 3*hq

theorem Over.square (ho : Over o) {x : F} {q : ℚ} (hx : OrdGe o x q) :
    OrdGe o (x^2) (2*q) := by simpa using ho.ge_pow hx 2

theorem Over.times (ho : Over o) {x y : F} {q : ℚ} (hx : OrdGe o x 0) (hy : OrdGe o y q) :
    OrdGe o (x*y) q := by simpa using ho.ge_mul hx hy

theorem Over.components (ho : Over o) {a b : ℚ} (hg : OrdGe o z.G (2*a))
    (hp : OrdGe o z.p b) (hab : a ≤ b) : OrdGe o z.T a := by
  apply ho.sqrt
  simpa only [Jet.G,add_sub_cancel_left] using ho.ge_sub hg (ho.square (hp.mono hab))

namespace PlaceData

variable (h : PlaceData z o J u θ σ)
include h

theorem reciprocal_unit (hk : o z.K = 0) : OrdGe o z.r 0 :=
  OrdGe.of_eq (by rw [h.over.recip h.flow.toRates,hk,neg_zero])

theorem remainder_bound (hk : o z.K = 0) {d a : ℚ} (hd : 0 ≤ d) (ha : a ≤ -2*d) (ht : θ ≤ d)
    (hx : OrdGe o z.X (-d)) (hp : OrdGe o z.p (-d)) (hw : OrdGe o z.T (a+d)) :
    OrdGe o z.remainder a := by
  have v := h.over
  have k := OrdGe.of_eq hk
  have r := h.reciprocal_unit hk
  have i := v.ge z.c.I
  have j := v.ge z.c.j
  have e := v.ge z.c.e
  have n := v.ge_sub (v.num 2) e
  have b := v.ge_sub (v.mul0 (v.num 4) (v.sq0 i)) (v.mul0 (v.num 6) k)
  have b' := v.ge_sub (v.times b hx)
    ((v.mul0 (v.mul0 (v.num 4) r) j).mono (by linarith))
  have c := v.ge_sub (v.ge_add (v.mul0 (v.mul0 (v.num 4) r) (v.sq0 i))
    (v.mul0 (v.num 4) e)) (v.num 12)
  have c' := v.ge_add (v.times (v.mul0 (v.num 4) j) hx) (c.mono (by linarith))
  have last := v.ge_sub (v.ge_add (v.mul0 r n) (v.mul0 (v.num 4) i))
    (v.mul0 (v.num 2) (v.ge z.c.P))
  exact v.ge_add (v.ge_add (v.ge_add (v.ge_add
    ((v.times (v.mul0 (v.num 2) k) (h.lower h.p hp)).mono (by linarith))
    ((v.ge_mul b' hp).mono (by linarith)))
    ((v.ge_mul c' hw).mono (by linarith)))
    ((v.times (v.mul0 k n) (v.square hx)).mono (by linarith))) (last.mono (by linarith))

set_option maxHeartbeats 1000000 in -- combine the weighted bounds term by term
theorem dominant (hq : z.Q = 0) (hk : o z.K = 0) {d b ε : ℚ}
    (he : 0 < ε) (hd : ε ≤ d) (hg : o z.G ≤ -ε)
    (hb : 0 ≤ b) (hb' : b ≤ ε) (bs : b ≤ σ) (ht : θ ≤ d-ε+b)
    (hx : OrdGe o z.X (-d+b)) :
    OrdGe o (4*z.D (z.D z.G) + 2*z.X^2*z.G) (o z.G-2*d+ε) := by
  have v := h.over
  have r := h.reciprocal_unit hk
  have g : OrdGe o z.G (o z.G) := Or.inr le_rfl
  have l := h.speed_unit hk
  have p : OrdGe o z.p (-d+b) := by
    have e := h.sigma_pos
    simpa only [sub_add_cancel] using
      v.ge_add (l.mono (by linarith : -d+b ≤ -θ+σ)) hx
  have t : OrdGe o z.T (o z.G-2*d+ε+d) :=
    v.components (g.mono (by linarith)) p (by linarith)
  have m := h.remainder_bound hk (by linarith : 0 ≤ d) (by linarith : o z.G-2*d+ε ≤ -2*d)
    (by linarith) (hx.mono (by linarith)) (p.mono (by linarith)) t
  have a := v.ge_mul (v.ge_add (v.times (v.num 8) p) (v.times (v.num 2) hx)) (h.lower h.G g)
  have s := h.sigma_pos
  have w := v.ge_add ((v.ge_mul (v.times (v.num 4) hx) l).mono
      (by linarith : -2*d+ε ≤ (-d+b)+(-θ+σ)))
    ((v.times (v.num 6) (h.lower h.X hx)).mono (by linarith))
  have w' := v.ge_add (v.ge_sub w ((v.mul0 (v.num 2) (v.sq0 r)).mono (by linarith)))
    ((v.mul0 (v.mul0 (v.num 8) r) (v.ge z.c.I)).mono (by linarith))
  rw [h.flow.grouped hq]
  exact v.ge_sub (v.ge_sub (v.ge_add (a.mono (by linarith)) ((v.ge_mul w' g).mono (by linarith)))
    ((v.times (v.mul0 (v.num 4) r) h.angular).mono (by linarith))) m

end PlaceData

end

end QS.RankTransverse.V
