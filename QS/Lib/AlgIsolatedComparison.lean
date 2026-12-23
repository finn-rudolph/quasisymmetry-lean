module

public import QS.Lib.AlgIsolatedMotion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Both comparisons on the isolated spin chart use the same series for
the first-scale coordinates. In particular a zero first tilt means
a zero *series*, which justifies removing it from the second system. -/

@[expose] public section

namespace QS.Spin

open MomentField RankTransverse.V PowerSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {w : Chart F} {r t : F}

def error (w : Chart F) :=
  -5*w.b*w.x^2-9*w.b*w.u*w.x-12*w.a*w.b*w.x-5*w.s*w.x-
  20*w.a*w.b*w.u-4*w.s*w.u+4*w.b^2-12*w.a*w.s-4*w.b*w.u*w.s-2*w.D w.s

theorem Scale.constraint (q : Scale w r) :
    ∃ k, Form w 2 k ∧ 5*w.x^2+13*(w.x*w.a)+10*w.z = error w + k*w.z := by
  obtain ⟨k,hk,h⟩ := q.rows.spin 2 (by decide) le_rfl q.rows.b₂
    (q.rows.s₂ q.point) (q.rows.z₂ q.point)
  refine ⟨k,hk,?_⟩
  unfold angular at h
  unfold error
  linear_combination h

theorem Scale.high (q : Scale w r) : Form w 4 (error w) := by
  have hb := q.rows.b₂
  have hs := q.rows.s₃ q.point
  have ds := q.rows.diff q.point hs
  unfold error
  repeat' first | apply Form.add | apply Form.sub
  all_goals apply Form.mono
  all_goals
    repeat' first
    | apply Form.mul | apply Form.pow | apply Form.neg | apply Form.num
    | exact Form.x | exact Form.u | exact Form.a | exact hb | exact hs | exact ds | decide

structure First (w : Chart F) (r : F) where
  x : w.L
  u : w.L
  a : w.L
  b : w.L
  s : w.L
  z : w.L
  q : Scale w r
  X : Motion w r 1 1 w.x x
  U : Motion w r 1 1 w.u u
  A : Motion w r 1 1 w.a a
  B : Motion w r 1 2 w.b b
  S : Motion w r 1 3 w.s s
  Z : Motion w r 1 2 w.z z

theorem Scale.first (q : Scale w r) : Nonempty (First w r) := by
  obtain ⟨x,hx⟩ := q.get .x
  obtain ⟨u,hu⟩ := q.get .u
  obtain ⟨a,ha⟩ := q.get .a
  obtain ⟨b,hb⟩ := q.get q.rows.b₂
  obtain ⟨s,hs⟩ := q.get (q.rows.s₃ q.point)
  obtain ⟨z,hz⟩ := q.get (q.rows.z₂ q.point)
  exact ⟨⟨x,u,a,b,s,z,q,hx,hu,ha,hb,hs,hz⟩⟩

namespace First
open Motion

variable (h : First w r)
include h

theorem dx : w.δ h.x = h.x^2-h.x*h.a+2*h.z := by
  obtain ⟨c,hc,e⟩ := h.q.rows.dx
  apply h.X.diff.off _ ((h.X.sq.sub (h.X.mul h.A)).add ((num 2).mul h.Z))
  apply h.q.skip
  rw [e,show w.x^2-(w.a+w.b*w.u)*w.x+2*w.z+w.z^2*c-(w.x^2-w.x*w.a+2*w.z) =
    w.z^2*c-w.b*w.u*w.x by ring]
  exact ((((h.q.rows.z₂ h.q.point).pow 2).mul hc).mono (by decide)).sub
    ((Form.b.mul .u).mul .x)

theorem du : w.δ h.u = -h.b := by
  apply h.U.diff.off _ h.B.neg
  apply h.q.skip
  rw [h.q.rows.du,show -w.b*(1+w.u^2)- -w.b = -w.b*w.u^2 by ring]
  exact Form.b.neg.mul (Form.u.pow 2)

theorem db : w.δ h.b = h.s-h.a*h.b := by
  apply h.B.diff.off _ (h.S.sub (h.A.mul h.B))
  apply h.q.skip
  rw [h.q.rows.db,show w.s-(w.a+w.b*w.u)*w.b-(w.s-w.a*w.b) = -w.b*w.u*w.b by ring]
  exact (h.q.rows.b₂.neg.mul .u).mul .b

theorem dz : w.δ h.z = (2*h.x-2*h.u-h.a)*h.z := by
  apply h.Z.diff.off _ (((((num 2).mul h.X).sub ((num 2).mul h.U)).sub h.A).mul h.Z)
  apply h.q.skip
  rw [h.q.rows.dz,show (2*w.x-2*w.u-w.a-w.b*w.u)*w.z-(2*w.x-2*w.u-w.a)*w.z =
    -w.b*w.u*w.z by ring]
  exact (Form.b.neg.mul .u).mul (h.q.rows.z₂ h.q.point)

theorem da : 2*w.δ h.a = h.x*h.u+h.x*h.a+4*h.u*h.a-6*h.a^2+3*h.z := by
  obtain ⟨k,hk,e⟩ := h.q.rows.da 2 (by decide) le_rfl h.q.rows.b₂
    (h.q.rows.s₂ h.q.point) (h.q.rows.z₂ h.q.point)
  have he := ((h.X.mul h.U).add (h.X.mul h.A)).add (((num 4).mul h.U).mul h.A)
  apply ((num 2).mul h.A.diff).off _ ((he.sub ((num 6).mul h.A.sq)).add ((num 3).mul h.Z))
  apply h.q.skip
  rw [e,firstA]
  ring_nf
  repeat' first | apply Form.add
  all_goals apply Form.mono
  all_goals
    repeat' first
    | apply Form.mul | apply Form.neg | apply Form.num
    | exact Form.u | exact Form.a | exact Form.b | exact Form.z | exact hk | decide

theorem pressure : 16*h.b = 42*h.x^2+40*h.x*h.u+52*h.x*h.a-
    64*h.u^2+112*h.u*h.a-128*h.a^2 := by
  have e := ((num 42).mul h.X.sq).add (((num 40).mul h.X).mul h.U)
  have g := (e.add (((num 52).mul h.X).mul h.A)).sub ((num 64).mul h.U.sq)
  exact ((num 16).mul h.B).off (h.q.skip (h.q.rows.pressure 2 (by decide) le_rfl
    h.q.rows.b₂ (h.q.rows.s₂ h.q.point) (h.q.rows.z₂ h.q.point)))
    ((g.add (((num 112).mul h.U).mul h.A)).sub ((num 128).mul h.A.sq))

omit h in
private theorem rearrange {K : Type} [Field K] (x u a b d : K) (e : d = -b)
    (g : 16*b = 42*x^2+40*x*u+52*x*a-64*u^2+112*u*a-128*a^2) :
    16*d = -42*x^2-40*x*u-52*x*a+64*u^2-112*u*a+128*a^2 := by
  rw [e,mul_neg,g]; ring

theorem relation : 5*h.x^2+13*(h.x*h.a)+10*h.z = 0 := by
  obtain ⟨k,hk,e⟩ := h.q.constraint
  have he := (((num 5).mul h.X.sq).add ((num 13).mul (h.X.mul h.A))).add ((num 10).mul h.Z)
  exact he.eq (h.q.skip ((h.q.high.add (hk.mul (h.q.rows.z₂ h.q.point))).mono
    (show 2+1 ≤ 4 by decide))) e

theorem vanish : h.x = 0 ∧ h.z = 0 := by
  let := w.v.char
  let := charZero_of_injective_algebraMap (algebraMap w.Res w.L).injective
  apply first_test (R := w.Res) (D := w.δ) (x := h.x) (a := h.a) (z := h.z) (u := h.u)
  · exact h.dx
  · exact rearrange h.x h.u h.a h.b (w.δ h.u) h.du h.pressure
  · exact h.da
  · exact h.dz
  rw [mul_assoc 13]; exact h.relation

end First
end
end QS.Spin
