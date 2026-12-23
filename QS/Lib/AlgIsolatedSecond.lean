module

public import QS.Lib.AlgIsolatedComparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Second comparison. X and Z vanish in the first system. The
new scale keeps x² and xa separate even if a also disappeared at
the first scale. -/

@[expose] public section

namespace QS.Spin

open MomentField RankTransverse.V PowerSeries Motion

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {w : Chart F} {r t : F}

namespace First

variable (h : First w r)
include h

theorem velocity :
    w.δ h.u = 4*h.u^2-7*h.u*h.a+8*h.a^2 ∧ w.δ h.a = 2*h.u*h.a-3*h.a^2 := by
  let := w.v.char
  let := charZero_of_injective_algebraMap (algebraMap w.Res w.L).injective
  have p := h.pressure
  have e := h.da
  rw [h.vanish.1] at p e
  rw [h.vanish.2] at e
  constructor
  · linear_combination h.du - p/16
  linear_combination e/2

theorem nonzero (q : r = w.x ∨ r = w.u ∨ r = w.a) : h.u ≠ 0 ∨ h.a ≠ 0 := by
  have e : 1*r^1 ≠ 0 := by simpa using h.q.ne
  rcases q with q|q|q
  · exact (h.X.nz (q ▸ h.q.ne) e (by rw [one_mul,pow_one,q]) h.vanish.1).elim
  · exact .inl (h.U.nz (q ▸ h.q.ne) e (by rw [one_mul,pow_one,q]))
  exact .inr (h.A.nz (q ▸ h.q.ne) e (by rw [one_mul,pow_one,q]))

/-- Read the weight-four term directly on the first motion. -/
theorem quartic : Motion w r 1 4 (error w) (2*fourth h.u h.a) := by
  let := w.v.char
  let := charZero_of_injective_algebraMap (algebraMap w.Res w.L).injective
  have e := (((num 5).neg.mul h.B).mul h.X.sq).sub ((((num 9).mul h.B).mul h.U).mul h.X)
  have f := (e.sub ((((num 12).mul h.A).mul h.B).mul h.X)).sub (((num 5).mul h.S).mul h.X)
  have g := (f.sub ((((num 20).mul h.A).mul h.B).mul h.U)).sub (((num 4).mul h.S).mul h.U)
  have j := (g.add ((num 4).mul h.B.sq)).sub (((num 12).mul h.A).mul h.S)
  have k := h.q.skip (n := 4) (((((Form.num 4).mul h.q.rows.b₂).mul .u).mul
    (h.q.rows.s₃ h.q.point)).mono (by decide))
  have a := (j.sub k).sub ((num 2).mul h.S.diff)
  rw [h.vanish.1] at a
  rw [← defect (R := w.Res) (D := w.δ) h.velocity.1 h.velocity.2 h.du h.db]
  convert a using 1
  · rfl
  ring

variable (q : Finer w r t)
  {l p z : w.L} (hl : Motion w r t 0 (w.x^2) l)
  (hp : Motion w r t 0 (w.x*w.a) p) (hz : Motion w r t 0 w.z z)

include hl hp in
theorem product : l*h.a = 0 := by
  have e := (h.A.mul hl).eq (h.X.mul hp) (by ring)
  rw [h.vanish.1,zero_mul] at e
  exact (mul_comm _ _).trans e

include hl hp hz in
theorem linear :
    w.δ l = -2*h.a*l ∧
    2*w.δ p = 2*(2*h.u-4*h.a)*p+4*h.a*z+h.u*l ∧
    w.δ z = -(2*h.u+h.a)*z := by
  obtain ⟨j⟩ := h.q.linear
  have bu := h.q.skip (n := 1) (Form.b.mul .u)
  have c := (num 2).add (h.q.skip (n := 0) (Form.z.mul j.hc))
  have e := (num 3).add (h.q.skip (n := 0) (j.he.mono (by decide)))
  have d := (((num 2).mul ((h.X.sub h.A).sub bu)).mul hl).add
    ((((num 2).mul h.X).mul c).mul hz)
  have dl := hl.diff.eq d j.dl
  have v := (((num 3).mul h.X).add ((num 4).mul h.U)).sub ((num 8).mul h.A)
  have b := h.q.skip (n := 1) (((Form.num 4).mul .b).mul .u)
  have a := (((num 2).mul h.A).mul c).add (h.X.mul e)
  have f := ((h.U.mul hl).add ((v.sub b).mul hp)).add (a.mul hz)
  have dp := ((num 2).mul hp.diff).eq f j.dp
  have dz := hz.diff.eq (((((num 2).mul h.X).sub ((num 2).mul h.U)).sub h.A).sub bu
    |>.mul hz) h.q.rows.dz
  rw [h.vanish.1] at dl dp dz
  exact ⟨by rw [dl]; ring,by rw [dp]; ring,by rw [dz]; ring⟩

include q hl hp hz in
theorem constraint {c : w.Res} (e : Value w (r^4/t) c) :
    5*l+13*p+10*z = 2*lift w (C c)*fourth h.u h.a := by
  obtain ⟨k,hk,hf⟩ := h.q.constraint
  have lhs := (((num 5).mul hl).add ((num 13).mul hp)).add ((num 10).mul hz)
  have rhs := (h.quartic.move q e).add
    ((h.q.skip (n := 0) (hk.mono (by decide))).mul hz)
  rw [lhs.eq rhs hf]
  ring

theorem exclude (d : r = w.x ∨ r = w.u ∨ r = w.a) : False := by
  let := w.v.char
  let := charZero_of_injective_algebraMap (algebraMap w.Res w.L).injective
  obtain ⟨t,q,choice⟩ := h.q.finer
  obtain ⟨l,hl⟩ := q.get .l
  obtain ⟨p,hp⟩ := q.get .p
  obtain ⟨z,hz⟩ := q.get .z
  have hm : r^4/t ∈ w.v.W := w.v.integral
    ((w.v.ge_div q.m₀ q.nt).mono (by simp))
  let c := IsLocalRing.residue w.v.W ⟨_,hm⟩
  have e : Value w (r^4/t) c := ⟨hm,rfl⟩
  have dc : w.δ (lift w (C c)) = 0 := by rw [lift_deriv,derivative_C,map_zero]
  obtain ⟨dl,dp,dz⟩ := h.linear hl hp hz
  obtain ⟨el,ep,ez,em⟩ := second_test (R := w.Res) (D := w.δ) (h.nonzero d) h.velocity.1 h.velocity.2 dl dp dz dc
    (h.product hl hp) (h.constraint q hl hp hz e)
  have ht : t*r^0 ≠ 0 := by simpa using q.nt
  rcases choice with he|he|he|he
  · exact hl.nz (he ▸ q.nt) ht (by rw [pow_zero,mul_one,he]) el
  · exact hp.nz (he ▸ q.nt) ht (by rw [pow_zero,mul_one,he]) ep
  · exact hz.nz (he ▸ q.nt) ht (by rw [pow_zero,mul_one,he]) ez
  have hc : C c = 0 := HahnSeries.ofPowerSeries_injective (em.trans (map_zero (lift w)).symm)
  exact e.ne (div_ne_zero (pow_ne_zero _ q.ne) q.nt)
    (by rw [← he,div_self q.nt,w.v.one]) (by simpa using congrArg constantCoeff hc)

end First

/-- Neither a dimension bound nor a differential rule at the place
enters the isolated-direction exclusion. -/
theorem exclude (p : Point w) (h : Rows w) : False := by
  obtain ⟨_,q,e⟩ := scale p h
  obtain ⟨j⟩ := q.first
  exact j.exclude e

end
end QS.Spin
