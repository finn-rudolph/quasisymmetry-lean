module

public import QS.Proofs.MixedArcLineCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! In the chart with x of order zero, a unit B gives D x ≈ w x/B. The next two derivatives have the same ratio. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux


structure LineUnit (v : Place K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (B R : K) : Prop where
  z : LineAt v I c w iw m f x y F B R x
  hb : v.Exact B 0

namespace LineUnit

variable (p : LineUnit v I c w iw m f x y F B R)
include p


theorem hy : v.Exact y (-1) := by
  rw [p.z.s.eq,sub_eq_neg_add]
  have h : v.Exact (-(w/2)) (-1) := by simpa using (p.z.hw.div (v.num 2)).neg
  exact h.add ((p.hb.mul p.z.unit).bound.small (by norm_num))

theorem hm : v.Bound m 0 := (p.z.finite p.hb.bound).1

theorem hr : v.Bound R 0 := (p.z.finite p.hb.bound).2.bound

theorem q : v.Bound (-(w*(x+algebraMap ℝ K c.e*m))/4) (-1) :=
  ((p.z.hw.bound.mul (p.z.unit.bound.add (((v.real c.e).mul p.hm).mono (by norm_num)))).neg.div
    (v.num 4)).mono (by norm_num)

theorem dx : v.Bound (v.D x) (-1) := by
  have h : v.Exact (x+B*y) (-1) := by
    rw [add_comm]
    have he : v.Exact (B*y) (-1) := by simpa using p.hb.mul p.hy
    exact he.add (p.z.unit.bound.small (by norm_num))
  have h1 : v.Bound (R*x^2-w*x) (-1) :=
    ((p.hr.mul (p.z.unit.bound.pow 2)).mono (by norm_num)).sub
      ((p.z.hw.bound.mul p.z.unit.bound).mono (by norm_num))
  have h2 := (p.q.mono (q := -2) (by norm_num)).sub ((p.hy.bound.mul h1).mono (by norm_num))
  rw [← p.z.s.dx] at h2
  exact (h2.cancel h).mono (by norm_num)

theorem step {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Small a q) :
    v.Small (v.D a) (q-1) :=
  (p.z.shiftS (p.z.unit.bound.mono (by norm_num)) p.dx ma ha).mono (by linarith)

theorem ratio : v.Small (B*v.D x-w*x) (-1) := by
  have h : y*(B*v.D x-w*x) = -(w*(x+algebraMap ℝ K c.e*m))/4-x*v.D x-y*(R*x^2) := by
    linear_combination p.z.s.dx
  have h1 := (p.q.sub ((p.z.unit.bound.mul p.dx).mono (by norm_num))).sub
    ((p.hy.bound.mul (p.hr.mul (p.z.unit.bound.pow 2))).mono (by norm_num))
  rw [← h] at h1
  exact (h1.cancel p.hy).small (by norm_num)

theorem iterate {a : K} {q : ℚ} (ma : a ∈ F) (ha : v.Exact a q)
    (h : v.Small (B*v.D a-w*a) (q-1)) :
    v.Exact (v.D a) (q-1) ∧ v.Small (B*v.D (v.D a)-w*v.D a) (q-1-1) := by
  have h1 : v.Exact (w*a) (q-1) := by convert p.z.hw.mul ha using 1; linarith
  have h2 := (h1.of_diff h).of_mul p.hb
  rw [sub_zero] at h2
  refine ⟨h2,?_⟩
  have h3 := p.step (sub_mem (mul_mem p.z.s.bf (p.z.s.field.deriv _ ma))
    (mul_mem p.z.s.field.mw ma)) h
  have h4 := h3.sub (((p.hr.mul p.z.unit.bound).mul h2.bound).small (by linarith))
  convert h4.add (((((v.num 2).bound.mul p.z.hw.bound).mul p.z.unit.bound).mul ha.bound).small
    (by linarith)) using 1
  rw [v.hd.sub,v.hd.mul,v.hd.mul,p.z.s.dbx,p.z.s.sys.arc.dw]
  ring

theorem jets : v.Exact (v.D (v.D x)) (-2) ∧ v.Exact (v.D (v.D (v.D x))) (-3) := by
  have h := p.z.s.field
  obtain ⟨h1,h2⟩ := p.iterate h.mx p.z.unit (p.ratio.mono (by norm_num))
  obtain ⟨h3,h4⟩ := p.iterate (h.deriv _ h.mx) h1 h2
  obtain ⟨h5,-⟩ := p.iterate (h.deriv _ (h.deriv _ h.mx)) h3 h4
  norm_num at h3 h5
  exact ⟨h3,h5⟩

end LineUnit

end
end QS.RankMixed.MixedArc
