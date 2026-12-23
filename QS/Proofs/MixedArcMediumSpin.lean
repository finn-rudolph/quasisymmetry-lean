module

public import QS.Proofs.MixedArcMedium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! At a pole of y of half the order of w, the shear law becomes a Riccati equation for the residues. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}


namespace Medium

variable (q : Medium v I c w iw m f x y F)
include q


theorem phi :
    v.Small (fφ c w iw m x y - w*y*(algebraMap ℝ K c.e/2)) (-1-1/2) := by
  have h1 := ((v.real (c.higher 2 2 / 2)).add
    ((((v.real (3*c.higher 1 3)).mul q.s.hm.bound).mul (v.real (2:ℝ)⁻¹)).mono
      (by norm_num))).add
      (((v.real (3*c.higher 0 4)).mul (q.s.hm.bound.pow 2)).mono (by norm_num))
  have h2 := ((q.s.hw.bound.mul h1).small (q := -1-1/2) (by norm_num)).add
    (((v.real (3*c.higher 0 4)).mul q.s.hiw.bound).small (by norm_num))
  have h3 := (((q.s.hw.bound.mul (v.real (2*c.I+c.P/2-1/2))).mono (q := -1) (by norm_num)).sub
      ((v.real (c.I^2)).mono (by norm_num))).add
    (((q.hx.pow 2).mono (by norm_num)).add ((q.hy.pow 2).mono (by norm_num)))
  convert h2.add ((((v.real c.e).mul h3).mul (v.real (4:ℝ)⁻¹)).small (by norm_num)) using 1
  simp only [fφ,fG,map_inv₀,map_ofNat]
  ring

theorem spin :
    q.p.Err (-1-1/2) (fa v.D c w m x y - w*(v.D y/4-x*y)) := by
  have h := q.s.field
  refine ⟨sub_mem (h.mA c) (mul_mem h.mw (sub_mem
    (div_mem (h.deriv _ h.my) (ofNat_mem _ 4)) (mul_mem h.mx h.my))),?_⟩
  have h1 := ((q.hx.mul q.ry.deriv.deriv.bd).mono (q := -1/2) (by norm_num)).sub
    ((q.hy.mul q.rx.deriv.deriv.bd).mono (by norm_num))
  have h2 := (h1.sub (((((v.num 2).bound.mul q.hx).mul q.rx.deriv.bd).mul q.hy).mono
    (by norm_num))).add
      ((((v.num 2).bound.mul (q.hx.pow 2)).mul q.ry.deriv.bd).mono (by norm_num))
  have h3 := h2.sub (((((v.num 3).bound.mul (v.real c.e)).mul q.hx).div (v.num 2)).mono
    (by norm_num))
  convert h3.small (q := -1-1/2) (by norm_num) using 1
  · rfl
  rw [q.shear]
  simp only [p]
  ring

theorem slope (hy : v.Exact y (-1/2)) :
    v.Small (v.D (v.D y/y-x)-3*v.D x+(v.D y/y-x)^2-9*x^2 - 2*algebraMap ℝ K c.e) 0 := by
  have hh := q.phi.sub q.spin.deriv.sm
  change v.Small (fφ c w iw m x y - _ - v.D _) _ at hh
  rw [v.hd.sub,q.s.sys.arc.da,sub_sub_sub_cancel_left] at hh
  have hx := ((v.num 4).bound.mulS (hh.div (q.s.hw.mul hy))).mono (q := 0) (by norm_num)
  convert hx using 1
  rw [v.hd.sub,v.hd.div hy.ne,v.hd.mul,v.hd.sub,v.hd.mul,v.hd.div_ofNat,q.s.sys.arc.dw]
  have := q.s.sys.hw
  have := hy.ne
  field_simp
  ring

end Medium

end
end QS.RankMixed.MixedArc
