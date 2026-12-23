module

public import QS.Proofs.MixedArcDependentSetup
public import QS.Proofs.MixedArcAngularOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A comparison at y = 0, over the field L of coefficients.
If the drift forced a pole in Dy, then a would have a pole of order three,
whereas Da must be regular. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angle

variable {L : IntermediateField ℝ K} {D d : K → K} {c : Profile}
    {w iw m f x y G μ A B C R U V : K} (h : Angle L D d c w iw m f x y G μ A B C R U V)

include h

theorem angular_zero (hy : Transcendental L y) : R = 0 := by
  have hy0 : y ≠ 0 := by intro hy'; rw [hy'] at hy; exact hy isAlgebraic_zero
  have ht : Transcendental L y⁻¹ := by
    intro he
    apply hy
    rw [← inv_inv y]
    exact he.inv
  obtain ⟨o,ho,hk,hy'⟩ := exists_order_pole ht
  rw [ho.inv hy0] at hy'
  let s : Angular K := ⟨D,h.hd,o,ho⟩
  have hyo : s.ord y = 1 := by change o y = 1; linarith
  have ty : s.Tiny y := OrdGe.of_eq hyo
  have unitL : ∀ a ∈ L, a ≠ 0 → s.UnitAt a := fun a h ha => ⟨ha,hk _ h ha⟩
  have reg : ∀ a ∈ L, s.Basic a := by
    intro a ha
    by_cases h0 : a = 0
    · exact Or.inl h0
    exact (unitL a ha h0).basic
  have hx2 : s.UnitAt (x^2) := by
    rw [show x^2 = G-y^2 by linear_combination h.norm, sq y]
    exact (unitL G h.memG h.G0).sub (ty.mul ty.basic)
  have hx : s.UnitAt x := by
    have hn : x ≠ 0 := fun h => hx2.1 (by rw [h]; norm_num)
    have hx' := hx2.2
    rw [s.ho.pow hn] at hx'
    push_cast at hx'
    exact ⟨hn, by linarith⟩
  have gl : ∀ a ∈ L, s.Good a := by
    intro a ha
    refine ⟨reg a ha, ?_⟩
    change OrdGe o (D a) (-1)
    rw [h.scale]
    exact (hx.basic.mul (reg _ (h.closed _ ha))).rate
  have gx : s.Good x := by
    refine ⟨hx.basic, ?_⟩
    change OrdGe o (D x) (-1)
    rw [h.dx]
    exact (((reg _ h.memA).add ((reg _ h.memB).mul ty.basic)).add
      ((reg _ h.memC).mul (ty.basic.pow 2))).rate
  have gd' : ∀ a ∈ L, s.Good (D a) := fun a ha => by
    rw [h.scale]; exact gx.mul (gl _ (h.closed _ ha))
  by_contra hr
  have hur := unitL R h.memR hr
  have huy : s.UnitAt (y*D y) := by
    rw [h.dy, mul_comm B, mul_comm C, sq y]
    exact hx.mul ((hur.sub (ty.mul (reg _ h.memB))).sub ((ty.mul ty.basic).mul (reg _ h.memC)))
  have gy : s.Good y := by
    refine ⟨ty.basic, ?_⟩
    have hdy := right_ne_zero_of_mul huy.1
    have e := huy.2
    rw [s.ho.mul _ _ hy0 hdy, hyo] at e
    exact Or.inr (by change (-1:ℚ) ≤ s.ord (D y); linarith)
  have gdy : s.Good (y*D y) := by
    rw [h.dy]
    exact gx.mul (((gl _ h.memR).sub ((gl _ h.memB).mul gy)).sub ((gl _ h.memC).mul gy.sq))
  let S := fS D w x y
  let a := fa D c w m x y
  have hS : s.UnitAt (y*S) := by
    unfold S
    rw [h.spin, mul_comm U, mul_comm V, sq y]
    exact (((unitL _ h.memG h.G0).mul hur).add (ty.mul (reg _ h.memU))).add
      ((ty.mul ty.basic).mul (reg _ h.memV))
  have gs : s.Good (y*S) := by
    unfold S
    rw [h.spin]
    exact (((gl _ h.memG).mul (gl _ h.memR)).add ((gl _ h.memU).mul gy)).add
      ((gl _ h.memV).mul gy.sq)
  have gds : s.Good (y*D (y*S)) := by
    unfold S
    rw [h.spin, h.hd.add, h.hd.add, h.hd.mul U, h.hd.mul V, h.hd.sq]
    rw [show y*(D (G*R)+(D U*y+U*D y)+(D V*y^2+V*(2*y*D y))) =
      y*D (G*R) + (D U*y^2 + U*(y*D y)) + (D V*y^3 + (2*V*y)*(y*D y)) by ring]
    exact ((gy.mul (gd' _ (mul_mem h.memG h.memR))).add
      (((gd' _ h.memU).mul gy.sq).add ((gl _ h.memU).mul gdy))).add
        (((gd' _ h.memV).mul gy.cube).add (((gl _ (mul_mem (ofNat_mem _ 2) h.memV)).mul gy).mul gdy))
  have gm : s.Good m := by rw [h.mu_eq]; exact (gl _ h.μL).mul gx
  have ge := gl _ (L.algebraMap_mem (3*c.e/2))
  have gt := ge.mul ((((gl _ h.wL).mul gm).mul gy).sub gx)
  have hform : y^3*a = -(y*S*(y*D y)) +
      y*(y*D (y*S)+y^2*(algebraMap ℝ K (3*c.e/2)*(w*m*y-x))) := by
    unfold a fa S
    rw [h.hd.mul y]
    ring
  have hya : s.UnitAt (y^3*a) := by
    rw [hform]
    exact (hS.mul huy).neg.add (ty.mul (gds.reg.add (gy.sq.reg.mul gt.reg)))
  have gya : s.Good (y^3*a) := by
    rw [hform, neg_add_eq_sub]
    exact (gy.mul (gds.add (gy.sq.mul gt))).sub (gs.mul gdy)
  have hrw : s.Basic iw := by
    rw [eq_inv_of_mul_eq_one_right h.arc.inv]; exact reg _ (inv_mem h.wL)
  have hra : s.Basic (D a) := by
    unfold a
    rw [h.arc.da]
    have rc : ∀ r : ℝ, s.Basic (algebraMap ℝ K r) := fun r => reg _ (L.algebraMap_mem r)
    have rw' := reg _ h.wL
    unfold fφ fG
    refine Angular.Basic.add (Angular.Basic.add (rw'.mul ?_) ((rc _).mul hrw)) ?_
    · exact ((rc _).add (((rc _).mul gm.reg).mul (rc _))).add ((rc _).mul (gm.reg.pow 2))
    · refine Angular.Basic.mul (Angular.Basic.mul (rc _) ?_) (rc _)
      exact (((((reg _ (ofNat_mem _ 2)).mul rw').mul ty.basic).add (rw'.mul (rc _))).sub
        (rc _)).add ((hx.basic.pow 2).add (ty.basic.pow 2))
  have h3 := unitL 3 (ofNat_mem _ 3) (by norm_num)
  apply ((h3.mul hya).mul huy).absurd
  have hdya : s.Tiny (y^2*D (y^3*a)) := gya.tiny_rate ty
  convert hdya.sub (ty.mul ((ty.basic.pow 4).mul hra)) using 1
  rw [h.hd.mul (y^3), h.hd.cube]
  ring

end Angle

end
end QS.RankMixed.MixedArc
