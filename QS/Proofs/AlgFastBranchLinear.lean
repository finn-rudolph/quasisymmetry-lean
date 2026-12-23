module

public import QS.Proofs.AlgFastBranchPoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed equations give the seven tangent identities, even
if there are additional first-order relations in the surface. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Coordinates.Center

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {w : Coordinates A}
  {δ : Derivation ℂ A A} (u : w.Center δ) (h : w.Flow δ) (ht : Two A)

theorem jet (z : A) : (u.fixed h ht).jet 2 ((u.fixed h ht).q 2 z) =
    - (u.fixed h ht).q 2 (δ z) := by
  let p := u.fixed h ht
  change p.q 2 (-w.i * δ z) = -p.q 2 (δ z)
  rw [← map_neg,← sub_eq_zero,← map_sub,show -w.i * δ z - -δ z = (1-w.i)*δ z by ring]
  apply p.vanish.mpr
  rw [sq]
  have hi : 1-w.i ∈ p.m := by
    change u.χ (1-w.i) = 0
    rw [map_sub,map_one,u.val.i,sub_self]
  exact Ideal.mul_mem_mul hi (show δ z ∈ p.m from u.delta_zero h z)

theorem linear : (u.fixed h ht).Matrix w.x w.t (w.a-1) w.b w.s (w.Y+4) w.c := by
  let p := u.fixed h ht
  let q := (u.fixed h ht).q 2
  have hp (a b : A) (ha : u.χ a = 0) (hb : u.χ b = 0) : q (a*b) = 0 := by
    apply p.vanish.mpr
    rw [sq]
    exact Ideal.mul_mem_mul (show a ∈ p.m from ha) (show b ∈ p.m from hb)
  have hz (x : A) (hx : x ∈ w.J^2) : q x = 0 :=
    p.vanish.mpr (Ideal.pow_right_mono (show w.J ≤ p.m from u.atF) 2 hx)

  refine ⟨u.atF,u.generate,?_,?_,?_,?_,?_,?_,?_⟩
  · have he := hz _ h.dx
    rw [map_add] at he
    rw [u.jet]
    unfold q at he
    linear_combination -he
  · have he := hp w.t w.t u.val.t u.val.t
    rw [map_mul] at he
    unfold q at he
    rw [u.jet,h.dt,map_mul,map_sub,sq w.t,map_mul,map_one,he]
    ring
  · have he := hz _ h.da
    simp only [map_add,map_mul,map_ofNat] at he
    rw [u.jet,map_sub δ,δ.map_one_eq_zero,sub_zero,map_add _ w.Y,map_ofNat]
    unfold q at he
    linear_combination -he
  · have he := hp (w.rate-1) w.b (by rw [map_sub,map_one,u.val.rate,sub_self]) u.val.b
    rw [map_mul,map_sub,map_one] at he
    rw [u.jet,h.db,map_sub,map_mul]
    unfold q at he
    linear_combination he
  · have he := hz _ h.ds
    rw [map_add] at he
    rw [u.jet]
    simp only [map_sub,map_add,map_mul,map_ofNat,map_neg] at he
    unfold q at he
    linear_combination -he
  · have he := hp (1-w.x-w.a) (w.Y+4)
      (by rw [map_sub,map_sub,map_one,u.val.x,u.val.a,sub_zero,sub_self])
      (by rw [map_add,map_ofNat,u.val.y,neg_add_cancel])
    rw [map_mul,map_sub,map_sub,map_one] at he
    rw [u.jet,map_add δ,show δ 4 = 0 from δ.map_natCast 4,add_zero,h.dY]
    simp only [map_mul,map_sub,map_one,map_ofNat,map_add] at he ⊢
    unfold q at he
    linear_combination -2*he
  · have he := hp (w.rate-1) w.c (by rw [map_sub,map_one,u.val.rate,sub_self]) u.val.c
    rw [map_mul,map_sub,map_one] at he
    rw [u.jet,h.dc,map_mul,map_neg]
    unfold q at he
    linear_combination he

end

end QS.ParticularAlg.Fast.Branch.Coordinates.Center
