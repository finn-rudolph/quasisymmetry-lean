module

public import QS.Lib.IndependentClockDimensionPatch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Bounded coordinates and transversality at u=1. The value
of the derivative of u is −3 on both branches. -/

public section

namespace QS.IndependentClock.Horizon

open ActiveClock ActiveClock.Polar Slice

variable {K : Type*} [Field K] {R : Subring K} {V : ValuationSubring K}
  {x : ℕ → K} {r : K} {D : Derivation ℤ K K}

private theorem invert {z b : K} (hb : b ≠ 0) (hi : b⁻¹ ∈ V)
    (h : z-b ∈ V.nonunits) : z ≠ 0 ∧ z⁻¹ ∈ V := by
  suffices hh : z ∉ V.nonunits from by
    rw [V.mem_nonunits_iff_or] at hh
    exact ⟨(not_or.mp hh).1,not_not.mp (not_or.mp hh).2⟩
  intro hz
  have hh := V.nonunits.sub_mem hz h
  rw [sub_sub_cancel,V.mem_nonunits_iff_or] at hh
  exact (hh.resolve_left hb) hi

private theorem square {z : K} (hz : z^2 ∈ V) : z ∈ V := by
  rw [← V.valuation_le_one_iff,map_pow] at hz
  apply (V.valuation_le_one_iff _).mp
  by_contra! hh
  exact (not_lt.mpr hz) (one_lt_pow₀ hh (by decide))

theorem Direction.tiny (l : Direction V x r) :
    ∀ z ∈ normals x, z ∈ V.nonunits := by
  intro z hz
  have hh := Lift.mul_small (l.scale.bounded z hz) l.small
  rw [div_mul_cancel₀ _ l.scale.nz] at hh
  exact hh

variable [CharZero K] (p : Locus D x V)
include p

theorem one_units : u x ∈ V ∧ u x ≠ 0 ∧ (u x)⁻¹ ∈ V ∧
    1+4*u x ≠ 0 ∧ (1+4*u x)⁻¹ ∈ V := by
  have hu := invert one_ne_zero (by rw [inv_one];exact V.toSubring.one_mem) p.ratio
  have hz : 1+4*u x-5 ∈ V.nonunits := by
    rw [show 1+4*u x-5 = 4*(u x-1) by ring]
    exact Lift.mul_small (show (4:K) ∈ V from ofNat_mem V.toSubring 4) p.ratio
  have hi : (5:K)⁻¹ ∈ V := by
    apply p.constants
    rw [Derivation.leibniz_inv,show D 5 = 0 by simpa using D.map_natCast 5,smul_zero]
  refine ⟨?_,hu.1,hu.2,invert (by norm_num : (5:K) ≠ 0) hi hz⟩
  have hh := V.toSubring.add_mem (ValuationSubring.nonunits_le p.ratio) V.toSubring.one_mem
  rw [sub_add_cancel] at hh
  exact hh

variable (l : Direction V x r)
include l

theorem coordinates : ∀ z ∈ compactCoords x, z ∈ V := by
  let R := V.toSubring
  obtain ⟨hu,hn,hi,h₄,h₅⟩ := one_units p
  have hf (z) (hz : z ∈ normals x) : z ∈ R := ValuationSubring.nonunits_le (l.tiny _ hz)
  have hg : G x ∈ R := hf _ (by simp [normals])
  have hv : v x ∈ V := by
    apply square
    rw [show v x^2 = G x-u x^2 by unfold G;ring]
    exact R.sub_mem hg (pow_mem hu 2)
  have ha : a x ∈ V := by
    rw [← inv_mul_cancel_left₀ h₄ (a x),show (1+4*u x)*a x = A x-u x by unfold A;ring]
    exact R.mul_mem h₅ (R.sub_mem (hf _ (by simp [normals])) hu)
  have hb : ratio x 4 41 ∈ R := by
    rw [← inv_mul_cancel_left₀ hn (ratio x 4 41),show u x*ratio x 4 41 =
      B x-v x*(a x+2*u x) by unfold B;ring]
    exact R.mul_mem hi (R.sub_mem (hf _ (by simp [normals]))
      (R.mul_mem hv (R.add_mem ha (R.mul_mem (ofNat_mem R 2) hu))))
  have hs : second x 4 ∈ R := by
    have h₂ : (2:K)⁻¹ ∈ V := by
      apply p.constants
      rw [Derivation.leibniz_inv,show D 2 = 0 by simpa using D.map_natCast 2,smul_zero]
    rw [← inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0) (second x 4),
      ← inv_mul_cancel_left₀ hn (2*second x 4)]
    have hh := hf (S x) (by simp [normals])
    unfold S at hh
    rw [← add_sub_cancel_right (u x*(2*second x 4))
      (v x*(u x+a x+4*u x*a x-4*a x^2-8*u x^2))]
    repeat' first | assumption | apply R.mul_mem | apply R.sub_mem | apply R.add_mem |
      apply ofNat_mem | apply pow_mem
  have hc := hf (c x) (by simp [normals])
  have hy := hf (y x) (by simp [normals])
  have hw : w x ∈ R := R.mul_mem (ValuationSubring.nonunits_le p.high) hy
  have hk : (x 0)⁻¹ ∈ R := ValuationSubring.nonunits_le p.inverse
  have h₁ : x 19 ∈ R := ValuationSubring.nonunits_le p.zero
  intro z hz
  simp only [compactCoords,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | exact p.first | exact p.second | exact p.last

theorem transverse : c x*D (u x) ≠ 0 ∧ (c x*D (u x))⁻¹ ∈ V := by
  let R := V.toSubring
  have hz := coordinates p l
  have ha : a x ∈ R := hz _ (by simp [compactCoords])
  have hv : v x ∈ R := hz _ (by simp [compactCoords])
  have hn : x 2 ∈ R := p.constants _ p.orbit.model.d_nu
  have hk : x 1 ∈ R := by
    rw [show x 1 = (x 0)⁻¹ by
      apply eq_inv_of_mul_eq_one_right;exact p.orbit.model.guard_k]
    exact ValuationSubring.nonunits_le p.inverse
  have hc : c x ∈ R := hz _ (by simp [compactCoords])
  obtain ⟨hu,_,hi,_⟩ := one_units p
  have hd : D (c x)+1 ∈ V.nonunits := by
    have hh : D (c x)+1 = (c x*(x 1^4*x 2^2-x 2^2)-2*x 1^2*x 2*v x)*c x := by
      unfold c v ratio
      rw [Derivation.leibniz_inv,smul_eq_mul,p.orbit.model.d_x]
      linear_combination -((x 4)⁻¹*x 4+1)*(inv_mul_cancel₀ p.tilt)
    rw [hh]
    apply Lift.mul_small _ (l.tiny _ (by simp [normals]))
    change _ ∈ R
    repeat' first | assumption | apply R.mul_mem | apply R.sub_mem | apply ofNat_mem | apply pow_mem
  have he : c x*D (u x)+3 =
      (u x)⁻¹*(a x+2*u x)*G x-(u x)⁻¹*v x*B x+u x*(D (c x)+1)-
        (2*u x+3)*(u x-1) := by
    have he' : c x*D (u x) = D (c x)*u x+a x*u x-ratio x 4 41*v x := by
      unfold u a c v ratio
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.orbit.dp]
      ring
    rw [he',G,B]
    linear_combination -(a x*u x+2*u x^2-v x*ratio x 4 41)*(inv_mul_cancel₀ (one_units p).2.1)
  have hh : c x*D (u x)-(-3) ∈ V.nonunits := by
    rw [sub_neg_eq_add,he]
    exact V.nonunits.sub_mem (V.nonunits.add_mem (V.nonunits.sub_mem
      (Lift.mul_small (R.mul_mem hi (R.add_mem ha (R.mul_mem (ofNat_mem R 2) hu)))
        (l.tiny _ (by simp [normals])))
      (Lift.mul_small (R.mul_mem hi hv) (l.tiny _ (by simp [normals]))))
      (Lift.mul_small hu hd))
      (Lift.mul_small (R.add_mem (R.mul_mem (ofNat_mem R 2) hu) (ofNat_mem R 3)) p.ratio)
  apply invert (by norm_num : (-3:K) ≠ 0) _ hh
  apply p.constants
  rw [Derivation.leibniz_inv,map_neg,show D 3 = 0 by simpa using D.map_natCast 3,
    neg_zero,smul_zero]

end QS.IndependentClock.Horizon
