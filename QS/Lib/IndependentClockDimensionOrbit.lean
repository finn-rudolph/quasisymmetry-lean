module

public import QS.Lib.IndependentClockDimensionCoordinates
public import QS.Lib.IndependentClockDimensionResidue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialize the scaled equations to a polar orbit, including the
subleading equation for e times ν/k², the nonzero forcing term. -/

public section

namespace QS.IndependentClock.Pole.Weighted

open ActiveClock ActiveClock.Polar ActiveClock.Packed

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {R : Subring K}
  {x : ℕ → K} {e : R} {y : ℕ → R} (r : Orbit x D)
  (h : Weighted e x y quadState) (hp : e.val*x 5 = 1)

include r h hp

theorem expansions : Formula.Input e y := by
  have hn : e.val ≠ 0 := left_ne_zero_of_mul (by rw [hp]; exact one_ne_zero)
  refine ⟨h.one hp,h.guard r hp,?_,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (y 0).val*(y 1).val = 1
    rw [h.plain 0 (by decide) (by decide) (by decide),
      h.plain 1 (by decide) (by decide) (by decide),r.model.guard_k]
  · obtain ⟨u,hu⟩ := two_layers (n := 1) hn h.rates flow_support.1 pivot_total.1
    rw [r.L_val L_ok] at hu
    exact ⟨u,Subtype.ext ((h.coord 44 (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := two_layers (n := 2) hn h.rates flow_support.2.1 pivot_total.2
    rw [r.B_val B_ok] at hu
    exact ⟨u,Subtype.ext ((h.coord 45 (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := two_layers (n := 2) hn h.pivot flow_support.2.2.2.2 derivative_total
    rw [r.DL_val] at hu
    exact ⟨u,Subtype.ext ((h.coord 46 (by decide) (by decide)).trans hu)⟩
  · obtain ⟨u,hu⟩ := two_layers (n := 5) hn h M_support residual_total
    rw [r.M_eq,mul_zero] at hu
    exact ⟨u,Subtype.ext hu⟩

omit r hp in
theorem single (i : ℕ) (hi : i ∈ quadState) (hg : i ≠ 43) (hu : up i = 1) :
    (y i).val = e.val*x i := by rw [h.coord i hi hg,hu,pow_one]

omit h in
theorem de : D e.val = (e.val*x 12*(e.val*x 41)-e.val*x 40) := by
  have hh := congrArg D hp
  rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,r.dp] at hh
  linear_combination e.val*hh-(D e.val+e.val*x 40)*hp

theorem compact {δ : Derivation ℤ R R} (hd : ∀ z : R, (δ z).val = e.val*D z.val) :
    Direction.Compact δ e (y 12) (y 40) (y 41) (y 42+2*y 41) (y 4) (y 1^2*y 2) (y 35) := by
  have ht := h.single 12 (by decide) (by decide) (by decide)
  have ha := h.single 40 (by decide) (by decide) (by decide)
  have hb := h.single 41 (by decide) (by decide) (by decide)
  have hs : (y 42).val = e.val^2*x 42 := h.coord 42 (by decide) (by decide)
  have hl : (y 44).val = e.val^2*x 44 := h.coord 44 (by decide) (by decide)
  have hw : (y 45).val = e.val^3*x 45 := h.coord 45 (by decide) (by decide)
  have hx := h.plain 4 (by decide) (by decide) (by decide)
  have hn := h.plain 2 (by decide) (by decide) (by decide)
  have hk := h.plain 1 (by decide) (by decide) (by decide)
  have he := de r hp
  have hc (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n:R).val = (OfNat.ofNat n:K) := map_ofNat R.subtype n
  apply (expansions r h hp).compact
  · apply Subtype.ext
    simp [hd,ha,hb,ht,he]
    ring
  · apply Subtype.ext
    simp only [hd,Subring.coe_mul,Subring.coe_add,Subring.coe_one,Subring.coe_pow,
      ht,hb,Derivation.leibniz,smul_eq_mul,he,r.dy]
    linear_combination e.val*x 41*hp
  · apply Subtype.ext
    simp [hc 3,hd,ha,hl,ht,hb,Derivation.leibniz,smul_eq_mul,he,r.da]
    ring
  · apply Subtype.ext
    simp [hd,ha,hb,hs,ht,Derivation.leibniz,smul_eq_mul,he,r.dw]
    ring
  · apply Subtype.ext
    simp [hc 2,hc 6,hd,hs,hw,ht,hb,ha,_root_.sq,Derivation.leibniz,smul_eq_mul,he,r.dh]
    ring
  · refine ⟨-y 1^4*y 2^2+y 2^2+y 4^2,Subtype.ext ?_⟩
    simp [hc 2,hd,hx,ht,hk,hn,r.model.d_x]
    ring
  · refine ⟨2*y 4*(y 1^2*y 2),Subtype.ext ?_⟩
    simp [hc 2,hd,hk,hn,hx,_root_.sq,Derivation.leibniz,smul_eq_mul,r.model.d_ki,r.model.d_nu]
    linear_combination -2*x 1^2*x 2*hp
  · apply Subtype.ext
    rw [hd,h.plain 35 (by decide) (by decide) (by decide),r.model.d_I2,mul_zero]
    rfl

end QS.IndependentClock.Pole.Weighted
