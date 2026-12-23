module

public import QS.Proofs.MixedArcAngularZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! If y were transcendental over the coefficient field, compare the coefficient
of y³ in Da at y = ∞. Here R has already vanished by the y = 0 test. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angle

variable {L : IntermediateField ℝ K} {D d : K → K} {c : Profile}
    {w iw m f x y G μ A B C R U V : K} (h : Angle L D d c w iw m f x y G μ A B C R U V)

include h

theorem angular_infinity (hy : Transcendental L y) :
    ∃ q ∈ L, q = d V - V*C + 3*algebraMap ℝ K c.e*w*μ/2 ∧ d q = 2*C*q := by
  have hy0 : y ≠ 0 := by intro hy'; rw [hy'] at hy; exact hy isAlgebraic_zero
  have hr := h.angular_zero hy
  have hs : fS D w x y = U + V*y := by
    apply mul_left_cancel₀ hy0
    rw [h.spin, hr]
    ring
  have hdy : D y = x * (-B-C*y) := by
    apply mul_left_cancel₀ hy0
    rw [h.dy, hr]
    ring
  let e := algebraMap ℝ K c.e
  let p := d U - V*B - 3*e/2
  let q := d V - V*C + 3*e*w*μ/2
  have h3 : (3:K) ∈ L := ofNat_mem _ 3
  have h2 : (2:K) ∈ L := ofNat_mem _ 2
  have he : e ∈ L := L.algebraMap_mem _
  have hp : p ∈ L := sub_mem (sub_mem (h.closed _ h.memU) (mul_mem h.memV h.memB))
    (div_mem (mul_mem h3 he) h2)
  have hq : q ∈ L := add_mem (sub_mem (h.closed _ h.memV) (mul_mem h.memV h.memC))
    (div_mem (mul_mem (mul_mem (mul_mem h3 he) h.wL) h.μL) h2)
  have ha : fa D c w m x y = x*(p+q*y) := by
    rw [fa, hs, h.hd.add, h.hd.mul V, h.scale U, h.scale V, hdy, h.mu_eq]
    simp only [p, q, e, map_div₀, map_mul, map_ofNat]
    ring
  have hda := h.arc.da
  rw [ha, h.hd.mul, h.hd.add, h.hd.mul, h.dx, h.scale p, h.scale q, hdy,
      show x*(x*d p + (x*d q*y+q*(x*(-B-C*y)))) =
        (G-y^2)*(d p + d q*y + q*(-B-C*y)) by
        linear_combination (d p+d q*y+q*(-B-C*y))*h.norm] at hda
  refine ⟨q,hq,rfl,?_⟩
  obtain ⟨o,ho,hk,oy⟩ := exists_order_pole hy
  have reg : ∀ a ∈ L, OrdGe o a 0 := fun a ha => by
    by_cases hn : a = 0
    · exact Or.inl hn
    exact OrdGe.of_eq (hk _ ha hn)
  have by' := OrdGe.of_eq oy
  have by2 : OrdGe o (y^2) (-2) := (ho.ge_pow by' 2).mono (by norm_num)
  have bx : OrdGe o x (-1) := by
    have hx : OrdGe o (x^2) (-2) := by
      rw [show x^2 = G-y^2 by linear_combination h.norm]
      exact ho.ge_sub ((reg G h.memG).mono (by norm_num)) by2
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have := hx.resolve_left (pow_ne_zero 2 hx0)
    rw [ho.pow hx0] at this
    push_cast at this
    exact Or.inr (by linarith)
  have bm : OrdGe o m (-1) := by
    rw [h.mu_eq]
    exact (ho.ge_mul (reg _ h.μL) bx).mono (by norm_num)
  have bc : ∀ r : ℝ, OrdGe o (algebraMap ℝ K r) 0 := fun r => reg _ (L.algebraMap_mem _)
  have bw := reg w h.wL
  have bi : OrdGe o iw 0 := by
    rw [eq_inv_of_mul_eq_one_right h.arc.inv]; exact reg _ (inv_mem h.wL)
  have bφ : OrdGe o (fφ c w iw m x y) (-2) := by
    have b1 := ho.ge_add (ho.ge_add ((bc (c.higher 2 2 / 2)).mono (q' := -2) (by norm_num))
      ((ho.ge_mul (ho.ge_mul (bc (3*c.higher 1 3)) bm) (bc 2⁻¹)).mono (by norm_num)))
      ((ho.ge_mul (bc (3*c.higher 0 4)) (ho.ge_pow bm 2)).mono (by norm_num))
    have b2 := ho.ge_add (ho.ge_sub (ho.ge_add
      ((ho.ge_mul (ho.ge_mul (reg _ h2) bw) by').mono (q' := -2) (by norm_num))
      ((ho.ge_mul bw (bc (2*c.I+c.P/2-1/2))).mono (by norm_num)))
      ((bc (c.I^2)).mono (by norm_num))) ((reg G h.memG).mono (by norm_num))
    rw [fφ, fG, h.norm]
    exact ho.ge_add (ho.ge_add ((ho.ge_mul bw b1).mono (by norm_num))
      ((ho.ge_mul (bc _) bi).mono (by norm_num)))
      ((ho.ge_mul (ho.ge_mul (bc _) b2) (bc _)).mono (by norm_num))
  let a₀ := A*p+G*(d p-q*B)
  let a₁ := A*q+B*p+G*(d q-q*C)
  let a₂ := B*q+C*p-d p+q*B
  have hm0 : a₀ ∈ L := add_mem (mul_mem h.memA hp)
    (mul_mem h.memG (sub_mem (h.closed _ hp) (mul_mem hq h.memB)))
  have hm1 : a₁ ∈ L := add_mem (add_mem (mul_mem h.memA hq) (mul_mem h.memB hp))
    (mul_mem h.memG (sub_mem (h.closed _ hq) (mul_mem hq h.memC)))
  have hm2 : a₂ ∈ L := add_mem (sub_mem (add_mem (mul_mem h.memB hq)
    (mul_mem h.memC hp)) (h.closed _ hp)) (mul_mem hq h.memB)
  have lead : OrdGe o ((d q-2*C*q)*y^3) (-2) := by
    rw [show (d q-2*C*q)*y^3 = a₀+a₁*y+a₂*y^2-fφ c w iw m x y by
      unfold a₀ a₁ a₂; linear_combination -hda]
    exact ho.ge_sub (ho.ge_add (ho.ge_add ((reg _ hm0).mono (by norm_num))
      ((ho.ge_mul (reg _ hm1) by').mono (by norm_num)))
      ((ho.ge_mul (reg _ hm2) by2).mono (by norm_num))) bφ
  by_contra hne
  have hne' := sub_ne_zero.mpr hne
  apply lead.false_of_exact (mul_ne_zero hne' (pow_ne_zero 3 hy0)) _ (by norm_num : (-3:ℚ) < -2)
  rw [ho.mul _ _ hne' (pow_ne_zero 3 hy0), hk _
    (sub_mem (h.closed _ hq) (mul_mem (mul_mem h2 h.memC) hq)) hne', ho.pow hy0, oy]
  norm_num

end Angle

end
end QS.RankMixed.MixedArc
