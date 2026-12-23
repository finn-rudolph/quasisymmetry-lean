module

public import QS.Proofs.MixedArcFrameRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Assemble the chart hypotheses at the large pole. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open Polynomial Angular QS.MomentField.Puiseux
variable {v : Place K} {I L N w G iw m f x y : K} {D : K → K} {c : Profile}
variable {d : ℚ}

namespace HighProjection

variable (h : HighProjection v I L N c w iw m f x y d)

include h

theorem free_pair (A B : Polynomial ℝ) (ha : A ≠ 0) :
    h.germ.v.Exact (aeval L A+aeval L B*N) 0 := by
  have hmem (P : Polynomial ℝ) : aeval L P ∈ coeff I L := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
      exact mul_mem ((coeff I L).algebraMap_mem _)
        (pow_mem (IntermediateField.subset_adjoin ℝ _ (by simp)) n)
  have hle : coeff I L ≤ base I L N := by
    apply IntermediateField.adjoin.mono
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
    tauto
  have hN : N ∈ base I L N := IntermediateField.subset_adjoin ℝ _ (by simp)
  apply h.trivial (add_mem (hle (hmem A)) (mul_mem (hle (hmem B)) hN))
  intro he
  have hbn : aeval L B ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at he
    exact (h.free.exact A ha).ne he
  have hn : N = -aeval L A/aeval L B := by
    rw [eq_div_iff hbn]; linear_combination he
  apply h.cone.ind.mid
  have hnc : N ∈ coeff I L := by rw [hn]; exact div_mem (neg_mem (hmem _)) (hmem _)
  exact acl_mono (s := {I,L}) (t := {m,L,I}) (by intro z hz; simp at hz ⊢; tauto)
    (adjoin_subset_acl _ hnc)

theorem rates {T J : K} (hf : SixStateFlow v.D c w iw m x y T J) :
    v.Bound T d ∧ v.Bound (v.D (fS v.D w x y)) (-2+2*d) := by
  have hg : v.Bound (x^2+y^2) (-2) := h.cone.hg.bound
  have hw := h.cone.hw.bound
  have dy := h.cone.rate h.system h.large.le h.hx.bound (in_closure.mp h.field.my) h.hy.bound
  have hj : v.Bound J (-3) := by
    rw [hf.J_def]
    exact ((((v.real c.e).mul hw).mul h.cone.hm.bound).neg.div (v.num 4)).mono (by norm_num)
  have ht : v.Bound T d := by
    have hy := ((hj.mul h.hy.bound).div h.cone.hg).mono (q := d+d) (by linarith [h.large])
    rw [hf.dy] at dy
    have he := dy.sub hy
    rw [add_sub_cancel_right,mul_comm] at he
    have hh := ((he.cancel h.hx).mono (q := d) (by linarith)).add
      (((v.num 2).bound.mul h.hy.bound).mono (by linarith))
    rwa [sub_add_cancel] at hh
  have hs : v.Bound (fS v.D w x y) (-2+d) := by
    rw [hf.S]
    exact (hg.mul ht).add (((hw.mul h.hy.bound).div (v.num 2)).mono (by linarith))
  exact ⟨ht,(h.cone.rate h.system h.large.le h.hx.bound (in_closure.mp h.field.mS) hs).mono
    (by linarith)⟩

theorem to_point : ∃ g i a t Y u b : K, Angular.Point h.germ (-1-d) c L L⁻¹ N g i a t Y u b := by
  obtain ⟨i,mi,hi,si,hy⟩ := h.angle
  obtain ⟨T,J,hf⟩ := h.system.flow
  obtain ⟨ht,hs⟩ := h.rates hf
  let G := x^2+y^2
  let k := v.D (fS v.D w x y)/G
  let Y := -(i*(x⁻¹*y))
  let u := -(i*(x⁻¹*T))
  let b := -(i*((x⁻¹)^2*k))
  have hd : v.D i = 0 := by
    rcases hi with h1|h1 <;> rw [h1]
    · exact h.system.hC.deriv_I
    · rw [v.hd.neg,h.system.hC.deriv_I,neg_zero]
  have h0 : ∀ z : K, i * -(i*z) = z := by intro z; linear_combination -z*si
  have hG : G ≠ 0 := h.cone.hg.ne
  have hL : L*G=w := by rw [h.cone.hL]; exact div_mul_cancel₀ _ hG
  have r : Angular.Frame v.D I c w iw m f x y T J L G G⁻¹ k N i m⁻¹ (m*x⁻¹) Y u b :=
    ⟨⟨h.system,hf,rfl,mul_inv_cancel₀ hG,hL,div_mul_cancel₀ _ hG⟩,h.cone.hN,
      h.cone.hm.ne,si,hd,rfl,rfl,h0 _,h0 _,h0 _⟩
  have hi0 : v.Exact i 0 := by
    have hi' : v.Exact I 0 := by
      apply h.trivial (IntermediateField.subset_adjoin ℝ _ (by simp))
      intro hI; have := h.system.hC.I_sq; rw [hI] at this; norm_num at this
    rcases hi with h1|h1 <;> rw [h1]
    exacts [hi',hi'.neg]
  have mG : G ∈ h.germ.F := add_mem (pow_mem h.field.mx 2) (pow_mem h.field.my 2)
  have mk : k ∈ h.germ.F := div_mem (h.field.deriv _ h.field.mS) mG
  have hl0 : L ≠ 0 := r.state.l0
  have hex : v.Exact L 0 := h.trivial (IntermediateField.subset_adjoin ℝ _ (by simp)) hl0
  have hie : h.germ.Reg i := ⟨mi,hi0.bound⟩
  refine ⟨G⁻¹,i,m⁻¹,m*x⁻¹,Y,u,b,h.system.he,h.free,h.free_pair,
    ⟨inv_mem h.mL,hex.inv.bound.mono (by norm_num)⟩,⟨h.mN,h.n_unit.bound⟩,
    ⟨inv_mem mG,h.cone.hg.inv.bound.small (by norm_num)⟩,hie,
    ⟨inv_mem h.field.mm,h.cone.hm.inv.bound.small (by norm_num)⟩,
    mul_mem h.field.mm (inv_mem h.field.mx),h.t_order,by linarith [h.large],?_,?_,?_,
    si,mul_inv_cancel₀ hl0,?_,r.y_sq,?_,r.dinv,r.dl,r.dn,r.dg,r.da,r.dt,r.du,r.db,r.polynomial⟩
  · convert (hy.smul hie).neg using 1
    unfold Y
    linear_combination -si
  · exact ⟨neg_mem (mul_mem mi (mul_mem (inv_mem h.field.mx) (h.field.mT hf))),
      (hi0.bound.mul (h.hx.inv.bound.mul ht)).neg.mono (by linarith)⟩
  · exact ⟨neg_mem (mul_mem mi (mul_mem (pow_mem (inv_mem h.field.mx) 2) mk)),
      (hi0.bound.mul ((h.hx.inv.bound.pow 2).mul (hs.div h.cone.hg))).neg.mono
        (by push_cast; linarith)⟩
  · rw [r.n]; have := h.cone.hm.ne; field_simp
  · change v.D i/x = 0
    rw [hd,zero_div]

end HighProjection

end
end QS.RankMixed.MixedArc
