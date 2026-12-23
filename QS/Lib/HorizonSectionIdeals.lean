module

public import QS.Lib.HorizonSectionNormals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Ideal arithmetic in the specified patch. In particular we use
exactly E*N for the final error, without a bound on the relative
rates of curvature, phase and the section parameter. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open Velocity

noncomputable section

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {R : Subring K} {δ : Derivation ℤ R R} {t : R}

def sec (t : R) (I : Ideal R) := I ⊔ Ideal.span {t}

theorem sec_self (t : R) (I : Ideal R) : t ∈ sec t I :=
  Submodule.mem_sup_right (Ideal.mem_span_singleton_self t)

theorem sec_mono {I J : Ideal R} (h : I ≤ J) : sec t I ≤ sec t J := sup_le_sup h le_rfl

theorem sec_mul {I J L : Ideal R} (h : I*J ≤ L) : sec t I * sec t J ≤ sec t L := by
  unfold sec
  rw [Ideal.sup_mul,Ideal.mul_sup]
  exact sup_le (sup_le (h.trans le_sup_left) (Ideal.mul_le_right.trans le_sup_right))
    (Ideal.mul_le_left.trans le_sup_right)

theorem on_sec {I J : Ideal R} (hle : J ≤ I) (z : R) (hz : z ∈ I)
    (hs : z ∈ sec t J) : OnSection t I J z.val := by
  obtain ⟨b,hb,u,hu,he⟩ := Submodule.mem_sup.mp hs
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hu
  exact ⟨z,b,r,rfl,hz,hle hb,hb,he.symm⟩

theorem error_le (R : Subring K) (x : ℕ → K) : errors R x ≤ normal R x := by
  refine sup_le Ideal.mul_le_right (Ideal.span_le.mpr ?_)
  intro r hr
  apply Ideal.subset_span
  change r.val ∈ [c x,w x] at hr
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
  tauto

theorem y_le (R : Subring K) (x : ℕ → K) : ideal R [y x] ≤ normal R x := by
  apply Ideal.span_le.mpr
  intro r hr
  apply Ideal.subset_span
  change r.val ∈ [y x] at hr
  simp only [normals,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
  tauto

theorem square_le (R : Subring K) (x : ℕ → K) :
    normal R x * normal R x ≤ errors R x :=
  (Ideal.mul_mono (show normal R x ≤ center R x from le_sup_left) le_rfl).trans le_sup_left

variable [CharZero K] (p : Locus D x V) (h : Patch D x V R δ t)
include p h

theorem raw_y : (3648:R)*Y₀ p h = ⟨y x,(chart p h).Y₀.mem⟩ := by
  apply Subtype.ext
  change 3648*(y x/3648) = y x
  ring

theorem y_mem : Y₀ p h ∈ ideal R [y x] := by
  apply ((ideal R [y x]).unit_mul_mem_iff_mem
    (show IsUnit (3648:R) from h.number 3648 (by decide))).mp
  rw [raw_y]
  exact Ideal.subset_span List.mem_cons_self

theorem orders :
    Orders (coords p h) (V₀ p h) (eighth p h) (Y₀ p h) t
      (sec t (normal R x)) (sec t (errors R x)) (sec t (errors R x * normal R x)) := by
  have hn := y_le R x (y_mem p h)
  have he (z : R) (hz : z.val ∈ [(x 0)⁻¹,x 19]) : Y₀ p h*z ∈ sec t (errors R x) := by
    have hc : z ∈ center R x :=
      Submodule.mem_sup_right (Ideal.subset_span (List.mem_cons_of_mem _ hz))
    rw [mul_comm]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Ideal.mul_mem_mul hc hn))
  have hf : Four x (sec t (normal R x)) :=
    fun z hz => Submodule.mem_sup_left (upper z hz)
  obtain ⟨hg,ha,hb,hs⟩ := (change_iff p h _ (sec_self t _)).mp hf
  refine ⟨ready p h,h.number,?_,rfl,sec_mono (error_le R x),sec_mono Ideal.mul_le_left,
    sec_mul (square_le R x),sec_mul le_rfl,sec_self t _,hg,ha,hb,hs,Submodule.mem_sup_left hn,
    ?_,?_,he _ ?_,he _ ?_⟩
  · apply Subtype.ext
    change (8:K)*(8:K)⁻¹ = 1
    exact mul_inv_cancel₀ (by norm_num)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Ideal.subset_span (show (coords p h 7).val ∈ [c x,w x] from List.mem_cons_self)))
  · apply Submodule.mem_sup_left
    apply Submodule.mem_sup_right
    apply ((ideal R [c x,w x]).unit_mul_mem_iff_mem
      (show IsUnit (24:R) from h.number 24 (by decide))).mp
    apply Ideal.subset_span
    change 24*(w x/24) ∈ [c x,w x]
    rw [show 24*(w x/24) = w x by ring]; simp
  · change x 1 ∈ [(x 0)⁻¹,x 19]
    rw [(chart p h).ki_eq]; simp
  change x 19 ∈ [(x 0)⁻¹,x 19]
  simp

end
end QS.IndependentClock.Horizon.Fiber
