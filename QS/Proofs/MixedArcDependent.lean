module

public import QS.Proofs.MixedArcRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Dependent-base branch of projection. The two undivided laws and the drift
already force algebraicity of x, y, m when G is algebraic over ℂ(w). -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {D d : K → K} {I w iw m f x y G μ A B C R U V : K} {c : Profile}

/-- Restrict d to ℂ(w,G,μ) for the radial pole. -/
theorem radial_place (hd : IsComplexConstants d I) (hdw : d w = 2*w) (hw : w ≠ 0)
    (hG : G ∈ closure (coeff I w)) (hm : μ ∈ closure (coeff I w)) :
    ∃ v : Place K, v.D = d ∧ v.Exact w (-1) ∧ v.θ = 0 ∧ w ∈ v.L ∧ G ∈ v.L ∧ μ ∈ v.L := by
  let F := IntermediateField.adjoin ℝ ({I,w,G,μ} : Set K)
  let L := closure (coeff I w)
  have hiF : I ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwF : w ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hgF : G ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmF : μ ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hiL : I ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hwL : w ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hFL : F ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with h1|h1|h1|h1 <;> rw [h1]
    exacts [hiL,hwL,hG,hm]
  have halg : ∀ z ∈ F, IsAlgebraic (coeff I w) z :=
    fun z hz => in_closure.mp (hFL hz)
  have hcl := deriv_field hd hiF hwF (by rw [hdw]; exact mul_mem (ofNat_mem _ 2) hwF) halg
  have hne : d w ≠ 0 := by rw [hdw]; exact mul_ne_zero two_ne_zero hw
  have ht : Transcendental (IntermediateField.adjoin ℝ ({I} : Set K)) w :=
    fun h => hne (hd.deriv_eq_zero_of_isAlgebraic h)
  obtain ⟨o,ho,hk,ow⟩ := exists_order_pole ht
  have hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S :=
    ⟨{I,w,G,μ}, by simp, rfl⟩
  obtain ⟨u,θ,σ,hp⟩ := exists_power_rule hd.deriv hd.I_sq hd.deriv_I hiF hfg hcl
    hwF hne halg ho hk ⟨w,hwF,hw,by rw [ow]; norm_num⟩
  let v : Place K := ⟨d,hd.deriv,F,I,o,ho,hk,u,θ,σ,hp⟩
  have hwe : v.Exact w (-1) := ⟨hw,ow⟩
  refine ⟨v,rfl,hwe,?_,hwF,hgF,hmF⟩
  have h := hwe.deriv hwF (by norm_num)
  rw [show v.D w = 2*w from hdw] at h
  have := h.eq ((v.num 2).mul hwe)
  linarith

theorem dependent_false (hd : IsComplexConstants d I) (he : c.e ≠ 0)
    (h : Angle (closure (coeff I w)) D d c w iw m f x y G μ A B C R U V)
    (hy : Transcendental (closure (coeff I w)) y) : False := by
  have hr := h.angular_zero hy
  obtain ⟨q,-,heq,hq⟩ := h.angular_infinity hy
  have hμ : μ⁻¹ = d G/2 + C*G := by linear_combination h.RA - hr
  have hV : V = 2*G + w/4 - μ⁻¹ := by rw [h.V_eq, hμ]; ring
  have hq' : q = -w/2 + algebraMap ℝ K c.e*w*μ/2 - (2*G+w/4)*C + 2*C*μ⁻¹ := by
    rw [heq, hV, hd.deriv.sub, hd.deriv.add, hd.deriv.mul, hd.deriv.ofNat,
      hd.deriv.div_ofNat, hd.deriv.inv h.μ0, h.dμ, h.dw, h.dG]
    have hn := h.μ0
    field_simp
    ring
  have hconst : d (q/μ^2) = 0 := by
    rw [hd.deriv.div (pow_ne_zero _ h.μ0), hq, hd.deriv.sq, h.dμ]
    ring
  obtain ⟨v,hd',hw,ht,mw,mg,mm⟩ := radial_place hd h.dw
    (left_ne_zero_of_mul_eq_one h.arc.inv) h.memG h.μL
  have p : RadialPole v w G μ C (algebraMap ℝ K c.e) := by
    refine ⟨hw,ht,mw,mg,mm,v.real_ne he,h.μ0,?_,?_,?_,?_⟩ <;> rw [hd']
    exacts [h.dw,h.dμ,h.dG,hμ]
  -- Use orders directly. The ratio q/μ² is killed by d and hence constant.
  have hqp : v.Exact q (-1) := by rw [hq']; exact p.q_pole
  have hqn := hqp.div ((v.exact_ord h.μ0).pow 2)
  have hmpos := (v.exact_ord h.μ0).lt p.small_mu
  have hc := hd.const _ hconst
  -- The place is trivial on the constants used in its construction.
  obtain ⟨a,b,hab⟩ := hc
  have hI : v.Exact I 0 := by
    have hI0 : I ≠ 0 := by
      intro hz
      have := hd.I_sq
      rw [hz] at this
      norm_num at this
    have h1 := (v.exact_ord hI0).pow 2
    rw [hd.I_sq] at h1
    have := h1.eq v.one.neg
    push_cast at this
    exact ⟨hI0,by linarith⟩
  have hreg : v.Bound (q/μ^2) 0 := by
    rw [hab]
    exact (v.real _).add (((v.real _).mul hI.bound).mono (by norm_num))
  have := hqn.le hreg
  push_cast at this
  linarith

/-- No fourth-order row or elimination is required in this branch. -/
theorem dependent (hC : IsComplexConstants D I) (h : IsMovingArc D c w iw m f x y)
    (he : c.e ≠ 0) (hx : x ≠ 0) (hg0 : x^2+y^2 ≠ 0)
    (hg : IsAlgebraic (coeff I w) (x^2+y^2)) :
    IsAlgebraic (coeff I w) m ∧ IsAlgebraic (coeff I w) x ∧ IsAlgebraic (coeff I w) y := by
  let L := closure (coeff I w)
  have hG := in_closure.mpr hg
  have hw : w ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hy : y ∈ L := by
    by_cases hm : m = 0
    · have hdm := h.dm
      rw [hm,hC.deriv.zero] at hdm
      rw [show y = -w/2 by linear_combination (-w/2)*hdm - y*h.inv]
      exact div_mem (neg_mem hw) (ofNat_mem _ 2)
    obtain ⟨A,B,C,R,U,V,ha⟩ := angle_exists hC h he hx hm hg0 hG
    have hd : IsComplexConstants (radial D x) I := by
      refine ⟨radial_deriv hC.deriv x, ?_, ?_, ?_⟩
      · exact hC.I_sq
      · simp [radial,hC.deriv_I]
      · intro a hab
        exact hC.const _ ((div_eq_zero_iff.mp hab).resolve_right hx)
    by_contra hy
    have ht : Transcendental L y := by
      intro halg
      have halg' : IsAlgebraic (algebraicClosure (coeff I w) K) y := halg
      exact hy ((IntermediateField.mem_restrictScalars ℝ).mpr
        (mem_algebraicClosure_iff'.mpr (isIntegral_trans y halg'.isIntegral)))
    exact dependent_false hd he ha ht
  have hxL : x ∈ L := closure_sq (by
    simpa only [add_sub_cancel_right] using sub_mem hG (pow_mem hy 2))
  have hmL := mul_mem (ratio_mem hC h he hx hG) hxL
  rw [div_mul_cancel₀ _ hx] at hmL
  exact ⟨in_closure.mp hmL,in_closure.mp hxL,in_closure.mp hy⟩

end
end QS.RankMixed.MixedArc
