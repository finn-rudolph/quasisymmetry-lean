module

public import QS.Proofs.MixedArcGeneric
public import QS.Proofs.MixedArcDependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! If m depends algebraically on w, the angle coordinates satisfy the exact line y = Bx − w/2 with B algebraic over w. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}


open QS.MomentField.Puiseux

structure Line (D : K → K) (I : K) (c : Profile) (w iw m f x y : K)
    (F : IntermediateField ℝ K) (B R : K) : Prop where
  sys : System D I c w iw m f x y
  field : ClosedArc D I w m f x y F
  alg : ∀ a ∈ F, IsAlgebraic (base I w (x^2+y^2)) a
  mm : m ∈ closure (coeff I w)
  mb : B ∈ closure (coeff I w)
  bf : B ∈ F
  dm : radial D x m = 2*B/w
  db : radial D x B = R
  eq : y = B*x-w/2

theorem line_exists (s : System D I c w iw m f x y) (h : ClosedArc D I w m f x y F)
    (ha : ∀ a ∈ F, IsAlgebraic (base I w (x^2+y^2)) a) (hm : IsAlgebraic (coeff I w) m) :
    ∃ B R, Line D I c w iw m f x y F B R := by
  let B := w*radial D x m/2
  have hh := in_closure.mpr hm
  have hw : w ∈ closure (coeff I w) :=
    le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hb : B ∈ closure (coeff I w) :=
    div_mem (mul_mem hw (radial_closed s.hC s.arc.dw s.hx _ hh)) (ofNat_mem _ 2)
  have bf : B ∈ F := div_mem (mul_mem h.mw (div_mem (h.deriv _ h.mm) h.mx)) (ofNat_mem _ 2)
  refine ⟨B,_,s,h,ha,hh,hb,bf,?_,rfl,?_⟩
  · unfold B; have := s.hw;field_simp
  · unfold B radial
    rw [s.arc.dm,eq_inv_of_mul_eq_one_right s.arc.inv]
    have := s.hw
    have := s.hx
    field_simp
    ring

namespace Line

variable (s : Line D I c w iw m f x y F B R)
include s


theorem mw : w ∈ closure (coeff I w) :=
  le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))

theorem mi : I ∈ closure (coeff I w) :=
  le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))

theorem tx : Transcendental (closure (coeff I w)) x := by
  intro hx
  have h0 : x ∈ acl (algClosure (coeff I w) : Set K) := by
    rw [mem_acl,IntermediateField.adjoin_self]
    exact hx
  have h1 : x ∈ closure (coeff I w) := mem_acl_coe_iff.mp (acl_algClosure h0)
  have h2 : y ∈ closure (coeff I w) := by
    rw [s.eq]; exact sub_mem (mul_mem s.mb h1) (div_mem s.mw (ofNat_mem _ 2))
  exact s.sys.norm_trans (in_closure.mp (add_mem (pow_mem h1 2) (pow_mem h2 2)))

theorem tz : Transcendental (closure (coeff I w)) (x/w^2) := by
  intro h
  apply s.tx
  have hw : IsAlgebraic (closure (coeff I w)) w := in_closure.mp (le_closure _ s.mw)
  have h1 := h.mul (hw.pow 2)
  rwa [div_mul_cancel₀ _ (pow_ne_zero 2 s.sys.hw)] at h1

theorem dbx : D B = R*x := (div_eq_iff s.sys.hx).mp s.db

theorem dy : D y = B*D x + R*x^2 - w*x := by
  rw [s.eq,s.sys.hC.deriv.sub,s.sys.hC.deriv.mul,s.sys.hC.deriv.div_ofNat,s.dbx,s.sys.arc.dw]
  ring

theorem dx : (x+B*y)*D x = -(w*(x+algebraMap ℝ K c.e*m))/4 - y*(R*x^2-w*x) := by
  have h := norm_deriv s.sys.hC.deriv s.sys.arc
  rw [s.sys.hC.deriv.add,s.sys.hC.deriv.sq,s.sys.hC.deriv.sq,s.dy] at h
  linear_combination h/2

theorem pair_alg (hu : U=x ∨ U=x/w^2) (a : K) (ha : a ∈ F) :
    IsAlgebraic (pairBase I U w) a := by
  let k := pairBase I U w
  have hw : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hi : I ∈ k := unit_sub (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hU : U ∈ k := unit_sub (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hx : x ∈ k := by
    rcases hu with h|h
    · rwa [← h]
    · rw [h] at hU
      have h1 := mul_mem hU (pow_mem hw 2)
      rwa [div_mul_cancel₀ x (pow_ne_zero 2 s.sys.hw)] at h1
  have hle : coeff I w ≤ k := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with h|h <;> rw [h]
    exacts [hi,hw]
  have hb : B ∈ closure k := in_closure.mpr (isAlgebraic_of_le hle (in_closure.mp s.mb))
  have hy : y ∈ closure k := by
    rw [s.eq]
    exact sub_mem (mul_mem hb (le_closure k hx)) (div_mem (le_closure k hw) (ofNat_mem _ 2))
  have hG := add_mem (pow_mem (le_closure k hx) 2) (pow_mem hy 2)
  apply in_closure.mp
  apply mem_acl_coe_iff.mp
  refine acl_subset_of_subset ?_ ((mem_acl _ _).mpr (s.alg _ ha))
  intro b hm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with h|h|h <;> rw [h]
  exacts [subset_acl _ hi,subset_acl _ hw,mem_acl_coe_iff.mpr hG]

end Line

end
end QS.RankMixed.MixedArc
