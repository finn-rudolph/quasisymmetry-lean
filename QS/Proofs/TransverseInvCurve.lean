module

public import QS.Proofs.TransverseInvOrbit
public import QS.Proofs.TransverseInvOrder
public import QS.Lib.MomentFieldLocal
public import QS.Lib.MomentFieldPowerPlace
import QS.Lib.MomentFieldValuationBridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Construct the one-variable function field and the place power rule from algebraicity of just
X,p,T. Adapt the argument of MomentFieldCoefficientRational.deriv_mem_algebraicClosure to
allow derivatives of the generators in the relative algebraic closure. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]
variable {z : Jet F} {o : F → ℚ} {J : F}

def Jet.base (z : Jet F) (J : F) := IntermediateField.adjoin ℝ ({J,z.K} : Set F)
def Jet.curve (z : Jet F) (J : F) := IntermediateField.adjoin ℝ (insert J z.states)

structure Algebraic (z : Jet F) (J : F) : Prop where
  X : IsAlgebraic (z.base J) z.X
  p : IsAlgebraic (z.base J) z.p
  T : IsAlgebraic (z.base J) z.T

theorem algebraic_derivatives {D : F → F} (h : IsRealDeriv D)
    (M : IntermediateField ℝ F)
    (hm : ∀ x ∈ M, D x ∈ algebraicClosure M F) {x : F}
    (hx : x ∈ algebraicClosure M F) : D x ∈ algebraicClosure M F := by
  have hi : IsIntegral M x := mem_algebraicClosure_iff'.mp hx
  have hs : (minpoly M x).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hi)
  have hn := hs.aeval_derivative_ne_zero (minpoly.aeval M x)
  have e := h.aeval_eq_sum (minpoly M x) x
  rw [minpoly.aeval,h.zero] at e
  have eq : D x = -((minpoly M x).sum (fun i a => D (algebraMap M F a)*x^i)) /
      aeval x (derivative (minpoly M x)) := by
    rw [eq_div_iff hn]
    linear_combination -e
  have hp : ∀ p : M[X], aeval x p ∈ algebraicClosure M F := fun p => by
    rw [show x = ((⟨x,hx⟩ : algebraicClosure M F) : F) from rfl, IntermediateField.aeval_coe]
    exact SetLike.coe_mem _
  rw [eq]
  refine div_mem (neg_mem ?_) (hp _)
  rw [Polynomial.sum_def]
  exact sum_mem fun i _ => mul_mem (hm _ (by simp)) (pow_mem hx i)

theorem Algebraic.curve (a : Algebraic z J) (h : Flow z) (hj : J^2 = -1) :
    ∀ x ∈ z.curve J, IsAlgebraic (z.base J) x := by
  let M := z.base J
  let L := algebraicClosure M F
  have sub : ∀ x ∈ M, x ∈ L := fun x hx => by
    simpa using IntermediateField.algebraMap_mem L (⟨x,hx⟩ : M)
  have sx : z.X ∈ L := mem_algebraicClosure_iff.mpr a.X
  have sp : z.p ∈ L := mem_algebraicClosure_iff.mpr a.p
  have st : z.T ∈ L := mem_algebraicClosure_iff.mpr a.T
  have sk : z.K ∈ L := sub _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have si : J ∈ L := sub _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hm : ∀ x ∈ M, z.D x ∈ L := by
    intro x hx
    change x ∈ IntermediateField.adjoin ℝ ({J,z.K} : Set F) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem u hu =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl
      · rw [h.der.deriv_eq_zero_of_sq_eq_neg_one hj]; exact L.zero_mem
      · rw [h.dK]; exact mul_mem (mul_mem (ofNat_mem _ 2) sk) (sub_mem sp sx)
    | algebraMap c => rw [h.der.const]; exact L.zero_mem
    | add x y _ _ dx dy => rw [h.der.add]; exact add_mem dx dy
    | mul x y hx hy dx dy => rw [h.der.mul]; exact add_mem (mul_mem dx (sub _ hy)) (mul_mem (sub _ hx) dy)
    | inv x hx dx =>
      by_cases x0 : x = 0
      · rw [x0,inv_zero,h.der.zero]; exact L.zero_mem
      · rw [h.der.inv x0]; exact mul_mem (neg_mem dx) (pow_mem (inv_mem (sub _ hx)) _)
  have dd : ∀ {x}, x ∈ L → z.D x ∈ L := fun hx => algebraic_derivatives h.der M hm hx
  have tilt : z.turn ∈ L :=
    sub_mem (mul_mem st (dd (dd sp))) (mul_mem sp (dd (dd st)))
  have hle : z.curve J ≤ L.restrictScalars ℝ := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    simp only [Jet.states,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact si
    · exact sk
    · exact sx
    · exact sp
    · exact st
    · exact dd sp
    · exact dd st
    · exact tilt
  exact fun _ hx => mem_algebraicClosure_iff.mp (hle hx)

theorem Over.complex (ho : Over o) (hj : J ^ 2 = -1) :
    ∀ c ∈ IntermediateField.adjoin ℝ ({J} : Set F), c ≠ 0 → o c = 0 := by
  have hJ : IsAlgebraic ℝ J :=
    ⟨X^2+1, by intro he; have e := congrArg (eval 0) he; simp at e,
      by simp [hj]⟩
  have sub : IntermediateField.adjoin ℝ ({J} : Set F) ≤ algebraicClosure ℝ F := by
    rw [IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.mpr hJ
  exact fun c hc hn => ho.ord_eq_zero_of_isAlgebraic ho.base hn
    (mem_algebraicClosure_iff.mp (sub hc))

theorem curve_power (a : Algebraic z J) (h : Flow z) (hj : J^2 = -1)
    (hd : IsDerivOn z.orbit z.D) (hk : z.D z.K ≠ 0)
    (ho : Over o) (hnt : ∃ f ∈ z.curve J, f ≠ 0 ∧ o f ≠ 0) :
    ∃ (u : F) (θ σ : ℚ), IsPowerRule o z.D (z.curve J) u θ σ := by
  have hi := h.der.deriv_eq_zero_of_sq_eq_neg_one hj
  have inc : z.orbit ≤ z.curve J := IntermediateField.adjoin.mono ℝ z.states _ (Set.subset_insert J _)
  have hd' : IsDerivOn (z.curve J) z.D := by
    apply deriv_closed h.der
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h'
    · rw [hi]; exact (z.curve x).zero_mem
    · exact inc (hd.mem x (IntermediateField.subset_adjoin ℝ _ h'))
  exact exists_power_rule h.der hj hi (IntermediateField.subset_adjoin ℝ _ (by simp))
    ⟨insert J z.states, by simp [Jet.states],rfl⟩ hd'.mem
    (IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])) hk (a.curve h hj)
    ho.toIsOrder (ho.complex hj) hnt

end

end QS.RankTransverse.V
