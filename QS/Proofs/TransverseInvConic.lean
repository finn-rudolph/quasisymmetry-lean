module

public import QS.Proofs.TransverseInvCurve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Only the norm and the tilt need an algebraicity argument. Logarithmic differentiation in K
then makes T affine in p. The nonzero conic contains no affine line, including at isotropic
slope. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F] {z : Jet F} {J : F}

def Jet.euler (z : Jet F) (x : F) := z.D x / (z.p-z.X)

theorem Flow.euler (h : Flow z) : IsRealDeriv z.euler where
  add x y := by rw [Jet.euler,h.der.add,add_div]; rfl
  mul x y := by simp only [Jet.euler,h.der.mul,div_eq_mul_inv]; ring
  const c := by rw [Jet.euler,h.der.const,zero_div]

theorem Flow.eulerK (h : Flow z) (hk : z.D z.K ≠ 0) : z.euler z.K = 2*z.K := by
  have n : z.p-z.X ≠ 0 := fun e => hk (by rw [h.dK,e,mul_zero])
  rw [Jet.euler,h.dK,mul_div_cancel_right₀ _ n]

theorem Flow.eulerX (h : Flow z) (hk : z.D z.K ≠ 0) :
    z.T = (z.K*z.euler z.X/2)*z.p + z.K*(z.r^2-z.X^2-z.X*z.euler z.X)/2 := by
  have n : z.p-z.X ≠ 0 := fun e => hk (by rw [h.dK,e,mul_zero])
  have w : z.euler z.X * (z.p-z.X) = z.X^2+2*z.r*z.T-z.r^2 := by
    rw [Jet.euler,div_mul_cancel₀ _ n,h.dX]
  linear_combination -(z.K / 2)*w - z.T*h.unit

theorem Flow.base_euler (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1) :
    ∀ x ∈ z.base J, z.euler x ∈ z.base J := by
  let M := z.base J
  have k : z.K ∈ M := IntermediateField.subset_adjoin ℝ _ (by simp)
  intro x hx
  change x ∈ IntermediateField.adjoin ℝ ({J,z.K} : Set F) at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · rw [h.euler.deriv_eq_zero_of_sq_eq_neg_one hj]; exact M.zero_mem
    · rw [h.eulerK hk]; exact mul_mem (ofNat_mem _ 2) k
  | algebraMap c => rw [h.euler.const]; exact M.zero_mem
  | add a b _ _ da db => rw [h.euler.add]; exact add_mem da db
  | mul a b ha hb da db =>
    rw [h.euler.mul]; exact add_mem (mul_mem da hb) (mul_mem ha db)
  | inv a ha da =>
    by_cases e : a = 0
    · rw [e,inv_zero,h.euler.zero]; exact M.zero_mem
    rw [h.euler.inv e]; exact mul_mem (neg_mem da) (pow_mem (inv_mem ha) _)

theorem conic_polynomial {L : Type*} [Field L] [CharZero L] (a b g : L) (n : g ≠ 0) :
    (X^2+(C a*X+C b)^2-C g : L[X]) ≠ 0 := by
  intro e
  have q := congrArg (eval 0) e
  have r := congrArg (eval 1) e
  have s := congrArg (eval (-1)) e
  simp only [eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C,eval_zero] at q r s
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at q
  have u : a*b = 0 := by linear_combination (r-s)/4
  rcases mul_eq_zero.mp u with i|i
  · subst a
    apply one_ne_zero (α := L)
    linear_combination r - q
  · subst b
    exact n (by linear_combination -q)

theorem algebraic_conic (M : IntermediateField ℝ F) {p T a b G : F} (g : G ≠ 0)
    (ng : p^2+T^2 = G) (t : T = a*p+b) (ha : a ∈ algebraicClosure M F)
    (hb : b ∈ algebraicClosure M F) (hg : G ∈ algebraicClosure M F) :
    IsAlgebraic M p ∧ IsAlgebraic M T := by
  let L := algebraicClosure M F
  have hp : IsAlgebraic M p := by
    by_contra hn
    apply (show Transcendental M p from hn).algebraicClosure
    let x : L := ⟨a,ha⟩
    let y : L := ⟨b,hb⟩
    let z : L := ⟨G,hg⟩
    refine ⟨_,conic_polynomial x y z (fun e => g (congrArg Subtype.val e)),?_⟩
    simp only [map_sub,map_add,map_pow,map_mul,aeval_X,aeval_C]
    change p^2+(a*p+b)^2-G = 0
    rw [← t,ng,sub_self]
  refine ⟨hp,mem_algebraicClosure_iff.mp ?_⟩
  rw [t]
  exact add_mem (mul_mem ha (mem_algebraicClosure_iff.mpr hp)) hb

theorem Flow.algebraic (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1) (g : z.G ≠ 0)
    (hg : IsAlgebraic (z.base J) z.G) (hx : IsAlgebraic (z.base J) z.X) : Algebraic z J := by
  let M := z.base J
  let L := algebraicClosure M F
  have sub : ∀ x ∈ M, x ∈ L := fun x hx => by
    simpa using IntermediateField.algebraMap_mem L (⟨x,hx⟩ : M)
  have x : z.X ∈ L := mem_algebraicClosure_iff.mpr hx
  have k : z.K ∈ L := sub _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have r : z.r ∈ L := by
    rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
      (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm)]
    exact L.inv_mem k
  have d : z.euler z.X ∈ L :=
    algebraic_derivatives h.euler M (fun t ht => sub _ (h.base_euler hk hj t ht)) x
  have n : (2:F) ∈ L := ofNat_mem _ 2
  obtain ⟨a,b⟩ := algebraic_conic M g (p := z.p) (T := z.T) rfl (h.eulerX hk)
    (div_mem (mul_mem k d) n)
    (div_mem (mul_mem k (sub_mem (sub_mem (pow_mem r 2) (pow_mem x 2)) (mul_mem x d))) n)
    (mem_algebraicClosure_iff.mpr hg)
  exact ⟨hx,a,b⟩

end

end QS.RankTransverse.V
