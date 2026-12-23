module

public import QS.Proofs.TransverseAlgForced
public import QS.Proofs.MixedArcPair
public import QS.Proofs.MixedArcReduceMap
public import QS.Lib.MixedArcWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Use the two-coordinate estimates of `MixedArcPair` at a pole of X over
constant curvature residue. The order on the full field has no power rule. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

open QS.MixedArc QS.RankMixed.MixedArc

variable {z : Jet F} {J : F} {v : QS.MixedArc.Place F} {H : ℝ}

def field (z : Jet F) (J : F) := closure (pairBase J z.K z.X)

theorem base_eq : unitBase J z.K = z.base J := by
  rw [unitBase,Jet.base,Set.pair_comm]

theorem fiber (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (hx : Transcendental (z.base J) z.X) :
    ∃ v : QS.MixedArc.Place F, v.D = z.euler ∧ PairPlace v J z.K z.X := by
  have ht : Transcendental (IntermediateField.adjoin ℝ ({J} : Set F)) z.K :=
    h.der.transcendental_of_deriv_ne_zero (fun _ e =>
      h.der.eq_zero_of_mem_adjoin (fun a ha => by
        rw [Set.mem_singleton_iff.mp ha,h.der.deriv_eq_zero_of_sq_eq_neg_one hj]) e) hk
  rw [← base_eq] at hx
  obtain ⟨o,ho,hu,hx'⟩ := exists_order_pole hx
  have hi : IntermediateField.adjoin ℝ ({J} : Set F) ≤ unitBase J z.K :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  have di := h.euler.deriv_eq_zero_of_sq_eq_neg_one hj
  let v := constantsPlace h.euler di o ho (fun c hc => hu c (hi hc))
  exact ⟨v,rfl,di,ht,hx,hu,hx.ne_zero,hx'⟩

theorem memK : z.K ∈ unitBase J z.K := IntermediateField.subset_adjoin ℝ _ (by simp)

theorem memG (he : offset z = algebraMap ℝ F H) : z.G ∈ unitBase J z.K := by
  rw [show z.G = algebraMap ℝ F H - z.K/4 from eq_sub_of_add_eq he]
  exact sub_mem ((unitBase J z.K).algebraMap_mem H) (div_mem memK (ofNat_mem _ 4))

theorem memr (h : Flow z) : z.r ∈ unitBase J z.K := by
  have e : z.r = z.K⁻¹ := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
    (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm)
  rw [e]
  exact inv_mem memK

theorem memX : z.X ∈ field z J :=
  le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))

theorem sub : unitBase J z.K ≤ field z J := unit_sub.trans (le_closure _)

theorem memT (he : offset z = algebraMap ℝ F H) (p : z.p ∈ field z J) :
    z.T ∈ field z J := by
  apply closure_sq
  rw [show z.T^2 = z.G-z.p^2 from by rw [Jet.G]; ring]
  exact sub_mem (sub (memG he)) (pow_mem p 2)

theorem field_closed (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (p : z.p ∈ field z J) (t : z.T ∈ field z J) :
    ∀ a ∈ field z J, z.euler a ∈ field z J := by
  let M := pairBase J z.K z.X
  let L := field z J
  have r : z.r ∈ L := sub (memr h)
  have x : z.X ∈ L := memX
  have hm : ∀ a ∈ M, z.euler a ∈ L := by
    intro a ha
    apply h.euler.deriv_mem_of_adjoin_le (le_closure M) _ ha
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · rw [Jet.euler,h.dX]
      exact div_mem (sub_mem (add_mem (pow_mem x 2)
        (mul_mem (mul_mem (ofNat_mem L 2) r) t)) (pow_mem r 2)) (sub_mem p x)
    · apply sub
      rw [base_eq] at hy ⊢
      exact h.base_euler hk hj y hy
  exact fun a ha => algebraic_derivatives h.euler M hm ha

theorem boundT (h : Correct z) (q : PairPlace v J z.K z.X)
    (he : offset z = algebraMap ℝ F H) (p : v.Bound z.p 0) : v.Bound z.T 0 := by
  have g : v.Exact z.G 0 := ⟨h.spin,q.unit _ (memG he) h.spin⟩
  have t := g.bound.sub ((p.pow 2).mono (by norm_num))
  rw [Jet.G,add_sub_cancel_left] at t
  by_cases hz : z.T = 0
  · rw [hz]; exact v.zero _
  exact Or.inr (by have h₀ := ((v.exact_ord hz).pow 2).le t; norm_num at h₀; linarith)

theorem rate_at_finite (h : Flow z) (hk : z.D z.K ≠ 0) (q : PairPlace v J z.K z.X)
    (dv : v.D = z.euler) (p : v.Bound z.p 0) (t : v.Bound z.T 0) :
    ∀ {a : F} {n : ℚ}, a ∈ field z J → v.Bound a n → v.Bound (z.euler a) n := by
  have k : v.Exact z.K 0 := ⟨left_ne_zero_of_mul_eq_one h.unit,
    q.unit _ memK (left_ne_zero_of_mul_eq_one h.unit)⟩
  have r : v.Exact z.r 0 := ⟨right_ne_zero_of_mul_eq_one h.unit,
    q.unit _ (memr h) (right_ne_zero_of_mul_eq_one h.unit)⟩
  have l : v.Exact (z.p-z.X) (-1) := by
    rw [sub_eq_neg_add]
    exact q.pole.neg.add (p.small (by norm_num))
  have ex : v.Bound (z.euler z.X/z.X) 0 := by
    rw [Jet.euler,h.dX]
    have a := ((v.num 2).bound.mul r.bound).mul t
    have b := ((q.pole.bound.pow 2).add (a.mono (by norm_num))).sub
      ((r.bound.pow 2).mono (by norm_num))
    exact ((b.div l).div q.pole).mono (by norm_num)
  have dk : v.Bound (v.D z.K) 0 := by
    rw [dv,h.eulerK hk]
    exact ((v.num 2).bound.mul k.bound).mono (by norm_num)
  have eq : v.D z.X = (z.euler z.X/z.X)*z.X := by rw [dv,div_mul_cancel₀ _ q.pole.ne]
  intro a n ma ha
  rw [← dv]
  simpa only [add_zero] using q.rate (in_closure.mp ma) eq dk ex ha

end Tilt

end

end QS.RankTransverse.V
