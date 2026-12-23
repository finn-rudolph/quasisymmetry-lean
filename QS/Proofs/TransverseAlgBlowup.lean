module

public import QS.Proofs.TransverseAlgAngular
public import QS.Proofs.TransverseAlgImage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Scale the deviations from the angular conic by a largest one. The rate theorem applies to the
whole orbit at this point. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Specialize Equal

structure Data (z : Jet F) (J : F) (v : QS.MixedArc.Place F) : Prop where
  state : Correct z
  closed : IsDerivOn z.orbit z.D
  moving : z.D z.K ≠ 0
  surface : z.orbit ≤ closure (pairBase J z.K z.G)
  dv : v.D = z.euler
  p : Dominant z v
  c : (chart z z.p).conic v
  rate : Preserves z J v
  ne : ¬ v.Small (1+(z.T/z.p)^2) 0

def twistB (z : Jet F) : F :=
  let d := chart z z.p
  let B := d.b+algebraMap ℝ F z.c.I/z.p
  ((B+2*d.t)^2-2*(1+d.t^2))/(2*(B+2*d.t))

/-- Take t as coordinate on the conic, translating b by I/p and s
by −2I/p. The third coordinate is the first order correction to b. -/
def deviations (z : Jet F) : Fin 5 → F :=
  let d := chart z z.p
  ![d.x,d.a,twistB z,d.s+2*d.b-2*twistB z,z.r/z.p]

def normalized (z : Jet F) (i j : Fin 5) := deviations z j / deviations z i

structure Largest (z : Jet F) (v : QS.MixedArc.Place F) (i : Fin 5) : Prop where
  ne : deviations z i ≠ 0
  bound : ∀ j, v.Bound (deviations z j) (v.ord (deviations z i))

variable {z : Jet F} {v : QS.MixedArc.Place F} {J : F}

namespace Data

variable (a : Data z J v)
include a

theorem choose : ∃ i, Largest z v i := by
  classical
  let S := Finset.univ.filter (fun i => deviations z i ≠ 0)
  have n : S.Nonempty := by
    have q : z.r/z.p ≠ 0 := div_ne_zero (right_ne_zero_of_mul_eq_one a.state.unit) a.p.ne
    exact ⟨4,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩
  obtain ⟨i,hi,e⟩ := Finset.exists_min_image S (fun i => v.ord (deviations z i)) n
  refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
  intro j
  by_cases h : deviations z j = 0
  · exact Or.inl h
  exact Or.inr (e j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

omit a in
theorem base :
    z.p ∈ z.orbit ∧ z.T ∈ z.orbit ∧ z.X ∈ z.orbit ∧ z.K ∈ z.orbit := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact IntermediateField.subset_adjoin ℝ _ (by simp [Jet.states])

theorem mr : z.r ∈ z.orbit := by
  have k := left_ne_zero_of_mul_eq_one a.state.unit
  rw [show z.r = z.K⁻¹ from mul_left_cancel₀ k (a.state.unit.trans (mul_inv_cancel₀ k).symm)]
  exact inv_mem base.2.2.2

theorem mg : z.G ∈ z.orbit := add_mem (pow_mem base.1 2) (pow_mem base.2.1 2)

theorem mb : (z.p*z.D z.T-z.T*z.D z.p)/z.G ∈ z.orbit :=
  div_mem (sub_mem (mul_mem base.1 (a.closed.mem _ base.2.1))
    (mul_mem base.2.1 (a.closed.mem _ base.1))) a.mg

theorem member (i : Fin 5) : deviations z i ∈ z.orbit := by
  let d := chart z z.p
  have b : d.b ∈ z.orbit := div_mem a.mb base.1
  have t : d.t ∈ z.orbit := div_mem base.2.1 base.1
  have f : d.b + algebraMap ℝ F z.c.I/z.p + 2*d.t ∈ z.orbit :=
    add_mem (add_mem b (div_mem (z.orbit.algebraMap_mem _) base.1)) (mul_mem (ofNat_mem _ 2) t)
  have q : twistB z ∈ z.orbit := div_mem (sub_mem (pow_mem f 2) (mul_mem
    (ofNat_mem _ 2) (add_mem (one_mem _) (pow_mem t 2)))) (mul_mem (ofNat_mem _ 2) f)
  fin_cases i
  · exact div_mem base.2.2.1 base.1
  · exact div_mem (a.closed.mem _ a.mg) (mul_mem (mul_mem (ofNat_mem _ 2) a.mg) base.1)
  · exact q
  · exact sub_mem (add_mem (div_mem (a.closed.mem _ a.mb) (pow_mem base.1 2))
      (mul_mem (ofNat_mem _ 2) b)) (mul_mem (ofNat_mem _ 2) q)
  exact div_mem a.mr base.1

def germ : QS.MixedArc.Germ F where
  v := v
  F := z.orbit
  D := v.D
  hd := v.hd
  closed := by
    intro x hx
    rw [a.dv,Jet.euler]
    exact div_mem (a.closed.mem _ hx) (sub_mem base.1 base.2.2.1)
  preserve := fun m h => a.rate _ (a.surface m) _ h

variable {i : Fin 5} (l : Largest z v i)
include l

theorem reg (j : Fin 5) : a.germ.Reg (normalized z i j) :=
  ⟨div_mem (a.member j) (a.member i),((l.bound j).div (v.exact_ord l.ne)).mono (by simp)⟩

theorem log : a.germ.Reg (v.D (deviations z i)/deviations z i) := by
  have n : a.germ.Term (v.ord (deviations z i)) (deviations z i) := ⟨a.member i,l.bound _⟩
  exact ⟨div_mem n.deriv.mem n.mem,(n.deriv.bd.div (v.exact_ord l.ne)).mono (by simp)⟩

theorem derivative (j : Fin 5) :
    v.D (deviations z j)/deviations z i =
      v.D (normalized z i j) + (v.D (deviations z i)/deviations z i)*normalized z i j := by
  have e := l.ne
  rw [normalized,v.hd.div e]
  field_simp
  ring

end Data

end Fast.Conic

end

end QS.RankTransverse.V
