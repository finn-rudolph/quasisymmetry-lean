module

public import QS.Proofs.MixedArcCone
public import QS.Lib.MomentFieldPuiseuxBound
public import QS.Lib.MomentFieldPuiseuxCoords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Derivative bounds at an arbitrary simultaneous pole. Apply the coordinate derivations to one algebraic element at a time. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {v : Place K} {I L N w G iw m f x y : K} {D : K → K} {c : Profile}

theorem coordinate_rate (hC : IsComplexConstants v.D I) (ht : Triple I L N m)
    (hk : ∀ a ∈ base I L N, a ≠ 0 → v.ord a = 0) (hm : v.Exact m (-1))
    {d r : ℚ} (hL : v.Bound (v.D L) d) (hN : v.Bound (v.D N) d)
    (hd : v.Bound (v.D m) (d-1)) {a : K} (ha : IsAlgebraic (cube I L N m) a)
    (hb : v.Bound a r) : v.Bound (v.D a) (r+d) := by
  by_cases h0 : a = 0
  · rw [h0,v.hd.zero]; exact v.zero _
  have hr := (v.exact_ord h0).le hb
  have hi := ht.indep
  obtain ⟨ds,hs,hsI,hss,hst,hsz⟩ := exists_coordDeriv hC.I_sq hi ha 1 0 0
  obtain ⟨dt,ht',htI,hts,htt,htz⟩ := exists_coordDeriv hC.I_sq hi ha 0 1 0
  obtain ⟨dz,hz,hzI,hzs,hzt,hzz⟩ := exists_coordDeriv hC.I_sq hi ha 0 0 1
  simp only [map_one,map_zero] at hss hst hsz hts htt htz hzs hzt hzz
  have hmema : a ∈ IntermediateField.adjoin ℝ ({I,L,N,m,a} : Set K) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  have he := chain_rule v.hd hC.deriv_I ha hs ht' hz hsI htI hzI hss hst hsz hts htt htz
    hzs hzt hzz a hmema
  obtain ⟨h₁,h₂,h₃⟩ := ordGe_coordDerivs ha v.ho hk hm.ord_eq hm.ne hs ht' hz hsI htI hzI
    hss hst hsz hts htt htz hzs hzt hzz a hmema h0
  rw [he]
  exact ((hL.mul h₁).add (hN.mul h₂)).mono (by linarith) |>.add ((hd.mul h₃).mono (by linarith))

namespace Cone

variable (q : Cone v I L N w (x^2+y^2) m) (s : System v.D I c w iw m f x y)

include q s

theorem rate {d : ℚ} (hd : d ≤ -1) (hx : v.Bound x d)
    {a : K} (ha : IsAlgebraic (cube I L N m) a) {r : ℚ} (hb : v.Bound a r) :
    v.Bound (v.D a) (r+d) := by
  have hy : v.Bound y d := by
    apply bound_sq
    have h := (q.hg.bound.mono (q := 2*d) (by linarith)).sub ((hx.pow 2).mono (by norm_num))
    rwa [add_sub_cancel_left] at h
  have hw : v.Bound (v.D w) (-2 + d) := by
    rw [s.arc.dw]
    exact (((v.num 2).bound.mul q.hw.bound).mul hx).mono (by linarith)
  have hg : v.Bound (v.D (x^2+y^2)) (-2 + d) := by
    rw [norm_deriv v.hd s.arc]
    have h1 := hx.add (((v.real c.e).mul q.hm.bound).mono (by linarith))
    exact ((q.hw.bound.mul h1).neg.div (v.num 2)).mono (by linarith)
  have hm : v.Bound (v.D m) (d+2) ∨ v.Bound (v.D m) 0 := by
    rw [s.arc.dm,eq_inv_of_mul_eq_one_right s.arc.inv]
    have hy' := (((v.num 2).bound.mul hy).mul q.hw.inv.bound)
    rcases le_total (d+2) 0 with h|h
    · exact Or.inl ((v.one.bound.mono h).add (hy'.mono (by linarith)))
    · exact Or.inr (v.one.bound.add (hy'.mono (by linarith)))
  have hm' : v.Bound (v.D m) (d-1) := by
    rcases hm with h|h <;> exact h.mono (by linarith)
  refine coordinate_rate s.hC q.ind q.trivial q.hm ?_ ?_ hm' ha hb
  · rw [q.hL,v.hd.div q.hg.ne]
    have h1 := (hw.mul q.hg.bound).sub ((q.hw.bound.mul hg).mono (by linarith))
    exact (h1.div (q.hg.pow 2)).mono (by push_cast; linarith)
  · rw [q.hN,v.hd.div (pow_ne_zero _ q.hm.ne),v.hd.sq]
    have h1 := (hg.mul (q.hm.bound.pow 2)).sub
      ((q.hg.bound.mul (((v.num 2).bound.mul q.hm.bound).mul hm')).mono (by push_cast; linarith))
    exact (h1.div ((q.hm.pow 2).pow 2)).mono (by push_cast; linarith)

end Cone

end
end QS.RankMixed.MixedArc
