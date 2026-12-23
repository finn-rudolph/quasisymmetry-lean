module

public import QS.Proofs.AlgLargeTiltBoundary
public import QS.Proofs.AlgLargeTiltAxis
public import QS.Proofs.AlgLargeTiltExclusion
public import QS.Proofs.AlgLargeTiltOverlap
public import QS.Proofs.TransverseIsotropicSystem
public import QS.Proofs.TransverseAlgProjective
import QS.Lib.ParticularPlaceCurve
import Mathlib.Tactic.NormNum

/-! Pure X in `TransverseKernelRigidity`. Only the generic place and Path are used here.
In particular the surface dimension bound is not available. -/

@[expose] public section

namespace QS.RankTransverse.V

noncomputable section

variable [CharZero LField] {z : Jet LField} {J W : LField} {v : QS.MixedArc.Place LField}

namespace PureX

open Fast Fast.Angle

def raw (z : Jet LField) :=
  let b := (z.p*z.D z.T-z.T*z.D z.p)/z.G
  QS.LargeTilt.chart z.X z.p z.T (z.D z.G/(2*z.G)) b (z.D b) z.K z.G

theorem first (h : Path z) (hx : z.X ≠ 0) (r : QS.Isotropic.Rigid) :
    QS.LargeTilt.FirstExcluded (raw z).self := by
  intro K hK aK φ j hj hc _ e
  have hp : z.p ≠ 0 := by
    intro hz
    apply e.1
    have hu : (raw z).self.u = 0 := Subtype.ext (show z.p/z.X = 0 by rw [hz,zero_div])
    exact (congrArg φ hu).trans (map_zero _)
  let u : Signed z := ⟨j,hj,hp⟩
  have cg : QS.LargeTilt.Change (raw z) u.frame j := by
    refine QS.LargeTilt.Change.of_chart hx hp rfl rfl rfl ?_ rfl rfl rfl rfl rfl
    rw [div_div]; rfl
  exact cg.reject φ hj hc e (u.tilted_prime h r)

theorem trans (h : Path z) : Transcendental ℂ z.K := by
  intro ha
  obtain ⟨c,hc⟩ := QS.ParticularAlg.Fast.complex_of_algebraic ha
  apply h.changeK
  rw [← hc]
  obtain ⟨w,_,rfl⟩ := h.origin
  change LaurentSeries.derivative ℂ (algebraMap ℂ LField c) = 0
  rw [LaurentSeries.algebraMap_apply,TaylorField.derivative_C]

open QS.ParticularAlg

theorem scalar_base (hj : J^2 = -1) (z : Jet LField) {x : LField}
    (hx : x ∈ base z.K) : x ∈ z.base J := by
  change x ∈ PressurePlace.realField (IntermediateField.adjoin ℂ {z.K}) at hx
  rw [PressurePlace.adjoin_C] at hx
  suffices IntermediateField.adjoin ℝ ({PressurePlace.ii,z.K} : Set LField) ≤ z.base J from this hx
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.insert_subset_iff,Set.singleton_subset_iff]
  refine ⟨?_,IntermediateField.subset_adjoin ℝ _ (by simp)⟩
  have m : J ∈ z.base J := IntermediateField.subset_adjoin ℝ _ (by simp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (PressurePlace.complexConst.I_sq.trans hj.symm) with h|h
  · rw [h]; exact m
  rw [h]; exact neg_mem m

def over (hj : J^2 = -1) (q : Generic z J v) : QS.ParticularAlg.Fast.Branch.Place z.K z.G :=
  ⟨v.ord,v.ho,fun x hx => q.unit x (scalar_base hj z hx),q.pole⟩

theorem over_y (h : Path z) (hj : J^2 = -1) (q : Generic z J v) :
    (over hj q).Small (Signed.y z) := by
  let w := over hj q
  have m : z.K ∈ base z.K := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  by_cases hz : z.K = 0
  · left; rw [Signed.y,hz,zero_div]
  right
  change 0 < w.o (Signed.y z)
  rw [Signed.y,w.order.div hz h.spin,w.trivial _ m hz,w.pole]
  norm_num

theorem axis (h : Path z) (hj : J^2 = -1) (q : Generic z J v) (hx : z.X ≠ 0)
    (pole : v.ord z.X < 0) (hu : v.Small (chart z z.X).u 0)
    (ht : v.Small (chart z z.X).t 0) (ha : v.Small (chart z z.X).a 0)
    (hb : v.Small (chart z z.X).b 0) (hs : v.Small (chart z z.X).s 0) :
    QS.LargeTilt.Axis (raw z) (over hj q) := by
  refine ⟨hu,ht,?_,hb,hs,over_y h hj q,?_,?_,?_⟩
  · change v.Small (z.D z.G/(2*z.G)/z.X) 0
    rw [div_div]
    exact ha
  · exact .inr (show 0 < v.ord z.X⁻¹ by rw [v.ho.inv hx]; exact neg_pos.mpr pole)
  · exact inv_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
  exact fun h' => trans h (IsAlgebraic.inv_iff.mp h')

theorem which (hw : W ∈ ({z.X,z.T,z.D z.G/(2*z.G),(z.p*z.D z.T-z.T*z.D z.p)/z.G} : Set LField))
    (nw : W ≠ 0) (ht : v.Small (chart z W).t 0) (ha : v.Small (chart z W).a 0)
    (hb : v.Small (chart z W).b 0) : W = z.X := by
  have bad : ¬ v.Small (W/W) 0 := by rw [div_self nw]; exact v.one.absurd
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with e|e|e|e
  · exact e
  · exact (bad (by rw [e] at ht ⊢; exact ht)).elim
  · apply (bad _).elim
    nth_rw 1 [e]
    rw [div_div]
    exact ha
  exact (bad (by rw [e] at hb ⊢; exact hb)).elim

theorem conditional (h : Path z) (hj : J^2 = -1) (q : Generic z J v)
    (hw : W ∈ ({z.X,z.T,z.D z.G/(2*z.G),(z.p*z.D z.T-z.T*z.D z.p)/z.G} : Set LField))
    (nw : W ≠ 0) (pole : v.ord W < 0) (hu : v.Small (chart z W).u 0)
    (ht : v.Small (chart z W).t 0) (ha : v.Small (chart z W).a 0)
    (hb : v.Small (chart z W).b 0) (hs : v.Small (chart z W).s 0)
    (ready : z.X ≠ 0 → QS.LargeTilt.Prepared (raw z)) (rigid : QS.Isotropic.Rigid)
    (origin : QS.LargeTilt.Classification) (edge : QS.LargeTilt.EdgeClassification) : False := by
  obtain rfl := which hw nw ht ha hb
  exact QS.LargeTilt.exclude (axis h hj q nw pole hu ht ha hb hs) (inv_ne_zero nw)
    (ready nw) (first h nw rigid) origin edge

end PureX

end
end QS.RankTransverse.V
