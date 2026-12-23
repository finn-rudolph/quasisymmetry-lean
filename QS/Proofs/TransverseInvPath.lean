module

public import QS.Proofs.TransverseInvPathBase
public import QS.Proofs.TransverseInvPlaceData
public import QS.Proofs.TransverseInvConic
public import QS.Proofs.TransverseInvLift
public import QS.Proofs.TransverseAlgBranch
public import QS.Proofs.TransverseGrading
public import QS.Proofs.TransverseAlgCompact
public import QS.Proofs.TransverseAlgAngular
public import QS.Proofs.TransverseAlgCancelRate
public import QS.Proofs.TransverseAlgComponents
public import QS.Proofs.TransverseAlgLink
import QS.Proofs.TransverseInvCorrect
import QS.Proofs.MomentFieldChain
public import QS.Proofs.TransverseAlgFinite
public import QS.Proofs.TransverseAlgRapid
public import QS.Proofs.TransverseAlgEqualC
import QS.Proofs.TransverseSmallConic
import QS.Proofs.TransverseVerticalBeta
import QS.Proofs.TransverseFixedVertical
import QS.Proofs.TransverseLargeTiltEnd
import QS.Proofs.TransverseIsolated
import QS.Proofs.TransverseIsotropicLimit
import QS.Proofs.AlgIsotropicRead
import QS.Proofs.TransversePolarM
import QS.Proofs.TransverseCenterPressure

/-! The moving state, retaining the real formal germ and the last two V equations. Nontrivial
restrictions of ambient orders give the usual one-variable power rule after the algebraic
orbit step. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable [CharZero LField] {z : Jet LField} {J : LField} {o : LField → ℚ}

theorem Germ.path {w : Jet ℝ⟦X⟧} (hw : Germ w) (hk : w.D w.K ≠ 0) :
    Path (complexJet w) := by
  have h := hw.correct
  refine ⟨h,⟨w,hw,rfl⟩,?_,h.orbit h.spin h.Q h.C⟩
  rw [← (maps_complex hw.diff).K, ← (maps_complex hw.diff).D]
  exact QS.TaylorField.realToLaurent_ne_zero hk

theorem Path.real (h : Path z) : z.G ∈ realSeries ∧ z.D = LaurentSeries.derivative ℂ := by
  obtain ⟨w,hw,rfl⟩ := h.origin
  refine ⟨⟨w.G,?_⟩,rfl⟩
  rw [Jet.G,map_add,map_pow,map_pow]
  rfl

theorem Path.moving (h : Path z) (hf : Finite z) : Moving z := by
  obtain ⟨w,_,rfl⟩ := h.origin
  exact ⟨h.toFlow,h.changeK,rfl,⟨w.K,rfl⟩,⟨w.X,rfl⟩,⟨w.p,rfl⟩,⟨w.T,rfl⟩,⟨w.r,rfl⟩,hf⟩

section

variable {v : QS.MixedArc.Place LField}

/-- Remaining polar identities for the actual corrected C and M rows.
The principal field needs only their classes modulo lower weight and 1/G. -/
theorem Path.polar_rows (h : Path z) :
    let a := Fast.Projective.radial z
    let b := Fast.Projective.angular z
    let s := Fast.Projective.second z
    Fast.Projective.Lower z 2 (2*z.D s-Fast.Projective.rate z.X z.p z.T a b s) ∧
    Fast.Projective.Lower z 3 (Fast.Projective.quartic z.X z.p z.T a b s) :=
  ⟨Fast.Projective.angularLow h.toCorrect, Fast.Projective.quarticLow h.toCorrect⟩

/-- Principal motion from constant-scale derivatives in the weighted
chart, including the two leading jets for the N test. -/
theorem Path.compact (h : Path z) (q : Fast.Generic z J v) :
    Fast.Projective.Compact z v :=
  Fast.Projective.compact h.toFlow h.spin q
    ⟨Fast.Projective.radialLow h.toCorrect,h.polar_rows.1,h.polar_rows.2⟩

/-- Classification of the projective directions, including the two uses of N
on stationary directions. Here v is used only to measure orders. -/
theorem Path.projective (h : Path z) (hj : J^2 = -1) (q : Fast.Generic z J v) :
    Fast.Listed z J v := (h.compact q).list h.toCorrect q hj

/-- Exclude the smaller p directions of P at the given generic pole.
All four tests precede the dimension bound obtained from `Fast.limits`. -/
theorem Path.no_other (h : Path z) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (q : Fast.Generic z J v) :
    ¬ Fast.Other z v := by
  -- Once the generic pole is given, transcendence is no longer needed.
  clear hg
  rintro ⟨W,hw,nw,pole,hd,hu,exc⟩
  rcases exc with conic | ⟨hx,ht,hs⟩ | ⟨ht,ha,hb,hs⟩ | ⟨hx,ha,hb,hs⟩
  · exact h.small_conic q hw nw pole hd hu conic
  · by_cases ha : v.Small (Fast.chart z W).a 0
    · exact Fast.vertical_beta h.toCorrect q hw nw pole hx hu ht ha hs
    -- The radial chart uses the moving line test to isolate the fixed point.
    exact Fast.vertical_fixed h hj (QS.Isotropic.Check.rigid QS.Isotropic.Check.direct) q nw hd ha
  · exact h.pure_x hj q hw nw pole hu ht ha hb hs
  exact h.isolated q hw nw pole hu hx ha hb hs

open QS.RankMixed.MixedArc

theorem Path.conic_limit (h : Path z) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (hs : z.orbit ≤ closure (pairBase J z.K z.G))
    (q : Fast.Generic z J v) (dv : v.D = z.euler) (p : Fast.Dominant z v)
    (a : (Fast.chart z z.p).conic v) : v.Small (1+(z.T/z.p)^2) 0 := by
  have rate := Fast.preserve h.toFlow h.changeK hj hg q dv p a
  by_contra ne
  have d : Fast.Conic.Data z J v :=
    ⟨h.toCorrect,h.closed,h.changeK,hs,dv,p,a,rate,ne⟩
  exact d.excludes q hj

/-- The projective calculation on the isotropic family with p dominant. A positive arc at
the tilted equilibrium already excludes nonzero x. -/
theorem Path.iso_limit (h : Path z) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (hs : z.orbit ≤ closure (pairBase J z.K z.G))
    (q : Fast.Generic z J v) (dv : v.D = z.euler)
    (p : Fast.Dominant z v) {j : LField} (e : j = J ∨ j = -J)
    (a : (Fast.chart z z.p).iso v j) : v.Small (z.X/z.p) 0 :=
  Fast.Angle.limit h hj q p e a (QS.Isotropic.Check.rigid QS.Isotropic.Check.direct)

theorem Path.principal_direction (h : Path z) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (hs : z.orbit ≤ closure (pairBase J z.K z.G)) :
    Fast.Principal z J :=
  Fast.principal h.toFlow hj (fun _ => h.projective hj) (fun _ => h.no_other hj hg)
    (fun _ => h.conic_limit hj hg hs) (fun _ q dv p _ => h.iso_limit hj hg hs q dv p)

end

open QS.RankMixed.MixedArc in
/-- Follow the axis of the principal direction to the invariant section at infinite curvature.
Locate the center `Fast.Center` on that section. -/
theorem Path.fast_center (h : Path z) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (hs : z.orbit ≤ closure (pairBase J z.K z.G))
    (a : Fast.Axis z J) : Fast.Center z J :=
  Fast.Angle.from_tests h hj hs a (fun u => (u.pressure h).tests (u.rules h))

open QS.RankMixed.MixedArc in
/-- Positive grading of a completed branch at `Fast.Center` and survival of an
angular coordinate after restriction to z=0. -/
theorem Path.fast_grading (h : Path z) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (hs : z.orbit ≤ closure (pairBase J z.K z.G))
    (hf : Fast.Center z J) :
    Fast.Visit h.toCorrect h.closed :=
  Fast.Grading.visit h hj hs hf

/-- Transcendental norm exclusion at generic curvature. -/
theorem Path.norm_algebraic (h : Path z) (hj : J^2 = -1) :
    IsAlgebraic (z.base J) z.G := by
  by_contra hg
  obtain ⟨o,ho,hu,pole⟩ := exists_order_pole (show Transcendental (z.base J) z.G from hg)
  have f := Fast.limits h.toFlow hj (fun _ => h.projective hj)
    (fun _ => h.no_other hj hg)
  have hs := Fast.surface h.toFlow hj hg f
  have q := h.principal_direction hj hg hs
  have a := Fast.axis h.toFlow h.changeK hj h.spin ho hu pole (q o ho hu pole)
  have hf := h.fast_center hj hg hs a
  obtain ⟨F,iF,aF,bF,tF,cF,w,O,φ,r,_,_,a⟩ := h.fast_grading hj hg hs hf
  exact Fast.exclude (Fast.transport r) a.restrict

theorem Path.constants (h : Path z) (hj : J^2 = -1) : IsComplexConstants z.D J := by
  rw [h.real.2]
  have f := QS.PeriodicMoment.laurent_isComplexConstants
  refine ⟨f.deriv,hj,f.deriv.deriv_eq_zero_of_sq_eq_neg_one hj,?_⟩
  intro c hc
  obtain ⟨a,b,e⟩ := f.const c hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans f.I_sq.symm) with t|t
  · exact ⟨a,b,by rw [t]; exact e⟩
  refine ⟨a,-b,?_⟩
  rw [t,map_neg]
  exact e.trans (congrArg (algebraMap ℝ LField a + ·)
    (neg_mul_neg (algebraMap ℝ LField b) (HahnSeries.C Complex.I : LField)).symm)

/-- Take a pole of p over generic K, then a place at K infinity of the residue curve. If the
angular divisor is nondegenerate, the resulting signed initial forms are incompatible. -/
theorem Path.signed_limits (h : Path z) (hj : J^2 = -1)
    (hg : IsAlgebraic (z.base J) z.G) (hp : Transcendental (z.base J) z.p)
    (hx : Transcendental (z.base J) z.X) : z.D (Tilt.offset z) = 0 := by
  rw [Tilt.offset_iff h.toFlow h.changeK]
  by_contra na
  obtain ⟨_,_,_,a⟩ := Boundary.base_pole h.toCorrect h.changeK (h.constants hj)
    (Tilt.mem.mpr hg) na hp hx
  exact a.excludes

open QS.RankMixed.MixedArc in
/-- The equal-size and tilt-dominant cases. This step is only required if p is algebraic over the
two independent coordinates. -/
theorem Path.signed_sizes (h : Path z) (hj : J^2 = -1)
    (hp : Transcendental (z.base J) z.p)
    (ho : z.D (Tilt.offset z) = 0) {H : ℝ} (he : Tilt.offset z = algebraMap ℝ LField H)
    {v : QS.MixedArc.Place LField} (q : PairPlace v J z.K z.X)
    (dv : v.D = z.euler) (mp : z.p ∈ Tilt.field z J)
    {m : ℚ} (p : v.Exact z.p (-m)) (lt : 0 < m) : 1 < m := by
  by_contra! le
  have hn : Tilt.offset z ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := h.origin
    exact Tilt.offset_ne hw
  obtain ⟨_,a⟩ := Equal.thin h.toCorrect h.changeK hj ho he hn q mp p lt le
  exact a.excludes

open QS.RankMixed.MixedArc in
/-- The simultaneous pole with n=1 and the transverse low terms. Q gives the
bounded scaled rotation and its rate at a tie. Compare C through
relative order X/p. -/
theorem Path.joint_contact (h : Path z) (hj : J^2 = -1)
    (ho : z.D (Tilt.offset z) = 0) {H : ℝ} (he : Tilt.offset z = algebraMap ℝ LField H)
    {v : QS.MixedArc.Place LField} (q : PairPlace v J z.K z.X)
    (dv : v.D = z.euler) (mp : z.p ∈ Tilt.field z J ∨ v.Exact z.p (-3))
    {m : ℚ} (p : v.Exact z.p (-m)) (lt : 1 < m) : Joint.Data v z J m := by
  have a : Joint.Pole v z J H m := ⟨h.toCorrect,h.changeK,hj,ho,he,q,dv,p,lt⟩
  obtain ⟨j,s⟩ := a.choose_sign
  apply s.data
  rcases mp with b|b
  · exact s.bound b
  · have e : m = 3 := neg_injective (p.eq b)
    subst m
    exact Joint.Rapid.bound s

theorem Path.forced_tilt (h : Path z) (hj : J^2 = -1)
    (hp : Transcendental (z.base J) z.p) (ho : z.D (Tilt.offset z) = 0) :
    IsAlgebraic (z.base J) z.X := by
  by_contra hx
  obtain ⟨H,he,hn⟩ : ∃ H : ℝ, Tilt.offset z = algebraMap ℝ LField H ∧ Tilt.offset z ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := h.origin
    obtain ⟨H,e⟩ := Tilt.real_offset hw ho
    exact ⟨H,e,Tilt.offset_ne hw⟩
  obtain ⟨v,dv,q,b⟩ := Tilt.cubic h.toFlow h.changeK hj hx
  rcases v.cases_bound z.p 0 with bd|⟨n,p,lt⟩
  · rcases b with mp|e
    · exact Tilt.finite h.toCorrect h.changeK hj ho he dv q mp bd
    exact (by norm_num : (-3:ℚ) < 0).not_ge (e.le bd)
  have pp : v.Exact z.p (- -n) := by rwa [neg_neg]
  have l : 1 < -n := by
    rcases b with mp|e
    · exact h.signed_sizes hj hp ho he q dv mp pp (neg_pos.mpr lt)
    rw [p.eq e]
    norm_num
  exact (h.joint_contact hj ho he q dv b pp l).excludes h.toCorrect
    h.changeK hj he hn q dv b l pp

/-- Tilt algebraicity in the algebraic-norm case. -/
theorem Path.tilt_algebraic (h : Path z) (hj : J^2 = -1)
    (hg : IsAlgebraic (z.base J) z.G) : IsAlgebraic (z.base J) z.X := by
  by_cases hp : IsAlgebraic (z.base J) z.p
  · have ht : z.T ∈ Tilt.coeff z J := by
      apply QS.RankMixed.MixedArc.closure_sq (k := z.base J)
      rw [show z.T^2 = z.G - z.p^2 from by rw [Jet.G,add_sub_cancel_left]]
      exact sub_mem (Tilt.mem.mpr hg) (pow_mem (Tilt.mem.mpr hp) 2)
    obtain ⟨w,hw,rfl⟩ := h.origin
    exact Tilt.of_components hw h.changeK hj hp (Tilt.mem.mp ht)
  by_contra hx
  exact hx (h.forced_tilt hj hp (h.signed_limits hj hg hp hx))

theorem Path.algebraic (h : Path z) (hj : J^2 = -1) : Algebraic z J := by
  have g := h.norm_algebraic hj
  exact h.toFlow.algebraic h.changeK hj h.spin g (h.tilt_algebraic hj g)

theorem Path.place (h : Path z) (hj : J^2 = -1) (ho : Over o)
    (hnt : ∃ f ∈ z.curve J, f ≠ 0 ∧ o f ≠ 0) :
    ∃ u θ σ, PlaceData z o J u θ σ := by
  obtain ⟨u,θ,σ,d⟩ := curve_power (h.algebraic hj) h.toFlow hj h.closed h.changeK ho hnt
  exact ⟨u,θ,σ,d,ho,hj,h.toFlow,h.changeK,h.spin⟩

theorem Path.at_end (h : Path z) (hj : J^2 = -1) (ho : Over o) (hk : o z.K ≠ 0) :
    ∃ u θ σ, PlaceData z o J u θ σ := by
  have s : insert J z.states ⊆ z.curve J := IntermediateField.subset_adjoin ℝ _
  exact h.place hj ho ⟨z.K,s (by simp [Jet.states]),left_ne_zero_of_mul_eq_one h.unit,hk⟩

end

end QS.RankTransverse.V
