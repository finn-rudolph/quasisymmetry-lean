module

public import QS.Proofs.AlgFixedVerticalFrame
public import QS.Proofs.TransverseIsotropicLimit
public import QS.Proofs.TransverseVerticalLine
import QS.Lib.ParticularPlaceCurve
import QS.Lib.ActiveClockFieldReduced
import QS.Lib.IndependentClockDimensionShellFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exclude every chart with nonzero radial residue before bounding the dimension of the orbit.
Only the finite isotropic test and the moving vertical test are needed. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open Projective MomentField

noncomputable section

namespace Radial

abbrev Place := QS.ParticularAlg.Fast.Branch.Place

def frame (z : Jet LField) : QS.FixedVertical.Frame :=
  ⟨z.K,z.G,radial z,angular z,(radial z)⁻¹*z.X,(radial z)⁻¹*z.p,(radial z)⁻¹*z.T⟩

variable {z : Jet LField} {J W : LField}
  {v : QS.MixedArc.Place LField} {w : Place z.K z.G}

theorem derivative (h : Path z) : z.D = LaurentSeries.derivative ℂ := by
  obtain ⟨_,_,rfl⟩ := h.origin
  rfl

theorem second_eq (h : Path z) : (frame z).s = (radial z)⁻¹^2*second z := by
  change (radial z)⁻¹^2*LaurentSeries.derivative ℂ (angular z) = (radial z)⁻¹^2*z.D (angular z)
  rw [derivative h]

variable [CharZero LField]

theorem polar (h : Path z) : Projective.Polar z :=
  ⟨(Vertical.radial_bound h.toCorrect).lower,(Vertical.angular_bound h.toCorrect).lower,
    (Vertical.quartic_bound h.toCorrect).lower⟩

theorem mkPlace (h : Path z) (hj : J^2 = -1) (w : Place z.K z.G) :
    ∃ v : QS.MixedArc.Place LField, Generic z J v ∧ v.ord = w.o := by
  obtain ⟨i,hi⟩ := Angle.scalar_I hj
  have sub : z.base J ≤ PressurePlace.realField (ParticularAlg.base z.K) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rw [Set.insert_subset_iff,Set.singleton_subset_iff]
    refine ⟨?_,IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩
    rw [← hi]
    exact (ParticularAlg.base _).algebraMap_mem _
  have small : IntermediateField.adjoin ℝ ({J} : Set LField) ≤ z.base J :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  have unit : ∀ a ∈ z.base J, a ≠ 0 → w.o a = 0 := fun _ ha => w.trivial _ (sub ha)
  exact ⟨QS.MixedArc.constantsPlace h.toFlow.euler
    (h.toFlow.euler.deriv_eq_zero_of_sq_eq_neg_one hj) w.o w.order
    (fun _ ha => unit _ (small ha)),⟨unit,w.pole⟩,rfl⟩

-- The induction identifies each concrete Laurent coordinate with its chart projection.
set_option maxHeartbeats 600000 in
omit [CharZero LField] in
/-- All scaled terms lie in the same seven-generator algebra as for `ParticularAlgebraicity`. -/
theorem terms (h : Path z) (ha : radial z ≠ 0) {n : ℕ} {a : LField} (term : Term z n a) :
    (frame z).c^n*a ∈ (frame z).R := by
  let f := frame z
  have hk : z.K ∈ ParticularAlg.base z.K := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  induction term with
  | x => rw [pow_one];exact f.mx
  | p => rw [pow_one];exact f.mu
  | t => rw [pow_one];exact f.mt
  | a => rw [pow_one,show f.c*radial z = 1 from inv_mul_cancel₀ ha];exact one_mem _
  | b => rw [pow_one];exact f.mb
  | s =>
    change (radial z)⁻¹^2*second z ∈ f.R
    rw [← second_eq h]
    exact f.ms
  | k => rw [pow_zero,one_mul];exact f.base_mem hk
  | r =>
    rw [pow_zero,one_mul,← inv_eq_of_mul_eq_one_right h.unit]
    exact f.base_mem (inv_mem hk)
  | m => rw [pow_zero,one_mul];exact f.mm
  | real i =>
    rw [pow_zero,one_mul,PressurePlace.mapR]
    exact f.base_mem ((ParticularAlg.base _).algebraMap_mem _)
  | add _ _ h₁ h₂ => rw [mul_add];exact add_mem h₁ h₂
  | sub _ _ h₁ h₂ => rw [mul_sub];exact sub_mem h₁ h₂
  | mul _ _ h₁ h₂ => rw [pow_add,mul_mul_mul_comm];exact mul_mem h₁ h₂
  | up _ h₁ => rw [pow_succ',mul_assoc];exact mul_mem f.mc h₁

omit [CharZero LField] in
private theorem neg_product {K : Type} [Field K] (A : Subring K) (x y : K)
    (h : x*y ∈ A) : -x*y ∈ A := by
  rw [neg_mul]
  exact neg_mem h

omit [CharZero LField] in
private theorem norm (h : z.G ≠ 0) :
    (frame z).c^2 = (frame z).G⁻¹*((frame z).u^2+(frame z).t^2) := by
  simp only [frame, FixedVertical.Frame.c]
  rw [mul_pow,mul_pow,← mul_add,← show z.G = z.p^2 + z.T^2 from rfl,
    mul_comm _ z.G,inv_mul_cancel_left₀ h]

-- Unfolding the reciprocal scale in the Laurent field compares two
-- presentations of its product with the weight-two radial derivative.
set_option maxHeartbeats 600000 in
private theorem speed (h : Path z) (ha : radial z ≠ 0) :
    LaurentSeries.derivative ℂ (frame z).c ∈ (frame z).R := by
  have prod := terms h ha (radialTerm h.toCorrect)
  change LaurentSeries.derivative ℂ (radial z)⁻¹ ∈ (frame z).R
  rw [FixedVertical.Frame.inv_derivative,← derivative h]
  exact neg_product (frame z).R.toSubring ((frame z).c^2) (z.D (radial z)) prod

-- Check stability for all seven generators, using the shell identity to change
-- from the jet derivative to the scaled derivative on homogeneous terms.
set_option maxHeartbeats 600000 in
private theorem closed (h : Path z) (ha : radial z ≠ 0) :
    ∀ a ∈ (frame z).gens, (frame z).D a ∈ (frame z).R := by
  let f := frame z
  have dc := speed h ha
  have step {n : ℕ} {a : LField} (term : Term z n a) : f.D (f.c^n*a) ∈ f.R := by
    have low := terms h ha (term.diff h.toFlow h.spin (polar h))
    have top := terms h ha term
    have eq : f.D (f.c^n*a) = f.c^(n+1)*z.D a+n*LaurentSeries.derivative ℂ f.c*(f.c^n*a) := by
      rw [derivative h,f.apply]
      exact IndependentClock.Shell.change ActiveClock.laurentD.intDeriv _ _ _
    rw [eq]
    exact add_mem low (mul_mem (mul_mem (natCast_mem _ _) dc) top)
  have one {a : LField} (term : Term z 1 a) : f.D (f.c*a) ∈ f.R := by
    simpa only [pow_one] using step term
  intro a ma
  simp only [FixedVertical.Frame.gens,Set.mem_insert_iff,Set.mem_singleton_iff] at ma
  rcases ma with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [FixedVertical.Frame.apply]; exact mul_mem f.mc dc
  · simpa only [pow_zero,one_mul] using! step .m
  · exact one .x
  · exact one .p
  · exact one .t
  · exact one .b
  rw [second_eq h]
  exact step .s

theorem regular (h : Path z) (ha : radial z ≠ 0) (g : (frame z).Fixed w) :
    (frame z).Regular w := by
  let f := frame z
  have dg : LaurentSeries.derivative ℂ z.G = 2*radial z*z.G := by
    rw [← derivative h,radial]
    field_simp [h.spin]
  refine ⟨h.spin,ha,norm h.spin,dg,?_,speed h ha,closed h ha⟩
  have eq : f.D z.K = 2*z.K*(f.u-f.x) := by
    rw [f.apply,← derivative h,h.dK]
    simp only [f,frame,FixedVertical.Frame.c]
    ring
  have k : 2*z.K ∈ ParticularAlg.base z.K := mul_mem (ofNat_mem _ _)
    (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
  change f.D z.K ∈ f.R ∧ w.Small (f.D z.K)
  rw [eq]
  exact ⟨mul_mem (f.base_mem k) (sub_mem f.mu f.mx),(g.u.sub g.x).times _ k⟩

/-- A nonzero radial coordinate in another bounded chart permits
renormalizing the entire tuple to α=1. -/
theorem bounds (h : Path z) (hj : J^2 = -1) (q : Generic z J v)
    (hw : W ≠ 0) (hd : (chart z W).bounded v) (ha : ¬ v.Small (chart z W).a 0) :
    radial z ≠ 0 ∧ (frame z).Bounds (Angle.over hj q) := by
  have a : v.Exact (radial z/W) 0 := by
    rw [radial,div_div]; exact hd.2.2.2.1.cases.resolve_left ha
  have ne : radial z ≠ 0 := fun eq => a.ne (by rw [eq,zero_div])
  have norm {x} (b : v.Bound (x/W) 0) : v.Bound ((radial z)⁻¹*x) 0 := by
    simpa only [neg_zero,add_zero,show x/W*(radial z/W)⁻¹ = (radial z)⁻¹*x by
      field_simp [hw,ne]] using b.mul a.inv.bound
  obtain ⟨mx,mu,mt,_,mb,ms⟩ := hd
  refine ⟨ne,norm mx,norm mu,norm mt,norm mb,?_⟩
  rw [second_eq h]
  change v.Bound (second z/W^2) 0 at ms
  simpa only [mul_zero,neg_zero,add_zero,show second z/W^2*((radial z/W)⁻¹)^2 =
      (radial z)⁻¹^2*second z by field_simp [hw,ne]] using! ms.mul (a.inv.pow 2).bound

omit [CharZero LField] in
theorem survives (ha : radial z ≠ 0) (hw : W ≠ 0)
    (hd : (chart z W).bounded v) (m : v.Bound ((radial z)⁻¹*W) 0) :
    v.Exact (chart z W).a 0 := by
  refine hd.2.2.2.1.cases.resolve_left (fun s => ?_)
  have eq : (chart z W).a = radial z/W := (div_div _ _ _).symm
  have r := m.mulS s
  rw [eq,show (radial z)⁻¹*W*(radial z/W) = 1 by field_simp [hw,ha],zero_add] at r
  exact v.one.absurd r

theorem exceptional (h : Path z) (q : Generic z J v) (eq : v.ord = w.o)
    (ha : radial z ≠ 0) (hw : W ≠ 0) (pole : v.ord W < 0)
    (hd : (chart z W).bounded v) (exc : (chart z W).exceptional v)
    (a : v.Exact (chart z W).a 0) : (frame z).Fixed w := by
  obtain ⟨u,con|⟨x,t,s⟩|other|other⟩ := exc
  · exact (a.absurd con.2.1).elim
  · have line := vertical_line h.toCorrect q hw pole hd x u t (a.absurd)
    let A := (chart z W).a
    have ea : A = radial z/W := (div_div _ _ _).symm
    have norm {y} (p : v.Small (y/W) 0) : w.Small ((radial z)⁻¹*y) := by
      have hh := p.mul a.inv.bound
      rw [neg_zero,add_zero,show y/W*(chart z W).a⁻¹ = (radial z)⁻¹*y by
        change y/W*A⁻¹ = _;rw [ea];field_simp [hw,ha]] at hh
      unfold QS.MixedArc.Place.Small at hh
      rwa [eq] at hh
    refine ⟨norm x,norm u,norm t,?_,?_⟩
    · have e := line.mul (a.inv.pow 2).bound
      change v.Small ((second z/W^2+2*A*(angular z/W))*(A⁻¹)^2) _ at e
      rw [neg_zero,mul_zero,add_zero,ea,
        show (second z/W^2+2*(radial z/W)*(angular z/W))*((radial z/W)⁻¹)^2 =
          (radial z)⁻¹^2*second z+2*((radial z)⁻¹*angular z) by field_simp [hw,ha]] at e
      rw [second_eq h]
      unfold QS.MixedArc.Place.Small at e
      rwa [eq] at e
    have e := s.mul (a.inv.pow 4).bound
    change v.Small (((second z/W^2)^2+4*A^4)*(A⁻¹)^4) _ at e
    rw [neg_zero,mul_zero,add_zero,ea,
      show ((second z/W^2)^2+4*(radial z/W)^4)*((radial z/W)⁻¹)^4 =
        ((radial z)⁻¹^2*second z)^2+4 by field_simp [hw,ha]] at e
    rw [second_eq h]
    unfold QS.MixedArc.Place.Small at e
    rwa [eq] at e
  · exact (a.absurd other.2.1).elim
  exact (a.absurd other.2.1).elim

theorem test (h : Path z) (hj : J^2 = -1) (r : QS.Isotropic.Rigid)
    (ha : radial z ≠ 0) (w : Place z.K z.G) (b : (frame z).Bounds w) :
    (frame z).Fixed w := by
  obtain ⟨v,q,eq⟩ := mkPlace h hj w
  have lift {x} (p : OrdGe w.o x 0) : v.Bound x 0 := by unfold QS.MixedArc.Place.Bound; rwa [eq]
  rcases (compact h.toFlow h.spin q (polar h)).list h.toCorrect q hj with
    ⟨W,mem,hw,pole,hd,exc⟩|⟨p,c⟩
  · apply exceptional h q eq ha hw pole hd exc
    apply survives ha hw hd
    change W ∈ ({z.X,z.T,radial z,angular z} : Set LField) at mem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact lift b.x
    · exact lift b.t
    · rw [inv_mul_cancel₀ ha]; exact v.one.bound
    exact lift b.b
  have a := survives ha p.ne p.bound (lift b.u)
  exfalso
  apply a.absurd
  rcases c with c|⟨j,sj,g⟩
  · exact c.2.1
  exact (p.isotropic q sj g (Angle.limit h hj q p sj g r)).2.2.2.1

end Radial

/-- The nonzero radial case of the vertical alternative in Fast.Other.
In fact no bounded chart with nonzero radial residue can occur. -/
theorem vertical_fixed [CharZero LField] {z : Jet LField} {J W : LField}
    {v : QS.MixedArc.Place LField} (h : Path z) (hj : J^2 = -1) (r : QS.Isotropic.Rigid)
    (q : Generic z J v) (hw : W ≠ 0) (hd : (chart z W).bounded v)
    (ha : ¬ v.Small (chart z W).a 0) : False := by
  obtain ⟨ne,b⟩ := Radial.bounds h hj q hw hd ha
  have test := Radial.test h hj r ne
  let w := Angle.over hj q
  let f := Radial.frame z
  have p := test w b
  have reg := Radial.regular h ne p
  have nb : ¬ w.Small f.b := by
    intro sb
    have ss := p.velocity.sub sb.two
    rw [add_sub_cancel_right] at ss
    have four := p.quartic.sub (ss.scale ss.bounded)
    rw [← sq,add_sub_cancel_left] at four
    exact (by norm_num : (4:LField) ≠ 0) (four.unique (ofNat_mem _ _))
  obtain ⟨_,_,⟨a⟩⟩ := reg.axis b nb (fun w g _ => test w g)
  exact a.exclude reg

end
end QS.RankTransverse.V.Fast
