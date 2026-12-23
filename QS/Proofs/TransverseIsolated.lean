module

public import QS.Proofs.TransverseInvPathBase
public import QS.Proofs.TransverseIsolatedPressure
import QS.Lib.AlgIsolatedSecond

/-! Eliminate the fourth disjunct of `Fast.Chart.exceptional` under the choice of W in
`Fast.Other`. No surface bound, closure or rule for differentiating at the place is used. -/

public section

namespace QS.RankTransverse.V

open Fast Fast.Projective QS.MixedArc

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]
  {z : Jet F} {v : Place F} {J W : F}

private theorem higher {f : F} (e : v.Small f 0) : Higher v.ord f 0 := by
  rcases e with rfl|e
  · exact .zero _ _
  exact ⟨_,e,.of_eq rfl⟩

theorem Correct.isolated (h : Correct z) (q : Generic z J v) (hn : z.T ≠ 0)
    (hp : v.ord z.T < 0)
    (hu : v.Small (chart z z.T).u 0) (hx : v.Small (chart z z.T).x 0)
    (ha : v.Small (chart z z.T).a 0) (hb : v.Small (chart z z.T).b 0)
    (hs : v.Small (chart z z.T).s 0) : False := by
  have m : Over v.ord := ⟨v.ho,fun x he =>
    q.unit _ ((z.base J).algebraMap_mem _) ((map_ne_zero _).mpr he)⟩
  have nr : z.r ≠ 0 := right_ne_zero_of_mul_eq_one h.unit
  have rr : z.r ∈ z.base J := by
    rw [show z.r = z.K⁻¹ from eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h.unit)]
    exact inv_mem (IntermediateField.subset_adjoin ℝ _ (by simp))
  let a : Projective.Isolated.Setup z := ⟨h,v.ord,m,q.unit _ rr nr,hn⟩
  refine Spin.exclude ?_ a.filtered
  apply a.path.point
  · change Higher v.ord z.T⁻¹ 0
    exact ⟨-v.ord z.T,neg_pos.mpr hp,.of_eq (m.inv hn)⟩
  · change Higher v.ord (z.T⁻¹*z.X) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher hx
  · change Higher v.ord (z.T⁻¹*z.p) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher hu
  · change Higher v.ord (z.T⁻¹*radial z) 0
    rw [mul_comm,← div_eq_mul_inv,radial,div_div]
    exact higher ha
  · change Higher v.ord (z.T⁻¹*angular z) 0
    rw [mul_comm,← div_eq_mul_inv]; exact higher hb
  change Higher v.ord (z.T⁻¹^2*second z) 0
  rw [mul_comm,inv_pow,← div_eq_mul_inv]; exact higher hs

variable [CharZero LField]

/-- Supply the choice, nonzero and pole hypotheses of Other, then the
small u and the four entries of the isolated alternative. -/
theorem Path.isolated {z : Jet LField} {J W : LField} {v : Place LField}
    (h : Path z) (q : Generic z J v)
    (hw : W ∈ ({z.X,z.T,radial z,angular z} : Set LField))
    (hn : W ≠ 0) (hp : v.ord W < 0) (hu : v.Small (chart z W).u 0)
    (hx : v.Small (chart z W).x 0) (ha : v.Small (chart z W).a 0)
    (hb : v.Small (chart z W).b 0) (hs : v.Small (chart z W).s 0) : False := by
  have eq : (chart z W).a = radial z/W := by
    change z.D z.G/(2*z.G*W) = z.D z.G/(2*z.G)/W
    rw [div_div]
  rw [eq] at ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · change v.Small (z.X/z.X) 0 at hx
    rw [div_self hn] at hx
    exact v.one.absurd hx
  · rw [← eq] at ha
    exact h.toCorrect.isolated q hn hp hu hx ha hb hs
  · rw [div_self hn] at ha
    exact v.one.absurd ha
  change v.Small (angular z/angular z) 0 at hb
  rw [div_self hn] at hb
  exact v.one.absurd hb

end
end QS.RankTransverse.V
