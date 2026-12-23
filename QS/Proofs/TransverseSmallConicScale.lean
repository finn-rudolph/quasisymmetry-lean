module

public import QS.Proofs.TransverseSmallConicRows
public import QS.Lib.AlgIsolatedMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two external scales W and r. In the small-p alternative both
T and β have full weight one, so G has full weight two. We never
differentiate the order of an arbitrary element of the ambient field. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective.SmallConic

open QS.MixedArc

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {z : Jet F} {v : Place F} {W r J f : F} {n i : ℕ}

private theorem units {x a u t b : F} (nz : x = 1 ∨ t = 1 ∨ a = 1 ∨ b = 1)
    (hx : v.Small x 0) (ha : v.Small a 0) (hu : v.Small u 0)
    (ht : v.Bound t 0) (hb : v.Bound b 0)
    (hc : v.Small ((b+2*t)^2-2*(u^2+t^2)) 0) :
    v.Exact t 0 ∧ v.Exact b 0 := by
  have us : v.Small (2*u^2) 0 := by
    rw [sq]
    simpa only [add_zero] using (v.num 2).bound.mulS (hu.mul hu.bound)
  have e : v.Small (b^2+4*t*b+2*t^2) 0 := by
    rw [show b^2+4*t*b+2*t^2 = (b+2*t)^2-2*(u^2+t^2)+2*u^2 by ring]
    exact hc.add us
  have et : v.Exact t 0 := by
    refine ht.cases.resolve_left fun st => ?_
    have f : v.Small (4*t*b) 0 := by
      simpa only [add_zero] using ((v.num 4).bound.mulS st).mul hb
    have g : v.Small (2*t^2) 0 := by
      rw [sq]
      simpa only [add_zero] using (v.num 2).bound.mulS (st.mul ht)
    have h := (e.sub g).sub f
    rw [add_sub_cancel_right,add_sub_cancel_right,sq] at h
    have sb := (small_factor hb hb h).elim id id
    rcases nz with rfl|rfl|rfl|rfl
    · exact v.one.absurd hx
    · exact v.one.absurd st
    · exact v.one.absurd ha
    exact v.one.absurd sb
  refine ⟨et,hb.cases.resolve_left fun sb => ?_⟩
  have f : v.Small (b^2+4*t*b) 0 := by
    rw [sq]
    exact (show v.Small (b*b) 0 by simpa using sb.mul hb).add
      (by simpa using ((v.num 4).bound.mul ht).mulS sb)
  have h := e.sub f
  rw [add_sub_cancel_left] at h
  exact (show v.Exact (2*t^2) 0 by simpa using (v.num 2).mul (et.pow 2)).absurd h

/-- At least one of the five first variations survives. -/
def Pivot (z : Jet F) (W r : F) : Prop :=
  r = z.X/W ∨ r = radial z/W ∨ r = ell z/W^2 ∨ r = defect z/W^2 ∨ r = z.r/W

structure Frame (z : Jet F) (v : Place F) (W r : F) : Prop extends Correct z where
  ne : W ≠ 0
  nr : r ≠ 0
  pos : 0 < v.ord r
  le : v.ord r + v.ord W ≤ 0
  p : v.Small z.p (v.ord W)
  t : v.Exact z.T (v.ord W)
  b : v.Exact (angular z) (v.ord W)
  k : v.Bound z.K 0
  invK : v.Exact z.r 0
  x : v.Bound z.X (v.ord r + v.ord W)
  a : v.Bound (radial z) (v.ord r + v.ord W)
  l : v.Bound (ell z) (v.ord r + 2*v.ord W)
  c : v.Bound (defect z) (v.ord r + 2*v.ord W)
  pivot : Pivot z W r

omit [CharZero F] in
private theorem restore (nw : W ≠ 0) (h : v.Bound (f/W^n) (v.ord r)) :
    v.Bound f (v.ord r + n*v.ord W) := by
  simpa only [div_mul_cancel₀ _ (pow_ne_zero n nw)] using
    h.mul ((v.exact_ord nw).pow n).bound

/-- Choose r of least order among the nonzero scaled normals.
Including (1/K)/W gives ord r ≤ -ord W, which pays for Grade.up. -/
theorem frame (h : Correct z) (q : Generic z J v)
    (hw : W ∈ ({z.X,z.T,radial z,angular z} : Set F)) (nw : W ≠ 0)
    (pole : v.ord W < 0) (m : (chart z W).bounded v)
    (hu : v.Small (chart z W).u 0) (a : (chart z W).conic v) :
    ∃ r, Frame z v W r := by
  classical
  have eq : (chart z W).a = radial z/W := (div_div _ _ _).symm
  have nz : (chart z W).x = 1 ∨ (chart z W).t = 1 ∨
      (chart z W).a = 1 ∨ (chart z W).b = 1 := by
    rw [eq]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact .inl (div_self nw)
    · exact .inr (.inl (div_self nw))
    · exact .inr (.inr (.inl (div_self nw)))
    exact .inr (.inr (.inr (div_self nw)))
  obtain ⟨st,sb⟩ := units nz a.1 a.2.1 hu m.2.2.1 m.2.2.2.2.1 a.2.2.2
  have ew := v.exact_ord nw
  have exactW {y : F} (e : v.Exact (y/W) 0) : v.Exact y (v.ord W) := by
    simpa only [div_mul_cancel₀ _ nw,zero_add] using e.mul ew
  have p : v.Small z.p (v.ord W) := by
    change v.Small (z.p/W) 0 at hu
    simpa only [div_mul_cancel₀ _ nw,zero_add] using hu.mul ew.bound
  have k : v.Bound z.K 0 :=
    Evaluation.bounded v _ q.unit (IntermediateField.subset_adjoin ℝ _ (by simp))
  have er : v.Exact z.r 0 := by
    have hn := right_ne_zero_of_mul_eq_one h.unit
    have hm : z.r ∈ z.base J := by
      rw [show z.r = z.K⁻¹ from eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h.unit)]
      exact inv_mem (IntermediateField.subset_adjoin ℝ _ (by simp))
    exact ⟨hn,q.unit _ hm hn⟩
  have el : v.Small (ell z/W^2) 0 := by
    rw [ell,add_div,show 2*z.p*angular z/W^2 = 2*(z.p/W)*(angular z/W) by ring]
    exact a.2.2.1
  have ec : v.Small (defect z/W^2) 0 := by
    rw [show defect z/W^2 = (angular z/W+2*(z.T/W))^2-2*((z.p/W)^2+(z.T/W)^2) by
      unfold defect
      ring]
    exact a.2.2.2
  let S : Finset F := {z.X/W,radial z/W,ell z/W^2,defect z/W^2,z.r/W}
  have e := er.div ew
  have H : (S.filter (· ≠ 0)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨by simp [S],e.ne⟩⟩
  obtain ⟨r,hr,lo⟩ := Finset.exists_min_image _ v.ord H
  obtain ⟨mem,nr⟩ := Finset.mem_filter.mp hr
  have pivot : Pivot z W r := by simpa [S,Pivot] using mem
  have pos : 0 < v.ord r := by
    suffices v.Small r 0 from this.resolve_left nr
    rcases pivot with rfl|rfl|rfl|rfl|rfl
    · exact a.1
    · exact eq ▸ a.2.1
    · exact el
    · exact ec
    exact e.bound.small (by linarith)
  have ge {y : F} (hy : y ∈ S) : v.Bound y (v.ord r) := by
    by_cases h₀ : y = 0
    · exact .inl h₀
    exact .inr (lo _ (Finset.mem_filter.mpr ⟨hy,h₀⟩))
  have one {y : F} (hy : y/W ∈ S) : v.Bound y (v.ord r+v.ord W) := by
    simpa only [div_mul_cancel₀ _ nw] using (ge hy).mul ew.bound
  refine ⟨r,⟨h,nw,nr,pos,?_,p,exactW st,exactW sb,k,er,one (by simp [S]),
    one (by simp [S]),?_,?_,pivot⟩⟩
  · have l := e.le (ge (by simp [S]))
    linarith
  · simpa using restore (v := v) (f := ell z) (n := 2) (r := r) nw (ge (by simp [S]))
  · simpa using restore (v := v) (f := defect z) (n := 2) (r := r) nw (ge (by simp [S]))

namespace Frame

variable (h : Frame z v W r)
include h

omit [CharZero F] in
theorem norm : v.Exact z.G (2*v.ord W) := by
  have e := h.p.mul h.p.bound
  rw [← sq,← two_mul] at e
  rw [Jet.G,add_comm]
  exact (show v.Exact (z.T^2) (2*v.ord W) by simpa using h.t.pow 2).add e

theorem moving : v.Exact (z.T*angular z-2*z.p^2) (2*v.ord W) := by
  have e := h.p.mul h.p.bound
  rw [← sq,← two_mul] at e
  exact (show v.Exact (z.T*angular z) (2*v.ord W) by rw [two_mul]; exact h.t.mul h.b).sub
    (by simpa using (v.num 2).bound.mulS e)

omit [CharZero F] in
theorem bound (d : Grade z n i f) :
    v.Bound f (i*v.ord r+n*v.ord W) := by
  induction d with
  | x => simpa using h.x
  | p => simpa using h.p.bound
  | t => simpa using h.t.bound
  | a => simpa using h.a
  | b => simpa using h.b.bound
  | l => simpa using h.l
  | c => simpa using h.c
  | k => simpa using h.k
  | r => simpa using h.invK.bound
  | real c => simpa using v.real c
  | add _ _ e l => exact e.add l
  | sub _ _ e l => exact e.sub l
  | mul _ _ e l =>
    apply (e.mul l).mono
    push_cast
    linarith
  | up _ e =>
    apply e.mono
    push_cast
    linarith [h.le]
  | mono _ le e =>
    exact e.mono (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) h.pos.le) _)
  | guard _ e =>
    apply (h.norm.inv.bound.mul e).mono
    push_cast
    linarith

/-- Use the formal-series construction shared with the isolated point.
Its derivative here is the original unscaled derivative. -/
def series : Spin.Chart F where
  o := v.ord
  v := ⟨v.ho,fun _ ha => (v.real_ne ha).ord_eq⟩
  D := z.D
  d := h.der
  x := z.X
  u := z.p
  a := radial z
  b := angular z
  s := second z
  z := z.r

/-- Divide the j-th derivative by r^i W^(n+j) before taking its residue.
The same estimate works for every j because Grade.diff preserves i. -/
theorem jets (d : Grade z n i f) (j : ℕ) :
    v.Bound (z.D^[j] f) (i*v.ord r+(n+j:ℕ)*v.ord W) := by
  apply h.bound
  induction j with
  | zero => exact d
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.diff h.toCorrect

theorem leading (d : Grade z n 0 f) : ∃ a, Spin.Motion h.series W 1 n f a := by
  obtain ⟨_,ha⟩ := Spin.Lead.exists_of (w := h.series) (n := n) (f := f) one_ne_zero h.ne
    (fun j => by simpa only [show h.series.o 1 = 0 from v.ho.one,Nat.cast_zero,zero_mul]
      using! h.jets d j)
  exact ⟨_,ha.motion⟩

theorem normal (d : Grade z n 1 f) : ∃ a, Spin.Motion h.series W r n f a := by
  obtain ⟨_,ha⟩ := Spin.Lead.exists_of (w := h.series) (n := n) (f := f) h.nr h.ne
    (fun j => by simpa only [Nat.cast_one,one_mul] using! h.jets d j)
  exact ⟨_,ha.motion⟩

private theorem drop {s : F} (ns : s ≠ 0) (lo : v.ord s < i*v.ord r)
    (d : Grade z n i f) : Spin.Motion h.series W s n f 0 := by
  refine ⟨0,?_,map_zero _⟩
  intro j
  rw [PowerSeries.iterate_derivative_zero,map_zero]
  apply Spin.Value.small
  have e := (h.jets d j).div ((v.exact_ord ns).mul ((v.exact_ord h.ne).pow (n+j)))
  exact ⟨_,by linarith,e⟩

theorem drop₀ (d : Grade z n 1 f) : Spin.Motion h.series W 1 n f 0 :=
  h.drop one_ne_zero (by rw [v.ho.one,Nat.cast_one,one_mul]; exact h.pos) d

theorem drop₁ (d : Grade z n 2 f) : Spin.Motion h.series W r n f 0 :=
  h.drop h.nr (by norm_num; linarith [h.pos]) d

end Frame
end
end QS.RankTransverse.V.Fast.Projective.SmallConic
