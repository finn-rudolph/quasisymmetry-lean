module

public import QS.Proofs.CoreZeroGainLimit
public import QS.Proofs.CoreZeroGainMeanDefect
public import QS.Proofs.CoreZeroGainScales
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.AngularDefectFlow
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The qualitative starting estimate M₄ = o(M₁₄).
The reciprocal scale is used only on a contradicting subsequence
where the denominator is strictly positive. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter Topology Asymptotics CoreVariation Background Cylinder Metric
open scoped ContDiff

noncomputable section

variable (r : Run)

def cylinder : Patch := ⟨r.b,r.W,r.hw⟩

def travel (φ : ℕ → ℕ) {x : E3} (hx : x ∈ r.b.Γ)
    (l : Tendsto (r.z ∘ φ) atTop (𝓝 x)) : r.cylinder.Travel :=
  ⟨x,hx,r.z ∘ φ,l,fun i => (r.mass 14 (φ i))⁻¹⟩

theorem extract {P : ℕ → Prop} (bad : ∃ᶠ i in atTop, P i) :
    ∃ x ∈ r.b.Γ, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (r.z ∘ φ) atTop (𝓝 x) ∧ ∀ i, P (φ i) := by
  have close (n) : ∀ᶠ i in atTop, r.z i ∈ thickening (margin n) r.b.Γ := by
    filter_upwards [r.frame.hc.close _ isOpen_thickening
      (self_subset_thickening (margin_pos n) _)] with i hi
    change r.sample i 0 ∈ _ at hi
    rwa [r.at_zero] at hi
  choose p hp using fun n => (bad.and_eventually ((close n).and (eventually_ge_atTop n))).exists
  choose y hy hd using fun n => mem_thickening_iff.mp (hp n).2.1
  obtain ⟨x,hx,φ,up,l⟩ := (PrimitiveRank.isCompact_core r.b.fill).tendsto_subseq hy
  have t : Tendsto p atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => (hp n).2.2) tendsto_id
  refine ⟨x,hx,p ∘ φ,t.comp up.tendsto_atTop,?_,fun i => (hp _).1⟩
  apply l.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ (margin_zero.comp up.tendsto_atTop)
  exact fun n => by simpa [dist_comm] using (hd (φ n)).le

theorem fitted {φ : ℕ → ℕ} (t : Tendsto φ atTop atTop) {x : E3} (hx : x ∈ r.b.Γ)
    (l : Tendsto (r.z ∘ φ) atTop (𝓝 x)) (p : ∀ i, 0 < r.mass 14 (φ i)) :
    (r.travel φ hx l).Fitted 13 := by
  let a := r.travel φ hx l
  let c := r.cylinder
  intro j
  refine ⟨c.scoord c.sdelta j,?_⟩
  intro m hm
  obtain ⟨C,_,h⟩ := r.recover (m := 14) (n := m.length) (by omega)
  change Cylinder.Bound (a.value (cartList m (fun p => delta c.b p j)))
  apply IsBigO.of_bound C
  apply whole_period.mpr
  filter_upwards [t.eventually h,whole_period.mp a.track.mem] with i hi hu v hv
  let z := r.z (φ i)
  let y := r.sample (φ i) v
  let f := r.b.K - fit r.b.K z
  have s : ContDiffOn ℝ ∞ f r.b.U :=
    r.b.core.extended.action.generator_smooth.sub (contDiff_rot _ _).contDiffOn
  have e := partial_iterated r.b.fill.equilibrium.isOpen s m.get j (r.frame.sub (r.point (φ i) hv))
  rw [List.ofFn_get] at e
  rw [Patch.Travel.value,c.frozen_carts (c.scoord c.sdelta j) _ (hu v hv)]
  change ‖(r.mass 14 (φ i))⁻¹ * pds m (comp f j) y‖ ≤ C * ‖(1:ℝ)‖
  rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos (p i),inv_mul_le_iff₀ (p i),norm_one,mul_one,
    mul_comm _ C,e]
  rw [← Real.norm_eq_abs]
  apply le_trans (PiLp.norm_apply_le _ _)
  refine le_trans ?_ (hi v)
  simpa using (iteratedFDeriv ℝ m.length f y).le_opNorm
    (fun k => EuclideanSpace.single (m.get k) 1)

theorem seed_of (d : ∀ a : r.cylinder.Travel, a.Fitted 13 → a.Defect 11) : r.Seed := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε he
  by_contra e
  obtain ⟨x,hx,φ,t,l,h⟩ := r.extract (not_eventually.mp e)
  have bad (i) : ε * r.mass 14 (φ i) < r.mass 4 (φ i) := by
    have v := lt_of_not_ge (h i)
    rwa [Real.norm_of_nonneg (r.positive _ _), Real.norm_of_nonneg (r.positive _ _)] at v
  have p (i) : 0 < r.mass 14 (φ i) :=
    ((mul_nonneg he.le (r.positive _ _)).trans_lt (bad i)).trans_le (r.mono 4 14 (by decide) _)
  let a := r.travel φ hx l
  have b := r.fitted t hx l p
  obtain ⟨i,hi⟩ := ((a.scale_limit b (d a b)).eventually (gt_mem_nhds he)).exists
  change |(r.mass 14 (φ i))⁻¹| * r.mass 4 (φ i) < ε at hi
  rw [abs_inv,abs_of_pos (p i),inv_mul_lt_iff₀ (p i),mul_comm] at hi
  exact (bad i).not_ge hi.le

theorem seed : r.Seed := r.seed_of fun a h => a.relative h

end
end QS.CoreZero.Orbit.Run
