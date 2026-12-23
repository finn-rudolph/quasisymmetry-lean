module

public import QS.Proofs.CoreZeroArcs
public import QS.Proofs.CoreZeroLine
import QS.Proofs.NonzeroJoinGeometry
import QS.Proofs.CircleTubeResonant
import QS.Proofs.NonzeroJoinLines
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The lifted arc is transverse to B, and its magnetic trajectories meet all the angular orbits
of each torus. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology CoreVariation

noncomputable section

def sheet (b : Background) (D : Set ℝ) (c : ℝ → E3) : Set E3 :=
  {x | ∃ v ∈ D, ∃ u, x = b.Φ u (c v)}

variable {b : Background} {W : Set E3} {t : ℝ} {D : Set ℝ} {c : ℝ → E3}

theorem Arc.punctured (h : b.Arc W t D c) (hw : b.Ready W) {v : ℝ} (hv : v ∈ D) :
    c v ∈ b.U \ b.Γ :=
  ⟨(hw.within (h.range v hv).1).1, (h.range v hv).2⟩

theorem Arc.lift (h : b.Arc W t D c) (hw : b.Ready W) {v : ℝ} (hv : v ∈ D) (u : ℝ) :
    b.Φ u (c v) ∈ leaf (b.U \ b.Γ) b.s v := by
  have ha := b.core.extended.regular
  have hx := h.punctured hw hv
  exact ⟨ha.action.image_eq u ▸ mem_image_of_mem _ hx,
    (ha.label_invariant _ hx u).trans (h.section_eq _ hv)⟩

theorem Arc.inside (h : b.Arc W t D c) (hw : b.Ready W) (hn : b.NoShell t) :
    b.sheet D c ⊆ b.region := by
  rintro _ ⟨v, hv, u, rfl⟩
  have hx := h.lift hw hv u
  refine ⟨hx.1.1, ?_⟩
  change 0 < angularPairing b.B b.K _
  rw [b.core.extended.regular.pairing _ hx.1, hx.2]
  exact hn.positive v (h.band.1 hv).1 (h.band.1 hv).2

theorem Arc.transversal (h : b.Arc W t D c) (hw : b.Ready W) :
    Transversal (b.sheet D c) b.B := by
  rintro E _ _ f hf _ ⟨v, hv, u, rfl⟩ df db
  let x := b.Φ u (c v)
  have a := b.core.extended.regular
  have l := b.fill.label
  have hx : x ∈ leaf (b.U \ b.Γ) b.s v := h.lift hw hv u
  have hc := h.punctured hw hv
  have dk : fderiv ℝ f x (b.K x) = 0 := by
    have hh := df.hasFDerivAt.comp_hasDerivAt u (a.action.velocity _ hc u)
    have he : (f ∘ (fun w => b.Φ w (c v))) =ᶠ[𝓝 u] fun _ => 0 :=
      Eventually.of_forall fun w => hf _ ⟨v, hv, w, rfl⟩
    exact hh.unique ((hasDerivAt_const u (0 : E)).congr_of_eventuallyEq he)
  let g := fun y => b.Φ u (c y)
  have dc := (h.regular.contDiffAt (h.band.2.1.mem_nhds hv)).differentiableAt (by simp)
  have dφ := dif l.isOpen (NonzeroJoin.contDiffOn_flow_slice a.action u) hc
  have dg : DifferentiableAt ℝ g v := dφ.comp _ dc
  let Z := deriv g v
  have dz : fderiv ℝ f x Z = 0 := by
    have he : f ∘ g =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [h.band.2.1.mem_nhds hv] with y hy
      exact hf _ ⟨y, hy, u, rfl⟩
    exact (df.hasFDerivAt.comp_hasDerivAt v dg.hasDerivAt).unique
      ((hasDerivAt_const v (0 : E)).congr_of_eventuallyEq he)
  have ds : fderiv ℝ b.s x Z = 1 := by
    have he : b.s ∘ g =ᶠ[𝓝 v] id := by
      filter_upwards [h.band.2.1.mem_nhds hv] with y hy
      exact (h.lift hw hy u).2
    exact ((dif l.isOpen l.smooth hx.1).hasFDerivAt.comp_hasDerivAt v dg.hasDerivAt).unique
      ((hasDerivAt_id v).congr_of_eventuallyEq he)
  have hn := l.regular _ hx.1
  have hk := a.tangent _ hx.1
  rw [fderiv_eq_inner_gradient, real_inner_comm] at hk
  have non : inner ℝ (gradient b.s x) (cross (b.B x) (b.K x)) ≠ 0 := by
    rw [← a.primitive.gradient_eq _ hx.1, a.speed _ hx.1, hx.2,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (h.speed _ hv) (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  apply ContinuousLinearMap.ext
  intro y
  let z := y - (fderiv ℝ b.s x y) • Z
  have hz : inner ℝ z (gradient b.s x) = 0 := by
    rw [real_inner_comm, ← fderiv_eq_inner_gradient]
    simp [z, ds]
  have e := congrArg (fderiv ℝ f x) (NonzeroJoin.tangent_combination hn
    (l.tangent _ hx.1) hk hz)
  change fderiv ℝ f x (b.B x) = 0 at db
  simp only [map_smul, map_sub, db, dk, smul_zero, sub_zero] at e
  have eq := (smul_eq_zero.mp e).resolve_left non
  simpa only [z, map_sub, map_smul, dz, smul_zero, sub_zero, zero_apply] using eq


theorem propagate (ha : MagneticTimeAnalytic) (hw : b.Ready W)
    (hn : b.NoShell t) : b.Propagates W t := by
  intro D c h o e fixed v hv y hy
  have a := b.core.extended.regular
  have band := b.fill.regularBand
  have eq := band.equilibrium
  have mhd : IsScalarMHD (b.U \ b.Γ) b.B b.p :=
    ⟨eq.isOpen, eq.field_smooth, eq.pressure_smooth, eq.solenoidal, eq.balance⟩
  have inc := h.inside hw hn
  have contact : ∀ x ∈ b.sheet D c, b.K x = rotationField o e x ∧
      fderiv ℝ b.K x = fderiv ℝ (rotationField o e) x := by
    rintro _ ⟨q, hq, u, rfl⟩
    exact fixed.2 _ hq u
  have van := van_of_contact hw.setting inc (h.transversal hw) contact
  obtain ⟨J, g, τ, u, hg, h0, ht, gy, gu⟩ := NonzeroJoin.lines_meet_orbits
    band b.fill.angular a (h.band.1 hv).1 (h.speed v hv) hy ⟨h.punctured hw hv, h.section_eq v hv⟩
  have mem : ∀ w, b.Φ w (g τ) ∈ b.sheet D c := by
    intro w
    rw [gu, ← a.action.add _ (h.punctured hw hv)]
    exact ⟨v, hv, _, rfl⟩
  have jet := rotate_coeff a.action eq.isOpen eq.field_smooth fixed.1 (hg.interior ht)
    (fun w => (contact _ (mem w)).1)
    (fun n w => (van_mismatch hw.setting inc van n 0).value _ (mem w))
  refine NonzeroJoin.generator_eq_of_flow a.action fixed.1 hy.1 fun w => ?_
  have he := propagate_data ha mhd (image_trajectory mhd hg a.action a.field_invariant w) hg ht
    (fun n => jet n w) 0 h0
  rw [gy] at he
  exact he

end

end QS.CoreZero.Background
