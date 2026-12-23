module

public import QS.Proofs.ZeroJoinFixedSelect
public import QS.Proofs.ZeroJoinFixedCommute
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A normalized function tending to zero has zero limiting T derivative
when that derivative is determined by the point and the six limits.
Localize by a squared-distance penalty in position and w = Xa. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale.Pick

open Filter Topology
open scoped ContDiff

variable {b : Scale .zero} (p q : b.Pick)

private noncomputable def cost (ε : ℝ) (z : E3) :=
  ‖z - p.point‖ ^ 2 + ‖b.m b.w ε z - p.wv‖ ^ 2

theorem av_zero : p.av = 0 :=
  p.transverse p.a (fun q => ⟨_,q.w⟩) (fun _ hz he => base_zero b.data.unknowns.a hz he)

theorem dv_zero : p.dv = 0 :=
  p.transverse p.d (fun q => ⟨_,q.Xd⟩) (fun _ hz he => base_zero b.data.unknowns.d hz he)

/-- The three limiting values agree after critical point selection. -/
structure Matches (q : b.Pick) : Prop where
  u : q.uv = p.uv
  h : q.hv = p.hv
  W : q.Wv = p.Wv

/-- The three quantities transported together at zero pairing. -/
noncomputable def triple (b : Scale .zero) : Marker b (ℂ × ℂ × ℂ) where
  value := fun ε z => (b.m (b.f.u b.v) ε z, b.m b.H ε z, b.m b.W ε z)
  lim := fun p => (p.uv, p.hv, p.Wv)
  smooth := fun ε => (b.smooth_m b.data.unknowns.u.smooth ε).prodMk
    ((b.smooth_m b.data.smooth_H ε).prodMk
      (b.smooth_m (g := b.W) b.data.unknowns.weighted.smooth ε))
  tends := fun p => p.u.lim.prodMk_nhds (p.h.lim.prodMk_nhds p.weighted.lim)
  still := by
    intro q
    have hu := (q.T_u q.av_zero).Tdir q.u.smooth
    have hh := q.T_h.Tdir q.h.smooth
    have hw := (q.T_W q.av_zero q.dv_zero).Tdir q.weighted.smooth
    refine (hu.prodMk_nhds (hh.prodMk_nhds hw)).congr' ?_
    filter_upwards [q.loc] with ε hε
    have du := b.reg.diff (b.smooth_m q.u.smooth ε) hε
    have dh := b.reg.diff (b.smooth_m q.h.smooth ε) hε
    have dw := b.reg.diff (b.smooth_m (g := b.W) q.weighted.smooth ε) hε
    unfold dir
    rw [(du.hasFDerivAt.prodMk (dh.hasFDerivAt.prodMk dw.hasFDerivAt)).fderiv]
    rfl

theorem critical_triple {r : ℝ → E3 → ℝ} (hr : ∀ ε, ContDiffOn ℝ ∞ (r ε) b.U) :
    ∃ q : b.Pick, p.Matches q ∧ ∀ᶠ ε in b.filt,
      r ε (p.x ε) ≤ r ε (q.x ε) ∧ dir b.f.T (r ε) (q.x ε) = 0 := by
  obtain ⟨q, -, he, hm⟩ := p.critical (triple b) hr
  simp only [triple, Prod.mk.injEq] at he
  exact ⟨q, ⟨he.1,he.2.1,he.2.2⟩, hm⟩

private theorem smooth_cost (ε : ℝ) : ContDiffOn ℝ ∞ (p.cost ε) b.U :=
  ((contDiffOn_id.sub contDiffOn_const).norm_sq ℝ).add
    (((b.smooth_m (g := b.w) p.w.smooth ε).sub contDiffOn_const).norm_sq ℝ)

private theorem lim_cost :
    Tendsto (fun ε => p.cost ε (q.x ε)) b.filt (𝓝 (‖q.point - p.point‖ ^ 2 +
        ‖q.wv - p.wv‖ ^ 2)) :=
  ((q.point_spec.2.sub tendsto_const_nhds).norm.pow 2).add
    ((q.w.lim.sub tendsto_const_nhds).norm.pow 2)

private theorem dcost (ε : ℝ) {y : E3} (hy : y ∈ b.U) :
    dir b.f.T (p.cost ε) y =
      2 * inner ℝ (y - p.point) (b.f.T y) +
      2 * inner ℝ (b.m b.w ε y - p.wv) (dir b.f.T (b.m b.w ε) y) := by
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const p.point).norm_sq
  have h₂ := ((b.reg.diff (b.smooth_m (g := b.w) p.w.smooth ε) hy).hasFDerivAt.sub_const p.wv).norm_sq
  have h : HasFDerivAt (p.cost ε) _ y := h₁.add h₂
  rw [dir, h.fderiv]
  simp only [dir, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, two_smul ℕ, two_mul]

private theorem lim_dcost (hx : q.point = p.point) (hw : q.wv = p.wv) :
    Tendsto (fun ε => dir b.f.T (p.cost ε) (q.x ε)) b.filt (𝓝 0) := by
  have hy : Tendsto (fun ε => q.x ε - p.point) b.filt (𝓝 0) := by
    simpa [hx] using q.point_spec.2.sub (tendsto_const_nhds (x := p.point))
  have hz : Tendsto (fun ε => b.m b.w ε (q.x ε) - p.wv) b.filt (𝓝 0) := by
    have ht : Tendsto (fun ε => b.m b.w ε (q.x ε)) b.filt (𝓝 q.wv) := q.w.lim
    simpa [hw] using ht.sub (tendsto_const_nhds (x := p.wv))
  have ht := (q.T_w q.av_zero q.dv_zero).Tdir (g := b.w) q.w.smooth
  have hl := ((hy.inner (𝕜 := ℝ) (q.eval b.reg.smooth_T.continuousOn)).const_mul 2).add
    ((hz.inner (𝕜 := ℝ) ht).const_mul 2)
  simp only [inner_zero_left, mul_zero, add_zero] at hl
  exact hl.congr' (q.loc.mono fun ε h => (p.dcost ε h).symm)

theorem localize {g : E3 → ℝ} {d : b.Pick → ℂ}
    (h₀ : ∀ q : b.Pick, q.Seen g 0)
    (h₁ : ∀ q : b.Pick, q.Seen (along b.f.T g) (d q))
    (hd : ∀ q : b.Pick, p.Matches q → q.point = p.point → q.wv = p.wv → d q = d p) :
    d p = 0 := by
  let κ := InnerProductSpace.toDual ℝ ℂ (d p)
  let r := fun ε z => κ (b.m g ε z) - p.cost ε z
  have hs := (h₀ p).smooth
  have hr : ∀ ε, ContDiffOn ℝ ∞ (r ε) b.U := fun ε =>
    (κ.contDiff.comp_contDiffOn (b.smooth_m hs ε)).sub (p.smooth_cost ε)
  obtain ⟨y,he,hy⟩ := p.critical_triple hr
  have ht (z : b.Pick) : Tendsto (fun ε => r ε (z.x ε)) b.filt
      (𝓝 (κ 0 - (‖z.point - p.point‖^2 + ‖z.wv - p.wv‖^2))) :=
    ((κ.continuous.tendsto 0).comp (h₀ z).lim).sub (p.lim_cost z)
  have hle := le_of_tendsto_of_tendsto (ht p) (ht y) (hy.mono fun _ h => h.1)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_zero] at hle
  have hx : y.point = p.point := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖y.wv - p.wv‖, norm_nonneg (y.point - p.point)]))
  have hw : y.wv = p.wv := sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖y.point - p.point‖, norm_nonneg (y.wv - p.wv)]))
  have hlim := ((κ.continuous.tendsto _).comp ((h₁ y).Tdir hs)).sub (p.lim_dcost y hx hw)
  have heq : κ (d y) - 0 = 0 := by
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hy,y.loc] with ε hε hz
    have hder := (κ.hasFDerivAt.comp _ (b.reg.diff (b.smooth_m hs ε) hz).hasFDerivAt).sub
      (b.reg.diff (p.smooth_cost ε) hz).hasFDerivAt
    have hder' : HasFDerivAt (r ε) _ (y.x ε) := hder
    have h := hε.2
    rw [dir, hder'.fderiv] at h
    exact h.symm
  rw [sub_zero, hd _ he hx hw, show κ (d p) = inner ℝ (d p) (d p) from rfl,
    real_inner_self_eq_norm_sq] at heq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq)

end QS.Meridian.Fixed.Scale.Pick
