module

public import QS.Proofs.ZeroJoinFixedErrors
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The transverse estimate by the maximum principle. Subtract a linear function
of signed flux from a real projection of a mode. At any positive maximum the
direction back to the join lies in the positive tangent cone. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale

variable {k : Branch}

open Set Filter Topology Metric
open scoped ContDiff

variable {b : Scale k}

theorem choose_pick {P : ℝ → E3 → Prop} (h : ∀ᶠ ε in b.filt, ∃ z ∈ b.D ε, P ε z) :
    ∃ p : b.Pick, ∀ᶠ ε in b.filt, P ε (p.x ε) := by
  choose! x hx using (show ∀ ε, (∃ z ∈ b.D ε, P ε z) → ∃ z, z ∈ b.D ε ∧ P ε z from
    fun _ he => he)
  exact ⟨⟨x, h.mono fun ε he => (hx ε he).1⟩, h.mono fun ε he => (hx ε he).2⟩

theorem all_picks {P : ℝ → E3 → Prop} (h : ∀ p : b.Pick, ∀ᶠ ε in b.filt, P ε (p.x ε)) :
    ∀ᶠ ε in b.filt, ∀ z ∈ b.D ε, P ε z := by
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  obtain ⟨p,hp⟩ := choose_pick (b := b) (P := fun ε z => ¬ P ε z)
    (he.mono fun ε he => by push Not at he; exact he)
  exact (Ultrafilter.eventually_not.mp hp) (h p)

noncomputable def height (b : Scale k) (z : E3) := b.τ * (b.f.ψ z - b.c)

theorem height_mem {ε : ℝ} {z : E3} (hz : z ∈ b.D ε) : b.height z ∈ Icc 0 ε := by
  rw [b.slab] at hz
  exact hz.2

private theorem back {ε : ℝ} {z : E3} (hz : z ∈ b.D ε) (hc : z ∈ interior b.C)
    (hh : 0 < b.height z) : (-b.τ) • b.f.X z ∈ posTangentConeAt (b.D ε) z := by
  let v := (-b.τ) • b.f.X z
  let y := fun t : ℝ => z + t • v
  have h0 : y 0 = z := by simp [y]
  have hd : HasDerivAt y v 0 := by simpa [y] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hy := (b.reg.diff b.reg.smooth (b.sub ε hz)).hasFDerivAt
  rw [← h0] at hy
  have hh' : HasDerivAt (fun t => b.height (y t)) (-1) 0 := by
    have ht := (((hy.comp_hasDerivAt 0 hd).sub_const b.c).const_mul b.τ)
    change HasDerivAt (fun t => b.height (y t)) (b.τ * fderiv ℝ b.f.ψ (y 0) v) 0 at ht
    rw [h0, show v = (-b.τ) • b.f.X z from rfl, map_smul, smul_eq_mul, b.reg.X_flux (b.sub ε hz)] at ht
    rcases b.side with ht' | ht' <;> simpa only [ht', neg_neg, one_mul, mul_one] using ht
  have hyc := hd.continuousAt.tendsto
  rw [h0] at hyc
  have hpos := hh'.continuousAt.tendsto
  rw [h0] at hpos
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    (hyc.mono_left nhdsWithin_le_nhds).eventually (mem_interior_iff_mem_nhds.mp hc),
    (hpos.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hh),
    hh'.tendsto_slope_zero_right.eventually (gt_mem_nhds (neg_one_lt_zero (R := ℝ)))]
    with t (ht : 0 < t) h₁ h₂ h₃
  rw [zero_add, h0, smul_eq_mul] at h₃
  rw [b.slab]
  refine ⟨h₁, le_of_lt h₂, le_trans ?_ (height_mem hz).2⟩
  exact sub_nonpos.mp <| le_of_lt <|
    neg_of_mul_neg_right h₃ (inv_nonneg.mpr ht.le)

theorem barrier {ε L : ℝ} (hc : b.D ε ⊆ interior b.C) {g : E3 → ℝ}
    (hs : ContDiffOn ℝ ∞ g b.U) (hg : ∀ z ∈ b.D ε, b.height z = 0 → g z = 0)
    (hb : ∀ z ∈ b.D ε, |dir b.f.X g z| < L) (hL : 0 < L) (x : E3) (hx : x ∈ b.D ε) :
    g x ≤ L * ε := by
  let r := fun z => g z - L * b.height z
  have hd : ContDiffOn ℝ ∞ b.height b.U :=
    contDiffOn_const.mul (b.reg.smooth.sub contDiffOn_const)
  have hr : ContDiffOn ℝ ∞ r b.U := hs.sub (contDiffOn_const.mul hd)
  obtain ⟨z,hz,hm⟩ := (b.compact ε).exists_isMaxOn ⟨x,hx⟩ (hr.continuousOn.mono (b.sub ε))
  have h₀ := height_mem hz
  rcases h₀.1.eq_or_lt with he | he
  · have h := hm hx
    change g x - L * b.height x ≤ g z - L * b.height z at h
    rw [hg z hz he.symm, ← he, mul_zero, sub_zero] at h
    exact (sub_nonpos.mp h).trans (mul_le_mul_of_nonneg_left (height_mem hx).2 hL.le)
  have hz' := b.sub ε hz
  have he' := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (b.reg.diff hr hz').hasFDerivAt.hasFDerivWithinAt (back hz (hc hz) he)
  have hh := ((b.reg.diff b.reg.smooth hz').hasFDerivAt.sub_const b.c).const_mul b.τ
  have hg' := (b.reg.diff hs hz').hasFDerivAt.sub (hh.const_mul L)
  change fderiv ℝ (g - fun y => L * (b.τ * (b.f.ψ y - b.c))) z _ ≤ 0 at he'
  rw [hg'.fderiv, map_smul, smul_eq_mul, sub_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, b.reg.X_flux hz'] at he'
  have hv := abs_lt.mp (hb z hz)
  unfold dir at hv
  exfalso
  rcases b.side with hτ | hτ <;> rw [hτ] at he' <;> linarith

namespace Pick

variable (p : b.Pick)

include p in
theorem maximize {r : ℝ → E3 → ℝ} (hr : ∀ ε, ContinuousOn (r ε) b.U) :
    ∃ q : b.Pick, ∀ᶠ ε in b.filt, IsMaxOn (r ε) (b.D ε) (q.x ε) := by
  refine choose_pick ?_
  filter_upwards [p.mem] with ε hx
  exact (b.compact ε).exists_isMaxOn ⟨_,hx⟩ ((hr ε).mono (b.sub ε))

theorem transverse {g : E3 → ℝ} {c : ℂ} (hg : p.Seen g c)
    (hX : ∀ q : b.Pick, ∃ a, q.Seen (along b.f.X g) a)
    (hz : ∀ z ∈ b.C, b.f.ψ z = b.c → g z = 0) : c = 0 := by
  let κ := InnerProductSpace.toDual ℝ ℂ c
  let u := fun ε => κ ∘ b.m g ε
  have hs : ∀ ε, ContDiffOn ℝ ∞ (u ε) b.U :=
    fun ε => κ.contDiff.comp_contDiffOn (b.smooth_m hg.smooth ε)
  have hd : ∀ ε, ContinuousOn (fun z => |dir b.f.X (u ε) z|) b.U :=
    fun ε => (b.reg.smooth_along b.reg.smooth_X (hs ε)).continuousOn.abs
  obtain ⟨q,hq⟩ := p.maximize hd
  obtain ⟨a,ha⟩ := hX q
  have ht : Tendsto (fun ε => |dir b.f.X (u ε) (q.x ε)|) b.filt (𝓝 |κ a|) := by
    refine ((κ.continuous.continuousAt.tendsto.comp (ha.Xdir hg.smooth)).abs).congr' ?_
    filter_upwards [q.loc] with ε he
    unfold dir u
    rw [(κ.hasFDerivAt.comp _ (b.reg.diff (b.smooth_m hg.smooth ε) he).hasFDerivAt).fderiv]
    rfl
  let L := |κ a| + 1
  have hL : 0 < L := by unfold L; positivity
  have hlim : Tendsto (fun ε => u ε (p.x ε)) b.filt (𝓝 (κ c)) :=
    (κ.continuous.tendsto c).comp hg.lim
  have ht' : Tendsto (fun ε => L * ε) b.filt (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := L)).mul b.tends
  have hle : κ c ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim ht'
    filter_upwards [p.mem, b.shrink.filter_mono b.small, hq,
      ht.eventually (gt_mem_nhds (show |κ a| < L by unfold L; linarith))]
      with ε hx hc hm hb
    refine barrier hc (hs ε) ?_ (fun z hz => lt_of_le_of_lt (hm hz) hb) hL _ hx
    intro z hz' he
    have hψ : b.f.ψ z = b.c := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (by rcases b.side with h | h <;> simp [h]))
    have hzero : ∀ φ, g (rotatePoint b.f.o b.f.e φ z) = 0 :=
      fun φ => hz _ (b.data.slabs.subset ε (b.inv ε z hz' φ))
        ((b.reg.invariant z φ).trans hψ)
    simp [u, m, coeff, mode, hzero, fourierCoeffOn_eq_integral]
  rw [show κ c = inner ℝ c c from rfl, real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg c])

end Pick
end QS.Meridian.Fixed.Scale
