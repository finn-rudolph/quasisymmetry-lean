module

public import QS.Proofs.FlatFrontierFixedRemainder
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Commuting the error estimates with words of chart derivatives.
A physical error may be replaced by a function that agrees locally at
the selected levels. No uniformity of the sizes of those neighborhoods
is required. -/

public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

variable {f g : Field} {ε L : ℝ} {P R T : Budget}

theorem jet_local (w : List Bool) {y : Plane} (he : f =ᶠ[𝓝 y] g) :
    jet w f =ᶠ[𝓝 y] jet w g := by
  induction w generalizing f g with
  | nil => exact he
  | cons b w ih =>
    cases b
    · refine ih (f := chartX f) (g := chartX g) ?_
      filter_upwards [eventually_eventually_nhds.mpr he] with z hz
      change f =ᶠ[𝓝 z] g at hz
      have ht : Tendsto (fun u : ℝ => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
        continuousAt_id.prodMk_nhds continuousAt_const
      exact (hz.comp_tendsto ht).deriv_eq
    · refine ih (f := dm f) (g := dm g) ?_
      filter_upwards [eventually_eventually_nhds.mpr he] with z hz
      change f =ᶠ[𝓝 z] g at hz
      have ht : Tendsto (fun u : ℝ => (z.1,u)) (𝓝 z.2) (𝓝 z) :=
        continuousAt_const.prodMk_nhds continuousAt_id
      exact (hz.comp_tendsto ht).deriv_eq

theorem Error.local_replace (hf : Error P f)
    (he : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → ∀ m : ℝ, g =ᶠ[𝓝 (ψ,m)] f) : Error P g := by
  intro w
  exact (hf w).congr (he.mono fun _ h _ hK m => (jet_local w (h _ hK m)).self_of_nhds)

theorem jet_add (hε : 0 < ε) (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) (w : List Bool) :
    Near (jet w (f+g)) (jet w f + jet w g) := by
  induction w generalizing f g with
  | nil => exact Eventually.of_forall fun _ _ => rfl
  | cons b w ih =>
    cases b
    · exact ((xd.add hε hf hg).jet_eq w).trans
        (ih (xd.regular hε hf) (xd.regular hε hg))
    · exact ((md.add hε hf hg).jet_eq w).trans
        (ih (md.regular hε hf) (md.regular hε hg))

theorem jet_smooth (hε : 0 < ε) (hf : SmoothPeriod ε L f) (w : List Bool) :
    SmoothPeriod ε L (jet w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons b w ih =>
    cases b
    · exact ih (xd.regular hε hf)
    · exact ih (md.regular hε hf)

theorem Error.product (hε : 0 < ε) (rf : SmoothPeriod ε L f) (rg : SmoothPeriod ε L g)
    (hf : Error P f) (hg : Error R g)
    (mul : ∀ {a b : Field}, Est P a → Est R b → Est T (a*b)) : Error T (f*g) := by
  intro w
  induction w generalizing f g with
  | nil => exact mul hf.val hg.val
  | cons b w ih =>
    have step {D : Field → Field} {v : Plane} (hd : Direction D v)
        (h₁ : Error P (D f)) (h₂ : Error R (D g)) :
        Est T (jet w (D (f*g))) := by
      have r₁ := hd.regular hε rf
      have r₂ := hd.regular hε rg
      have HH := (ih rf r₂ hf h₂).add (ih r₁ rg h₁ hg)
      exact HH.replace (((hd.mul hε rf rg).jet_eq w).trans
        (jet_add hε (rf.mul r₂) (r₁.mul rg) w))
    cases b
    · exact step xd hf.partialX hg.partialX
    · exact step md hf.partialM hg.partialM

theorem Error.scale (hε : 0 < ε) (hL : 0 < L)
    (rf : SmoothPeriod ε L f) (rg : SmoothPeriod ε L g) (hg : Error R g) :
    Error R (f*g) := by
  let B : Budget := fun _ K => K = 1
  have hf : Error B f := by
    intro w
    obtain ⟨C,hC,H⟩ := (jet_smooth hε rf w).bound hL
    refine ⟨C,hC,?_⟩
    filter_upwards [Ioc_mem_nhdsGT hε] with ψ hψ
    rintro K rfl m
    rw [mul_one]
    exact H ψ ⟨hψ.1.le,hψ.2⟩ m
  refine Error.product hε rf rg hf hg ?_
  rintro a b ⟨C,hC,H⟩ hb
  refine hb.scale ⟨C,hC,?_⟩
  filter_upwards [H] with ψ hψ
  simpa only [mul_one] using hψ 1 rfl

end QS.FlatFixed
