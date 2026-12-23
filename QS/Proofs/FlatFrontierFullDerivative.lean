module

public import QS.Proofs.FlatFrontierFull
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Differentiate the three exact equations in flux, keeping the large phase derivative on the
left. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip
open scoped ContDiff

abbrev Xder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E)
    (y : Plane) (v : E) := HasDerivAt (fun z => f (z,y.2)) v y.1

theorem xder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Plane → E}
    {y : Plane} (h : ContDiffAt ℝ ∞ f y) : Xder f y (chartX f y) :=
  ((smooth_level h).differentiableAt (by simp)).hasDerivAt

theorem xder_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {a : Plane → Vec →L[ℂ] E} {u : Plane → Vec} {y : Plane}
    (ha : ContDiffAt ℝ ∞ a y) (hu : ContDiffAt ℝ ∞ u y) :
    Xder (fun z => a z (u z)) y (chartX a y (u y) + a y (chartX u y)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ Vec E ℝ ℝ).hasFDerivAt.comp_hasDerivAt y.1
    (xder ha)).clm_apply (xder hu)

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ Icc 0 ε) {S : Plane → ℝ}

include hv hG hy

theorem xder_P {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {u : Plane → E} (hu : SmoothPeriod ε d.L u) (n : ℤ) :
    Xder (stepP d n u) y (dm (chartX u) y - paramM d n y • chartX u y -
      (Complex.I * ((-(n:ℝ) * chartX (twist d) y : ℝ) : ℂ)) • u y) := by
  have ht := xder ((twist_period hv hG.width hG.le_width).smooth _ hy)
  have hc : Xder (paramM d n) y (Complex.I * ((-(n:ℝ) * chartX (twist d) y : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y.1 (ht.const_mul (-(n:ℝ)))).const_mul _
  have hm := xder ((hu.lift.partialM hG.width).smooth _ hy)
  rw [mixed (hu.smooth _ hy)] at hm
  rw [sub_sub]
  exact hm.sub (hc.smul (xder (hu.smooth _ hy)))

variable {W : Full} (hw : Smooth W ε d.L)

include hn hw

theorem xder_fast :
    let f := orbit d G S n y.1
    let A := fun z => W.A (freq n,z)
    Xder (W.fast d G n) y (f.dV y.2 - modeRoot n • (chartX A y (f.U y.2) + A y (f.V y.2))) := by
  have hu := U_period hv hG n
  exact (xder_P hv hG hy hu n).sub ((xder_apply (hw.A.slice (freq_disk hn) hy)
    (hu.smooth _ hy)).const_smul (modeRoot n))

theorem xder_slow :
    let f := orbit d G S n y.1
    let b := fun z => W.b (freq n,z)
    let p := fun z => W.p (freq n,z)
    Xder (W.slowEq d G n) y (f.dR y.2 -
      (chartX b y (f.U y.2) + b y (f.V y.2) + (chartX p y * f.W y.2 + p y * f.R y.2))) := by
  have hu := U_period hv hG n
  have hs := W_period hv hG n hn
  exact (xder_P hv hG hy hs n).sub ((xder_apply (hw.b.slice (freq_disk hn) hy)
    (hu.smooth _ hy)).add ((xder (hw.p.slice (freq_disk hn) hy)).mul (xder (hs.smooth _ hy))))

omit hv hG hn hy in
theorem Smooth.h : Symbol ε d.L disk W.h := by
  refine ⟨fun t ht y hy => ?_,fun t ht y hy => ?_⟩
  · exact ((hw.H.smooth _ hy).comp (t,y) contDiffAt_snd).add
      (contDiffAt_fst.smul (hw.rem.smooth _ ht _ hy))
  · unfold Full.h
    dsimp only
    rw [hw.H.step y hy,hw.rem.step t ht y hy]

theorem xder_row :
    let f := orbit d G S n y.1
    let L := fun z => W.L (freq n,z)
    let h := fun z => W.h (freq n,z)
    Xder (W.row d G n) y (chartX L y (f.U y.2) + L y (f.V y.2) +
      (f.W y.2 • chartX h y + f.R y.2 • h y)) :=
  (xder_apply (hw.L'.slice (freq_disk hn) hy) ((U_period hv hG n).smooth _ hy)).add
    ((xder ((W_period hv hG n hn).smooth _ hy)).smul (xder (hw.h.slice (freq_disk hn) hy)))

end QS.FrontierOrbit
