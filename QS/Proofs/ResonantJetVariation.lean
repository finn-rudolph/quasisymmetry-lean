module

public import QS.Proofs.ResonantJetCompatibility
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Binormal variations in terms of tangent derivatives, `ResonantAzimuthal`.
The two second derivatives of `x` in the twist equation cancel. -/

public section

namespace QS.ResonantBand.JetFrame

variable {W : Set E3} {T K V : E3 → E3} {w x τ l : E3 → ℝ}
  (j : JetFrame W T K V w x τ l) {z : E3}

include j

private theorem tb (hz : z ∈ W) :
    D T (coefB T x τ) z =
      -D T (D T τ) z - 2 * D T x z * τ z - 2 * x z * D T τ z := by
  have dx := (j.diff j.xSmooth hz).hasFDerivAt
  have dt := (j.diff j.τSmooth hz).hasFDerivAt
  have dt' := (j.diff (j.primeSmooth j.τSmooth) hz).hasFDerivAt
  have e : fderiv ℝ (coefB T x τ) z = _ := (dt'.neg.sub ((dx.const_mul 2).mul dt)).fderiv
  simp [D, e]
  ring

private theorem tq (hz : z ∈ W) :
    D T (coefQ T x τ) z =
      D T (D T x) z + 2 * x z * D T x z - 2 * τ z * D T τ z := by
  have dx := (j.diff j.xSmooth hz).hasFDerivAt
  have dt := (j.diff j.τSmooth hz).hasFDerivAt
  have dx' := (j.diff (j.primeSmooth j.xSmooth) hz).hasFDerivAt
  have e : fderiv ℝ (coefQ T x τ) z = _ := ((dx'.add (dx.pow 2)).sub (dt.pow 2)).fderiv
  simp [D, e]

private theorem th (hz : z ∈ W) (hl : D T l z = 0) :
    D T (coefH T w x τ l) z =
      2 * w z * x z - D T (D T x) z + 2 * x z * D T x z +
        6 * τ z * D T τ z - 2 * l z * D T τ z := by
  have dw := (j.diff j.wSmooth hz).hasFDerivAt
  have dx := (j.diff j.xSmooth hz).hasFDerivAt
  have dt := (j.diff j.τSmooth hz).hasFDerivAt
  have dl := (j.diff j.lSmooth hz).hasFDerivAt
  have dx' := (j.diff (j.primeSmooth j.xSmooth) hz).hasFDerivAt
  have e : fderiv ℝ (coefH T w x τ l) z = _ :=
    ((((dw.sub dx').add (dx.pow 2)).add ((dt.pow 2).const_mul 3)).sub
      ((dl.const_mul 2).mul dt)).fderiv
  have hw := j.tw hz
  unfold D at hw hl
  simp [D, e, hw, hl]
  ring

theorem vx (hz : z ∈ W) : D V x z =
    -D T (D T τ) z - 2 * D T x z * τ z - 2 * x z * D T τ z :=
  (j.binormal hz).1.trans (j.tb hz)

theorem vτ (hz : z ∈ W) : D V τ z =
    D T (D T x) z + 2 * x z * D T x z - 2 * τ z * D T τ z + w z * x z := by
  rw [(j.binormal hz).2, j.tq hz]

/-- The twist variation before identifying the right side as `4E'`. -/
theorem vl (hl : ∀ u ∈ W, D T l u = 0) (hz : z ∈ W) :
    D V l z = 8 * x z * D T x z + 8 * (τ z - l z / 2) * D T τ z + 2 * x z * w z := by
  rw [j.twist_variation hl hz, j.vτ hz, j.tq hz, j.th hz (hl z hz)]
  unfold coefB coefQ coefH
  ring

end QS.ResonantBand.JetFrame
