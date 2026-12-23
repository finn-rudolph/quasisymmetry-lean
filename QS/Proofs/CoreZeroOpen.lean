module

public import QS.Proofs.CoreZeroReduction
public import QS.Proofs.CoreZeroControl
public import QS.Proofs.CoreZeroRecovery
public import QS.Proofs.CoreZeroCombine
public import QS.Proofs.CoreZeroLocal
public import QS.Proofs.CoreZeroFitMeans
public import QS.Proofs.CoreZeroFitTilt
public import QS.Proofs.CoreZeroModal
public import QS.Proofs.CoreZeroResponse
import QS.Proofs.CoreZeroPropagate
import QS.Proofs.CoreZeroGainPressure
import QS.Proofs.CoreZeroElimMain

/-! Local estimates used in the proof of `ZeroHessianRotation`. -/

public section

namespace QS.CoreZero.Background

variable {b : Background} {W : Set E3} {t : ℝ}

/-- The quadratic estimate before support selection, from cylindrical
strain and periodicity alone. The rotation parameters are fixed at
the initial point even when differentiating at a later phase. -/
theorem square_fit (hw : b.Ready W) : b.SmallFit W := by
  let c : Cylinder.Patch := ⟨b,W,hw⟩
  exact Cylinder.Chart.square hw c.flat c.vertical c.clock c.inclinations c.errors

theorem fit_descent (hw : b.Ready W) :
    ∃ V, b.Ready V ∧ b.SmallFit V ∧ ∀ t, b.InactiveRigid V t := by
  obtain ⟨T, _, ht, hr⟩ := fit_recovery hw
  exact ⟨T, ht, square_fit ht, hr.fixed ht⟩

/-- The pointwise estimates for support selection in rank zero. Only one support orbit per scale is
needed. -/
theorem support_records (hw : b.Ready W) (hs : b.SmallFit W) (hn : b.NoShell t) :
    b.Records t := by
  obtain ⟨_,_,hl,h⟩ := local_layer hw hs hn
  exact h.records hw hn hl

theorem support_arcs (ha : MagneticTimeAnalytic) (hw : b.Ready W)
    (hs : b.SmallFit W) (hn : b.NoShell t) : ∃ D c, b.Arcs W t D c :=
  (support_records hw hs hn).arcs ha hw

/-- Bounds with the maximum shear at orders 14, 15 and 16, including dominance of Π₁₆ at degree 16. -/
theorem critical_gain (hw : b.Ready W) (hs : b.SmallFit W) : b.HighModes W :=
  Orbit.Run.gain hw hs Orbit.Run.pressure

/-- Traced equations obtained by commuting the moving frame on NΨ and LΨ. -/
theorem differentiated_traces (hw : b.Ready W) (hs : b.SmallFit W) :
    b.Traces W := by
  intro p hc v
  let c : Frame := ⟨b, W, hw, hs, p, hc⟩
  exact ⟨c.coeff, c.trace_bounds v⟩

/-- The amplitude equation and its principal coefficients, with quantitative lower rows, the
pointwise bound from rigid covariance and the undifferentiated
angular slot. The angular derivatives will be estimated separately.
The working tube may be shrunk before support selection. -/
theorem pressure_elimination (hw : b.Ready W) (hs : b.SmallFit W)
    : ∃ V, V ⊆ W ∧ IsOpen V ∧ b.Γ ⊆ V ∧ ∃ w, b.Elimination V w :=
  Elim.eliminate hw hs

theorem exclude (ha : MagneticTimeAnalytic) (b : Background) (W : Set E3) (t : ℝ)
    (hw : b.Ready W) (hn : b.NoShell t) : False := by
  obtain ⟨V, hv, hs, hi⟩ := fit_descent hw
  obtain ⟨T, sub, op, around, he⟩ := pressure_elimination hv hs
  have ht := hv.restrict op around sub
  have hf := hs.restrict op around
  obtain ⟨w, h⟩ := he
  have estimates := h.estimates ht hf
  have modal := (critical_gain ht hf).modal ht hf estimates.expansion
  have desc := modal.descent ht hf estimates.expansion
  exact contradiction ht hn (support_arcs ha ht hf hn) ((hi t).restrict sub)
    (propagate ha ht hn) desc (differentiated_traces ht hf) ⟨w, estimates⟩

end QS.CoreZero.Background
