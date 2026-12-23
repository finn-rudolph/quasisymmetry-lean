module

public import QS.Statements.DefiniteCircle_witness
import QS.Proofs.DefiniteExampleAxis
import QS.Proofs.DefiniteExampleLeaf
import QS.Proofs.CoreExampleSigned

/-! The two orientations of the definite physical example of `DefiniteCircle`.
Use the joint chart of each level both for the filling and to identify the
action in arbitrary primitive charts and smoothly transported families. -/

namespace QS.DefiniteExample

open FillingExample RotationExample

variable {ε : ℝ}

private theorem label (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) :
    IsRegularLabel (U \ Γ) (field ε) (fun _ => p₀) s I where
  isOpen := isOpen_regular
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨1 / 8, by norm_num, by norm_num⟩
  image_eq := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨s_pos hx, hx.1.2⟩
    · intro ht
      obtain ⟨hr, hr'⟩ := sqrt_bounds ht
      have h := point_leaf hr hr' 0 0
      exact ⟨_, h.1, h.2.trans (Real.sq_sqrt ht.1.le)⟩
  smooth := contDiff_s.contDiffOn
  regular := fun _ hx => regular hx
  tangent := fun x _ => tangent ε x
  compact := fun _ ht => compact_leaf ht
  connected t ht := by
    obtain ⟨X, _, _, _, _, hX, _, _⟩ := representation hε t ht
    rw [← hX.1.range_eq]
    exact isConnected_range hX.1.contDiff.continuous
  pressure := fun _ _ _ _ _ _ => rfl

private theorem filling (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) :
    IsAngularFilling U Γ (field ε) (fun _ => p₀) s I where
  solid := solid
  equilibrium := equilibrium hε p₀
  axis := magnetic_axis ε
  label := label hε p₀
  enclosed := fun _ ht => enclosed ht
  shrinking := shrinking
  angular t ht := by
    obtain ⟨X, M, N, b, _, hX, _, _⟩ := representation hε t ht
    exact ⟨X, M, N, b, hX⟩

private theorem extended (hε : ε = 1 ∨ ε = -1) :
    IsExtendedAngularAction U Γ (field ε) s I (rotatePoint 0 north) (cross north)
      (ε • s) pairing (fun _ => ε) := by
  have hp : IsActionPrimitive U (field ε) (cross north) (ε • s) :=
    ⟨(contDiff_s.const_smul ε).contDiffOn,
      fun x hx => (grad_signed ε x).trans (cross_field ε hx).symm⟩
  have hr : HasRadialPrimitive (U \ Γ) s I (ε • s) (fun _ => ε) := by
    refine ⟨fun t => ε * t, contDiffOn_const.mul contDiffOn_id, fun t _ => ?_, fun _ _ => rfl⟩
    simpa using (hasDerivAt_id' t).const_mul ε
  refine ⟨?_, isFreeCircleAction_rot (fun v _ hx => rot_mem hx v)
    (fun _ hx => (q_pos hx).ne'), hp⟩
  exact isRegularAngularAction_rot
    ⟨isEquilibrium_mono (equilibrium hε 0) isOpen_regular Set.sdiff_subset, label hε 0⟩
    (fun v _ hx => rot_mem_regular hx v) (fun _ hx => (q_pos hx.1).ne')
    (fun _ hx => field_rot ε hx.1) (fun x _ v => s_rot v x) (representation hε)
    pairing_smooth contDiffOn_const (fun _ _ => Or.inr (CoreExample.sign_ne_zero hε))
    (actionPrimitive_mono hp Set.sdiff_subset) hr (fun _ hx => pairing_field ε hx.1)
    (fun x _ => grad_signed ε x) (fun _ hx => decomposition ε hx.1)

private theorem core (hε : ε = 1 ∨ ε = -1) (p₀ : ℝ) :
    HasCoreData U Γ (field ε) (fun _ => p₀) s I (rotatePoint 0 north) (cross north)
      (ε • s) pairing (fun _ => ε) 16 8 0 where
  extended := extended hε
  strength_invariant := fun _ hx => strengthSq_equivariant (field_rot ε hx)
  field_invariant := fun _ hx => field_invariant_rot (field_rot ε hx)
  volume_invariant := fun x _ v => det_fderiv_rot v x
  commute := fun _ hx => lieBracket_equivariant (differentiable_field ε hx) (field_rot ε hx)
  solenoidal := fun x _ => divergence_cross_north x
  axial := axial hε p₀
  curvature_pos := fun _ hx => curved ε hx
  orbit := fun _ hx => orbit_axis hx
  pairing_pos := by norm_num
  pairing x hx := by
    rw [angularPairing, field_axis ε hx, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_K, hx.1]
    norm_num
  generator x hx := by rw [field_axis ε hx, smul_smul]; norm_num
  value x hx := by simp [s_axis hx]
  critical x hx := by
    apply fderiv_eq_zero_of_gradient
    rw [grad_signed, grad_axis hx, smul_zero]

end QS.DefiniteExample

open QS.DefiniteExample in
public theorem QS.DefiniteCircle_witness.proof : QS.DefiniteCircle_witness := fun p₀ _ hε =>
  ⟨filling hε p₀, core hε p₀, signature hε⟩
