module

public import QS.Defs.CoreRotation
public import QS.Proofs.CoreVariation
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! An explicit four-condition fit on each orbit for the smooth problem. Use the osculating plane
of the K trajectory at its base point. With unit angular speed, the radius is fixed by the
velocity. The value of the departure and the binormal component of its first time derivative
vanish there. These are four real conditions on the rigid modes. -/

@[expose] public section

namespace QS.CoreZero

open Filter Topology Set CoreVariation
open scoped ContDiff

noncomputable section

def turn (K : E3 → E3) (x : E3) := cross (K x) (fderiv ℝ K x (K x))

def fitAxis (K : E3 → E3) (x : E3) := ‖turn K x‖⁻¹ • turn K x

def fitOrigin (K : E3 → E3) (x : E3) := x + cross (fitAxis K x) (K x)

/-- The second point is the spatial variable. -/
def fit (K : E3 → E3) (x : E3) := rotationField (fitOrigin K x) (fitAxis K x)

/-- All spatial jets use a comparison rotation determined by one base
point on the orbit. In particular, the derivative in the last condition
is taken after fixing the two parameters. -/
structure Fitted (K : E3 → E3) (x o e : E3) : Prop where
  unit : ‖e‖ = 1
  velocity : K x = rotationField o e x
  vertical : inner ℝ (fderiv ℝ K x (K x) - fderiv ℝ (rotationField o e) x (K x)) e = 0

variable {K : E3 → E3} {Γ U : Set E3} {o e x : E3} {r : ℝ}

theorem fitted (hx : turn K x ≠ 0) : Fitted K x (fitOrigin K x) (fitAxis K x) := by
  have h : ‖fitAxis K x‖ = 1 := by
    rw [fitAxis, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hx
  refine ⟨h, ?_, ?_⟩
  · have hperp : inner ℝ (fitAxis K x) (K x) = 0 := by
      rw [fitAxis, real_inner_smul_left, turn, inner_cross_self_left, mul_zero]
    rw [rotationField, fitOrigin, sub_add_cancel_left, ← neg_one_smul ℝ, cross_smul_right',
      cross_cross_eq, hperp, real_inner_self_eq_norm_sq, h]
    simp
  · rw [fderiv_rot_apply, inner_sub_left, inner_cross_self_left, sub_zero, fitAxis,
      real_inner_smul_right, real_inner_comm, turn, inner_cross_self_right, mul_zero]

/-- The model rotation has exactly this fit on the given core. -/
theorem fit_on_core (circle : IsAxisCircle Γ o e r) (flat : MatchesRotationToAllOrders Γ K o e)
    (hd : DifferentiableAt ℝ K x) (hx : x ∈ Γ) :
    turn K x ≠ 0 ∧ fitAxis K x = e ∧ fitOrigin K x = o := by
  obtain ⟨he, hr, hΓ⟩ := circle
  have hh := hx
  rw [hΓ] at hh
  obtain ⟨hperp, hdist⟩ := hh
  have h0 : K x = cross e (x - o) :=
    sub_eq_zero.mp (DFunLike.congr_fun (flat _ hx 0) 0)
  have h1 := congrArg (fun f => ‖f‖) (flat x hx 1)
  rw [norm_iteratedFDeriv_one, norm_zero, norm_eq_zero, fderiv_sub hd
    (differentiableAt_rot o e x), sub_eq_zero] at h1
  have ha : fderiv ℝ K x (K x) = -(x - o) := by
    rw [h1, fderiv_rot_apply, h0, cross_cross_eq, real_inner_self_eq_norm_sq, he,
      real_inner_comm, hperp]
    simp
  have ht : turn K x = r ^ 2 • e := by
    rw [turn, ha, h0, cross_swap, cross_neg_left', neg_neg, cross_cross_eq,
      real_inner_self_eq_norm_sq, hdist, hperp, zero_smul, sub_zero]
  have hsq : 0 < r ^ 2 := by positivity
  have ht' : ‖turn K x‖ = r ^ 2 := by
    rw [ht, norm_smul, Real.norm_of_nonneg hsq.le, he, mul_one]
  have haxis : fitAxis K x = e := by
    rw [fitAxis, ht', ht, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul]
  refine ⟨norm_pos_iff.mp (ht'.symm ▸ hsq), haxis, ?_⟩
  rw [fitOrigin, haxis, ← fderiv_rot_apply o e x, ← h1, ha]
  abel

theorem smooth_turn (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K U) :
    ContDiffOn ℝ ∞ (turn K) U :=
  contDiffOn_cross hK ((hK.fderiv_of_isOpen hU (by simp)).clm_apply hK)

theorem smooth_fit (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K U)
    (h : ∀ x ∈ U, turn K x ≠ 0) :
    ContDiffOn ℝ ∞ (fitAxis K) U ∧ ContDiffOn ℝ ∞ (fitOrigin K) U := by
  have ht := smooth_turn hU hK
  have he : ContDiffOn ℝ ∞ (fitAxis K) U :=
    ((ht.norm ℝ h).inv fun y hy => norm_ne_zero_iff.mpr (h y hy)).smul ht
  exact ⟨he, contDiffOn_id.add (contDiffOn_cross he hK)⟩

theorem fit_near_core (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K U) (sub : Γ ⊆ U)
    (circle : IsAxisCircle Γ o e r) (flat : MatchesRotationToAllOrders Γ K o e) :
    ∃ W : Set E3, IsOpen W ∧ Γ ⊆ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ (fitAxis K) W ∧ ContDiffOn ℝ ∞ (fitOrigin K) W ∧
      (∀ y ∈ W, Fitted K y (fitOrigin K y) (fitAxis K y)) ∧
      ∀ x ∈ Γ, fitAxis K x = e ∧ fitOrigin K x = o := by
  have h x (hx : x ∈ Γ) := fit_on_core circle flat
    ((hK.contDiffAt (hU.mem_nhds (sub hx))).differentiableAt (by simp)) hx
  let W := U ∩ (turn K) ⁻¹' {0}ᶜ
  have op : IsOpen W :=
    (smooth_turn hU hK).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have sm := smooth_fit op (hK.mono inter_subset_left) (fun _ hy => hy.2)
  exact ⟨W, op, fun x hx => ⟨sub hx, (h x hx).1⟩, inter_subset_left, sm.1, sm.2,
    fun _ hy => fitted hy.2, fun x hx => (h x hx).2⟩

end

end QS.CoreZero
