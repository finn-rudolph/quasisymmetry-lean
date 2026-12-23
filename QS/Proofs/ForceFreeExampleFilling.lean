module

public import QS.Proofs.ForceFreeExampleLeaf
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The force-free example assembled: `isAngularFilling_ff`, the angular filling
`dom, Γ, field, 0, lab, I`, and the multiplier `mult = -4/√(1 - 2 lab)` with
`curl field = mult • field`, nowhere zero on `dom`, taking two different values off the core. -/

@[expose] public section

namespace QS.ForceFreeExample

open QS.FillingExample Real

theorem isEquilibrium_ff : IsEquilibrium dom field (fun _ => 0) where
  isOpen := isOpen_dom
  field_smooth := contDiffOn_field.of_le le_top
  pressure_smooth := contDiffOn_const
  nonzero := fun _ hx => field_ne_zero hx
  solenoidal := fun _ hx => divergence_field hx
  balance := fun _ hx => field_balance hx

theorem isRegularLabel_ff : IsRegularLabel (dom \ Γ) field (fun _ => 0) lab I where
  isOpen := isOpen_domΓ
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨1 / 8, by norm_num, by norm_num⟩
  image_eq := image_lab
  smooth := (contDiff_lab _).contDiffOn
  regular := fun _ hx => grad_lab_ne_zero hx
  tangent := fun _ hx => field_tangent hx.1
  compact := fun _ ht => isCompact_leaf_dom ht
  connected := fun _ ht => isConnected_leaf_dom ht
  pressure := fun _ _ _ _ _ _ => rfl

theorem isAngularFilling_ff : IsAngularFilling dom Γ field (fun _ => 0) lab I where
  solid := isOpenSolidTorus_dom
  equilibrium := isEquilibrium_ff
  axis := isMagneticAxis_dom
  label := isRegularLabel_ff
  enclosed := fun _ ht => enclosed_dom ht
  shrinking := shrinking_dom
  angular := fun _ ht => angular_leaf ht

theorem force_free_ff : ∀ x ∈ dom, curl field x = mult x • field x ∧ mult x ≠ 0 :=
  fun _ hx => ⟨curl_field hx, mult_ne_zero hx⟩

/-- Equal multipliers force equal labels. -/
theorem lab_eq_of_mult_eq {x y : E3} (hx : x ∈ dom) (hy : y ∈ dom) (h : mult x = mult y) :
    lab x = lab y := by
  have hFx := swirl_pos hx
  have hFy := swirl_pos hy
  unfold mult at h
  have h' : swirl x = swirl y := by
    field_simp at h; linarith
  unfold swirl at h'
  rw [Real.sqrt_inj (one_sub_two_lab_pos hx).le (one_sub_two_lab_pos hy).le] at h'
  linarith

/-- The point `(R, 0, 0)`. -/
noncomputable def onAxisPlane (R : ℝ) : E3 := !₂[R, 0, 0]

theorem q_onAxisPlane (R : ℝ) : q (onAxisPlane R) = R ^ 2 := by
  simp [onAxisPlane, q]

theorem lab_onAxisPlane (R : ℝ) : lab (onAxisPlane R) = (R ^ 2 - 1) ^ 2 := by
  simp [onAxisPlane, lab, q]

theorem onAxisPlane_mem {R : ℝ} (h1 : 1 < R) (h2 : R ^ 2 < 3 / 2) : onAxisPlane R ∈ dom \ Γ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [q_onAxisPlane]; linarith
  · rw [lab_onAxisPlane]
    have h3 : 0 < R ^ 2 - 1 := by nlinarith
    have h4 : R ^ 2 - 1 < 1 / 2 := by linarith
    nlinarith [mul_pos h3 (sub_pos.2 h4)]
  · intro h
    have := h.1
    rw [q_onAxisPlane] at this
    nlinarith

theorem mult_varies : ∃ x ∈ dom \ Γ, ∃ y ∈ dom \ Γ, mult x ≠ mult y := by
  have hx := onAxisPlane_mem (R := 11 / 10) (by norm_num) (by norm_num)
  have hy := onAxisPlane_mem (R := 6 / 5) (by norm_num) (by norm_num)
  refine ⟨_, hx, _, hy, fun h => ?_⟩
  have := lab_eq_of_mult_eq hx.1 hy.1 h
  rw [lab_onAxisPlane, lab_onAxisPlane] at this
  norm_num at this

end QS.ForceFreeExample
