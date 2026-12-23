module

public import QS.Proofs.CoreFormalInput
import QS.Proofs.CoreFormalAverages
import QS.Proofs.CoreFormalSystem
import QS.Lib.Vector3

/-! Induction for `FormalRotation`. We use the same induction for all
positive orders, taking the first shear shape from CoreFormalFirstJets
only to normalize the invariant height. CoreFormalModes replaces the
Fourier argument by real scalar equations on the circle. -/

namespace QS.CoreFormal

variable {U Γ : Set E3} {o n : E3} {r : ℝ} {B K : E3 → E3} {Ψ h : E3 → ℝ} {Φ : ℝ → E3 → E3}

/-- Formal rotation and flatness of the scalar defect, with the same
orientation at every order. -/
public theorem all_orders (hin : Input U Γ o n r B K Ψ h Φ) :
    ∀ x ∈ Γ, ∀ m : ℕ, iteratedFDeriv ℝ m (K - rotationField o n) x = 0 ∧
      iteratedFDeriv ℝ m h x = 0 := by
  obtain ⟨c, hc, hB⟩ := hin.core_parallel
  obtain ⟨H, hH, hder⟩ := hin.exists_potential
  obtain ⟨A, hA, hinv, hnorm⟩ := hin.exists_invariant
  let F : Tube := ⟨U, Γ, o, n, r, hin.isOpen, hin.subset, hin.circle⟩
  let W : F.Field := ⟨K - rotationField o n, hin.smooth_W⟩
  have he (x : E3) : W.val x + F.az x = K x := sub_add_cancel (K x) (rotationField o n x)
  have hcomm (x : E3) (hx : x ∈ U) : fderiv ℝ B x (W.val x + F.az x) =
      fderiv ℝ W.val x (B x) + cross n (B x) := by
    rw [he]
    have hkb : fderiv ℝ B x (K x) = fderiv ℝ K x (B x) := sub_eq_zero.mp (hin.commute x hx)
    change _ = fderiv ℝ (K - rotationField o n) x (B x) + _
    rw [hkb, hin.fderiv_W_sub hx, sub_apply, crossL_apply, sub_add_cancel]
  have hstrain (x : E3) (hx : x ∈ U) (w : E3) : F.strain W x (B x) w =
      -h x * inner ℝ (cross (B x) (W.val x + F.az x)) w := by
    rw [he, ← hin.primitive.gradient_eq x hx, ← fderiv_eq_inner_gradient]
    exact hin.strain x hx w
  let S : F.System := {
    W := W
    B := ⟨B, hin.field_smooth⟩
    h := ⟨h, hin.defect_smooth⟩
    H := ⟨H, hH⟩
    A := ⟨A, hA⟩
    c := c
    cn := hc.ne'
    W0 := fun _ hx => hin.W_eq_zero hx
    B0 := fun x hx => (hB x hx).trans (by rw [hin.core_value x hx])
    h0 := hin.core_defect
    divW := fun _ hx => hin.trace_fderiv_W hx
    divB := hin.field_solenoidal
    commute := hcomm
    strain := hstrain
    transport := hin.transport
    potential := fun x hx => by rw [he]; exact hder x hx
    invariant := fun x hx => by rw [he]; exact hinv x hx
    norm := hnorm }
  exact fun _ hx m => S.flat hx m

end QS.CoreFormal
