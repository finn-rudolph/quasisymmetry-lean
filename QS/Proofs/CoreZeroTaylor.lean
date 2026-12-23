module

public import QS.Proofs.CoreZeroSheet
public import QS.Lib.MagneticTimeTaylor
public import QS.Proofs.PropagateFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique

/-! Equivariance of every magnetic Taylor coefficient on the sheet, with a single fixed rotation.
The position (order 0) transforms affinely, all higher derivatives transform linearly. -/

@[expose] public section

namespace QS.CoreZero

open Set CoreVariation MagneticTime
open scoped ContDiff

noncomputable section

def center (n : ℕ) (o : E3) : E3 := if n = 0 then o else 0

def mismatch (B : E3 → E3) (o e : E3) (n : ℕ) (x : E3) : E3 :=
  transport (rotationField o e) (lieCoeff B n) x -
    rotationField (center n o) e (lieCoeff B n x)

variable {S U : Set E3} {B K : E3 → E3} {p : E3 → ℝ} {o e : E3}

theorem smooth_mismatch (op : IsOpen U) (hb : ContDiffOn ℝ ∞ B U) (o e : E3) (n : ℕ) :
    ContDiffOn ℝ ∞ (mismatch B o e n) U := by
  have h := contDiffOn_lieCoeff op hb n
  exact (smooth_transport op (contDiff_rot _ _).contDiffOn h).sub
    ((contDiff_rot _ _).comp_contDiffOn h)

theorem mismatch_step (op : IsOpen U) (hb : ContDiffOn ℝ ∞ B U) (o e : E3)
    (n : ℕ) {x : E3} (hx : x ∈ U) :
    mismatch B o e (n+1) x = transport B (mismatch B o e n) x +
      transport (varV B o e) (lieCoeff B n) x := by
  have h := contDiffOn_lieCoeff op hb n
  have df := dif op h hx
  have dd : DifferentiableAt ℝ (fderiv ℝ (lieCoeff B n)) x :=
    ((h.contDiffAt (op.mem_nhds hx)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have dr := differentiableAt_rot o e x
  have da : DifferentiableAt ℝ (fun y => rotationField (center n o) e (lieCoeff B n y)) x :=
    (differentiableAt_rot (center n o) e (lieCoeff B n x)).comp x df
  have eq : (fun y => rotationField (center n o) e (lieCoeff B n y)) =
      rotationField (center n o) e ∘ lieCoeff B n := rfl
  unfold mismatch transport
  rw [fderiv_fun_sub (dd.clm_apply dr) da, fderiv_clm_apply dd dr,
    fderiv_lieCoeff_succ op hb n hx, eq,
    fderiv_comp x (differentiableAt_rot _ _ _) df, varV_eq]
  simp only [add_apply, sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    fderiv_rot_apply, lieCoeff_succ, center, Nat.succ_ne_zero, ite_false, map_sub,
    rotationField, sub_zero]
  abel

theorem van_mismatch (h : Setting U B K p) (inc : S ⊆ U)
    (hv : ∀ n, Van S n (varV B o e)) (n j : ℕ) : Van S j (mismatch B o e n) := by
  have op := h.isOpen
  have hb := h.field_smooth
  induction n generalizing j with
  | zero =>
    have eq : mismatch B o e 0 = fun _ => 0 := by
      funext x
      simp [mismatch, transport, center, lieCoeff_zero]
    rw [eq]
    clear eq
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      refine ⟨fun _ _ => rfl, fun v => ?_⟩
      have hz : partD v (fun _ => (0 : E3)) = fun _ => 0 := by funext x; simp [partD]
      rw [hz]
      exact ih
  | succ n ih =>
    have a := smooth_mismatch op hb o e n
    have d := contDiffOn_lieCoeff op hb n
    have b := h.varV_smooth o e
    have s := Van.moved op inc hb a (ih (j + 1))
    have t := Van.with_direction op inc b d (hv j)
    exact (Van.add op inc (smooth_transport op hb a) (smooth_transport op b d) s t).congr
      op inc fun x hx => (mismatch_step op hb _ _ _ hx).symm

theorem rotate_of_velocity {f : ℝ → E3} (he : ‖e‖ = 1)
    (hf : ∀ t, HasDerivAt f (rotationField o e (f t)) t) (w : ℝ) :
    f w = rotatePoint o e w (f 0) := by
  have hh := ODE_solution_unique_univ (v := fun _ => rotationField o e)
    (s := fun _ => Set.univ) (K := ‖crossLeftCLM e‖₊) (t₀ := 0)
    (f := f) (g := fun t => rotatePoint o e t (f 0))
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨hf t, trivial⟩) (fun t => ⟨hasDerivAt_rotatePoint he _ t, trivial⟩)
    (rotatePoint_zero o e (f 0)).symm
  exact congrFun hh w

theorem rotate_coeff {Φ : ℝ → E3 → E3} (act : IsFreeCircleAction U Φ K)
    (op : IsOpen U) (hb : ContDiffOn ℝ ∞ B U) (he : ‖e‖ = 1) {x : E3} (hx : x ∈ U)
    (hk : ∀ w, K (Φ w x) = rotationField o e (Φ w x))
    (hm : ∀ n w, mismatch B o e n (Φ w x) = 0) (n : ℕ) (w : ℝ) :
    lieCoeff B n (Φ w x) = rotatePoint (center n o) e w (lieCoeff B n x) := by
  have hf : ∀ t, HasDerivAt (fun t => lieCoeff B n (Φ t x))
      (rotationField (center n o) e (lieCoeff B n (Φ t x))) t := by
    intro t
    have ht : Φ t x ∈ U := act.image_eq t ▸ mem_image_of_mem _ hx
    have d := dif op (contDiffOn_lieCoeff op hb n) ht
    have heq : fderiv ℝ (lieCoeff B n) (Φ t x) (K (Φ t x)) =
        rotationField (center n o) e (lieCoeff B n (Φ t x)) := by
      rw [hk]
      exact sub_eq_zero.mp (hm n t)
    exact (d.hasFDerivAt.comp_hasDerivAt t (act.velocity _ hx t)).congr_deriv heq
  simpa only [act.zero x hx] using rotate_of_velocity he hf w

end

end QS.CoreZero
