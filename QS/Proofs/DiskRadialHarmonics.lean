module

public import QS.Defs.DiskTransport
public import QS.Proofs.DiskRadialAverage
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Multiply one slot at a time in the multilinear differential, tracking the possible
frequencies. Then project by the return rotation and assemble the coefficients, with both
phases at each index. -/

namespace QS.DiskRadial

open Real Finset

/-- Allow the constant term until projection. -/
private inductive Harmonics (j : ℕ) : (ℝ → ℝ) → Prop where
  | single (m : ℕ) (a b : ℝ) (le : m ≤ j) (parity : j % 2 = m % 2) :
      Harmonics j (wave m a b)
  | add {F G : ℝ → ℝ} : Harmonics j F → Harmonics j G → Harmonics j (fun θ => F θ + G θ)

private theorem Harmonics.continuous {j : ℕ} {F : ℝ → ℝ} (hf : Harmonics j F) :
    Continuous F := by
  induction hf with
  | single m a b _ _ => exact continuous_wave m a b
  | add _ _ ih ig => exact ih.add ig

private theorem two_angles (m : ℕ) (a b θ : ℝ) :
    cos θ * wave (m+1) a b θ =
      wave (m+2) (a/2) (b/2) θ + wave m (a/2) (b/2) θ ∧
    sin θ * wave (m+1) a b θ =
      wave (m+2) (-b/2) (a/2) θ + wave m (b/2) (-a/2) θ := by
  have hp : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have hm : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  simp only [wave, hp, hm, cos_add, sin_add, cos_sub, sin_sub]
  constructor <;> ring

private theorem Harmonics.raise {j : ℕ} {F : ℝ → ℝ} (hf : Harmonics j F) :
    Harmonics (j+1) (fun θ => cos θ * F θ) ∧ Harmonics (j+1) (fun θ => sin θ * F θ) := by
  induction hf with
  | single m a b hle hpar =>
    cases m with
    | zero =>
      constructor
      · convert Harmonics.single (j := j+1) 1 a 0 (by omega) (by omega) using 1
        funext θ; simp [wave, mul_comm a]
      · convert Harmonics.single (j := j+1) 1 0 a (by omega) (by omega) using 1
        funext θ; simp [wave, mul_comm a]
    | succ m =>
      constructor
      · simp_rw [fun θ => (two_angles m a b θ).1]
        exact .add (.single _ _ _ (by omega) (by omega)) (.single _ _ _ (by omega) (by omega))
      · simp_rw [fun θ => (two_angles m a b θ).2]
        exact .add (.single _ _ _ (by omega) (by omega)) (.single _ _ _ (by omega) (by omega))
  | add _ _ ih ig =>
    simp only [mul_add]
    exact ⟨.add ih.1 ig.1, .add ih.2 ig.2⟩

private theorem multilinear_harmonics (j : ℕ) (A : (ℝ × ℝ) [×j]→L[ℝ] ℝ) :
    Harmonics j (fun θ => A (fun _ => (cos θ, sin θ))) := by
  induction j with
  | zero =>
    have he (θ : ℝ) : (fun _ : Fin 0 => (cos θ, sin θ)) = (fun _ => (0, 0)) :=
      funext fun i => Fin.elim0 i
    simp_rw [he]
    convert Harmonics.single (j := 0) 0 (A fun _ => (0, 0)) 0 le_rfl rfl using 1
    funext θ; simp [wave]
  | succ j ih =>
    have he (θ : ℝ) :
        A (fun _ => (cos θ, sin θ)) =
        cos θ * A.curryLeft (1, 0) (fun _ => (cos θ, sin θ)) +
        sin θ * A.curryLeft (0, 1) (fun _ => (cos θ, sin θ)) := by
      have hxy : (cos θ, sin θ) =
          cos θ • ((1, 0) : ℝ × ℝ) + sin θ • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      have hA : A (fun _ => (cos θ, sin θ)) =
          A.curryLeft (cos θ, sin θ) (fun _ => (cos θ, sin θ)) := by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        congr 1
        funext i
        cases i using Fin.cases <;> simp
      rw [hA, show A.curryLeft (cos θ, sin θ) = _ from congrArg A.curryLeft hxy,
        map_add, map_smul, map_smul]
      simp only [add_apply, smul_apply,
        smul_eq_mul]
    simp_rw [he]
    exact .add (ih (A.curryLeft (1, 0))).raise.1 (ih (A.curryLeft (0, 1))).raise.2

/-- Real coefficients of all allowed harmonics at one longitude. -/
@[expose] public def Expanded (j h : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ A B : ℕ → ℝ,
    (∀ m, ¬(TransportPairs.slot j m ∧ h ∣ m) → A m = 0 ∧ B m = 0) ∧
    ∀ θ, F θ = ∑ m ∈ Finset.Icc 1 j, wave m (A m) (B m) θ

variable {j h : ℕ}

private theorem expanded_zero : Expanded j h (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => 0, by simp, by simp [wave]⟩

private theorem expanded_wave {m : ℕ} (hm : TransportPairs.slot j m ∧ h ∣ m)
    (a b : ℝ) : Expanded j h (wave m a b) := by
  refine ⟨fun k => if k = m then a else 0, fun k => if k = m then b else 0, ?_, ?_⟩
  · intro k hk
    have hne : k ≠ m := fun he => hk (he.symm ▸ hm)
    simp [hne]
  · intro θ
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_Icc.2 ⟨hm.1.1, hm.1.2.1⟩)]
    · simp
    · intro i _ hi
      simp [wave, hi]

private theorem Expanded.add {F G : ℝ → ℝ} (hf : Expanded j h F) (hg : Expanded j h G) :
    Expanded j h (fun θ => F θ + G θ) := by
  obtain ⟨A, B, ha, hF⟩ := hf
  obtain ⟨C, D, hc, hG⟩ := hg
  refine ⟨A+C, B+D, fun m hm => ?_, fun θ => ?_⟩
  · simp [ha m hm, hc m hm]
  · dsimp only
    rw [hF, hG, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    simp only [wave, Pi.add_apply]
    ring

private theorem Harmonics.expanded_project {w : ℝ} {p : ℤ} {F : ℝ → ℝ}
    (hf : Harmonics j F) (hr : IsReducedSpeed w p h) : Expanded j h (project h w F) := by
  induction hf with
  | single m a b hle hpar =>
    rw [project_wave hr]
    split
    · next hm => exact expanded_wave ⟨⟨hm.1, hle, hpar⟩, hm.2⟩ a b
    · exact expanded_zero
  | add hf hg ih ig =>
    rw [project_add _ _ hf.continuous hg.continuous]
    exact ih.add ig

/-- A centered, return-invariant homogeneous term at a fixed longitude has
no constant term and only the harmonics of the reduced denominator. -/
public theorem expand_diagonal {w : ℝ} {p : ℤ} {F : ℝ → ℝ}
    (hr : IsReducedSpeed w p h)
    (hA : ∃ A : (ℝ × ℝ) [×j]→L[ℝ] ℝ, ∀ θ : ℝ, F θ = A (fun _ => (cos θ, sin θ)))
    (hp : Function.Periodic F (2 * π * w))
    (hc : (∫ θ in (0 : ℝ)..2 * π, F θ) = 0) : Expanded j h F := by
  obtain ⟨A, ha⟩ := hA
  have hf : Harmonics j F := by rw [funext ha]; exact multilinear_harmonics j A
  exact (project_eq_self hr.2.1 hp hc) ▸ hf.expanded_project hr

end QS.DiskRadial
