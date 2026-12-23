module

public import QS.Lib.RankDiskReconstructArea
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskFrameAxis

/-! Flatness of the multiplier `ρ` at the axis in the moving variables.

`bounds` with power one at the center gives `Dⁱρ(l, 0) = 0` for every order `i` (as
`multiplier_center` for `i = 0`). The functions `x ↦ Dᵏρ(l, unshear x)(w(l))` are closed under
the two partial derivatives of the moving variables (`partial_multDeriv`), so an induction
over the degree with `highOrder_succ_of_d` shows that all their jets vanish
(`multDeriv_flat`). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-- The multiplier `ρ` in the moving variables. -/
def multMoving (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : ℝ := d.ρ (x.1, d.unshear x)

/-- The `k`-th derivative of `ρ` in the moving variables, applied to vectors depending on `l`. -/
def multDeriv (d : RankOne.Disk) (k : ℕ) (w : ℝ → Fin k → ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ k d.ρ (x.1, d.unshear x) (w x.1)

/-- All derivatives of `ρ` vanish on the axis (`bounds` with power one). -/
theorem iteratedFDeriv_mult_center (hd : IsStrengthDisk V B p d) (k : ℕ) (l : ℝ) :
    iteratedFDeriv ℝ k d.ρ (l, 0) = 0 := by
  obtain ⟨r, C, hr, -, -, hb⟩ := hd.bounds k 1
  have h := hb l 0 (by simpa using pow_pos hr 2)
  rw [Hx_center hd, Hy_center hd] at h
  simpa using h

theorem multDeriv_center (hd : IsStrengthDisk V B p d) (k : ℕ) (w : ℝ → Fin k → ℝ × ℝ × ℝ)
    (l : ℝ) : multDeriv d k w (l, (0, 0)) = 0 := by
  have h0 : d.unshear (l, ((0 : ℝ), (0 : ℝ))) = 0 := by
    simp [Disk.unshear]
  simp only [multDeriv, h0, iteratedFDeriv_mult_center hd k l]
  rfl

theorem rho_contDiffAt (hd : IsStrengthDisk V B p d) {y : ℝ × ℝ × ℝ} (hy : y.2 ∈ d.base) :
    ContDiffAt ℝ ∞ d.ρ y :=
  hd.multiplier_smooth.contDiffAt
    ((isOpen_univ.prod (base_isOpen d)).mem_nhds ⟨Set.mem_univ _, hy⟩)

theorem iteratedFDeriv_rho_contDiffAt (hd : IsStrengthDisk V B p d) (k : ℕ) {y : ℝ × ℝ × ℝ}
    (hy : y.2 ∈ d.base) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k d.ρ) y :=
  (rho_contDiffAt hd hy).iteratedFDeriv_right (by simp)

theorem unshear_eq (l : ℝ) (z : ℝ × ℝ) : d.unshear (l, z) = shearMap (d.tilt l) z := rfl

/-- The chart of the moving variables at fixed `l`. -/
theorem hasFDerivAt_movingPoint (l : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => (l, shearMap (d.tilt l) z))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (shearCLM (d.tilt l))) z := by
  have hfun : (⇑(shearCLM (d.tilt l))) = fun z => shearMap (d.tilt l) z :=
    funext (shearCLM_apply (d.tilt l))
  have hL : HasFDerivAt (fun z => shearMap (d.tilt l) z) (shearCLM (d.tilt l)) z := by
    rw [← hfun]; exact (shearCLM (d.tilt l)).hasFDerivAt
  exact (hasFDerivAt_const l z).prodMk hL

theorem multDeriv_smooth (hd : IsStrengthDisk V B p d) (k : ℕ) (w : ℝ → Fin k → ℝ × ℝ × ℝ)
    (l : ℝ) : ContDiffOn ℝ ∞ (fun z => multDeriv d k w (l, z)) (shearBase d l) := fun z hz => by
  have hΦ := iteratedFDeriv_rho_contDiffAt hd k (y := (l, shearMap (d.tilt l) z)) hz
  have hA : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (l, shearMap (d.tilt l) z)) z := by
    unfold shearMap; fun_prop
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ × ℝ) ℝ
    (w l)).contDiff.contDiffAt).comp z (hΦ.comp z hA)
  exact h.contDiffWithinAt

/-- A partial derivative of `Dᵏρ ∘ unshear` is `Dᵏ⁺¹ρ ∘ unshear`, with the sheared direction. -/
theorem partial_multDeriv (hd : IsStrengthDisk V B p d) (k : ℕ) (w : ℝ → Fin k → ℝ × ℝ × ℝ)
    (v : ℝ × ℝ) (l : ℝ) {z : ℝ × ℝ} (hz : z ∈ shearBase d l) :
    partialAlong v (multDeriv d k w) (l, z) =
      multDeriv d (k + 1) (fun l => Fin.cons ((0 : ℝ), shearMap (d.tilt l) v) (w l)) (l, z) := by
  have hΦ : DifferentiableAt ℝ (iteratedFDeriv ℝ k d.ρ) (l, shearMap (d.tilt l) z) :=
    (rho_contDiffAt hd (y := (l, shearMap (d.tilt l) z)) hz).differentiableAt_iteratedFDeriv
      (mod_cast ENat.natCast_lt_top k)
  have h := (hΦ.hasFDerivAt.comp z
    (hasFDerivAt_movingPoint (d := d) l z)).continuousMultilinear_apply_const (w l)
  simp only [partialAlong, multDeriv, unshear_eq]
  rw [show (fun z : ℝ × ℝ => iteratedFDeriv ℝ k d.ρ (l, shearMap (d.tilt l) z) (w l)) =
    fun y => ((iteratedFDeriv ℝ k d.ρ) ∘ fun z : ℝ × ℝ => (l, shearMap (d.tilt l) z)) y (w l)
    from rfl, h.fderiv, iteratedFDeriv_succ_apply_left]
  simp [ContinuousLinearMap.flipMultilinear_apply_apply, shearCLM_apply]

/-- All jets of `Dᵏρ ∘ unshear` vanish. -/
theorem multDeriv_flat (hd : IsStrengthDisk V B p d) :
    ∀ N k : ℕ, ∀ w : ℝ → Fin k → ℝ × ℝ × ℝ, HighOrder (N + 1) (jetPoly (multDeriv d k w) N)
  | 0, k, w => highOrder_of_cf fun i j hij => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      rw [cf_jetPoly_of_le _ (by omega)]
      funext l
      simp [BoozerDisk.jet, multDeriv_center hd]
  | N + 1, k, w => by
      have hW := fun l => shearBase_isOpen (d := d) l
      have h0 := zero_mem_shearBase hd
      refine highOrder_succ_of_d ?_ ?_ ?_
      · rw [cf_jetPoly_of_le _ (by omega)]
        funext l
        simp [BoozerDisk.jet, multDeriv_center hd]
      · rw [jetPoly_du hW h0 (multDeriv_smooth hd k w) N,
          jetPoly_congr' hW h0 (fun l z hz => partial_multDeriv hd k w (1, 0) l hz) N]
        exact multDeriv_flat hd N (k + 1) _
      · rw [jetPoly_dv hW h0 (multDeriv_smooth hd k w) N,
          jetPoly_congr' hW h0 (fun l z hz => partial_multDeriv hd k w (0, 1) l hz) N]
        exact multDeriv_flat hd N (k + 1) _

/-- **Flatness of the multiplier.** The jets of `ρ ∘ unshear` vanish to every order at the axis. -/
theorem jet_multiplier_flat (hd : IsStrengthDisk V B p d) :
    ∀ N : ℕ, HighOrder (N + 1) (jetPoly (multMoving d) N) := fun N => by
  have h : multMoving d = multDeriv d 0 (fun _ => Fin.elim0) := by
    funext x
    simp [multMoving, multDeriv]
  rw [h]
  exact multDeriv_flat hd N 0 _

end

end QS.RankDisk
