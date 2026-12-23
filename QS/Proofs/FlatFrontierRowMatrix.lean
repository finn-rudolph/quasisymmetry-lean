module

public import QS.Proofs.FlatFrontierRowBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The inverse of the frequency-normalized first six rows is a smooth symbol on
a neighbourhood of the chosen point. The proof only needs entrywise calculus. -/

@[expose] public section

namespace QS.FrontierRows

open Set FlatCollar FrontierStrip Matrix Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem smooth_det {M : E → Matrix (Fin n) (Fin n) ℂ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) x) :
    ContDiffAt ℝ ∞ (fun z => (M z).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod (f := fun i z => M z (σ i) i) fun i _ => h _ _)

theorem smooth_adj {M : E → Matrix (Fin (n+1)) (Fin (n+1)) ℂ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) x) (i j) :
    ContDiffAt ℝ ∞ (fun z => (M z).adjugate i j) x := by
  simp_rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact contDiffAt_const.mul (smooth_det fun i j => h _ _)

theorem smooth_inv {M : E → Matrix (Fin (n+1)) (Fin (n+1)) ℂ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => M z i j) x) (he : (M x).det ≠ 0) (i j) :
    ContDiffAt ℝ ∞ (fun z => (M z)⁻¹ i j) x := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((smooth_det h).inv he).mul (smooth_adj h i j)

noncomputable def Model.weights (W : Model) (z : ℂ × Plane) : RowU :=
  W.a 6 z ᵥ* (W.corner z)⁻¹

variable {W : Model} {d : FlatCollar} {ε₀ ε : ℝ} {G : E3 → E3}
  {k : ℤ × ℤ} {θ γ : Plane → ℝ} (hw : Valid W d ε₀ ε G k θ γ)

theorem Model.recover {z : ℂ × Plane} (he : (W.corner z).det ≠ 0) (u : RowU) :
    ∑ i : Fin 6, W.weights z i * (W.a i.castSucc z ⬝ᵥ u) = W.a 6 z ⬝ᵥ u := by
  change W.weights z ⬝ᵥ ((W.corner z) *ᵥ u) = _
  rw [Matrix.dotProduct_mulVec,Model.weights, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),Matrix.vecMul_one]

include hw

theorem Valid.corner_smooth {t : ℂ} {y : Plane} (ht : t ∈ disk) (hy : y.1 ∈ Icc 0 ε) (i j) :
    ContDiffAt ℝ ∞ (fun z => W.corner z i j) (t,y) :=
  contDiffAt_pi.mp ((hw.a i.castSucc).smooth _ ht _ hy) j

theorem Valid.weights_smooth {t : ℂ} {y : Plane} (ht : t ∈ disk) (hy : y.1 ∈ Icc 0 ε)
    (he : (W.corner (t,y)).det ≠ 0) :
    ContDiffAt ℝ ∞ W.weights (t,y) := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [Model.weights, Matrix.vecMul, dotProduct]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp ((hw.a 6).smooth _ ht _ hy) j).mul
    (smooth_inv (hw.corner_smooth ht hy) he j i)

theorem Valid.disk_ne {m : ℝ} (he : (W.corner (0,0,m)).det ≠ 0) :
    ∃ a ∈ Ioc 0 ε, a ≤ 1 ∧ ∀ t : ℂ, ‖t‖ ≤ a → ∀ ψ ∈ Icc 0 a,
      (W.corner (t,ψ,m)).det ≠ 0 := by
  have hc := (smooth_det (hw.corner_smooth (t := 0)
    (by simp [disk]) (y := (0,m)) ⟨le_rfl,hw.width.1.le⟩)).continuousAt
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp (hc.eventually_ne he)
  let a := min ε (min 1 (b/2))
  have ha : 0 < a := lt_min hw.width.1 (lt_min zero_lt_one (half_pos hb))
  have hab : a < b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hb)
  refine ⟨a,⟨ha,min_le_left _ _⟩,(min_le_right _ _).trans (min_le_left _ _),fun t ht ψ hψ => ?_⟩
  apply h
  simp only [Metric.mem_ball, Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg hψ.1,max_lt_iff]
  exact ⟨ht.trans_lt hab,hψ.2.trans_lt hab,hb⟩

end QS.FrontierRows
