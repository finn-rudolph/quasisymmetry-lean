module

public import QS.Proofs.CoreZeroKernelBound
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Uniform recovery from one more degree, including orbits of zero mass. No lower bound on the
shear, no derivative of the fit, and no lifted angular coordinate are required. -/

public section

namespace QS.CoreZero.Background

open Set CoreVariation Filter Topology
open scoped ContDiff

variable {b : Background} {W T : Set E3} {z x : E3}

theorem Ready.uniform_bound (hw : b.Ready W)
    (hn : ∀ z ∈ W, ∀ x ∈ W, b.prim z x 1 ≠ 0) (ct : IsCompact T) (sub : T ⊆ W)
    {m : ℕ} (hm : 6 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ T, ∀ v, b.Φ v z ∈ T → ∀ n : ℕ, n ≤ 5 →
      ‖iteratedFDeriv ℝ n (b.K - CoreZero.fit b.K z) (b.Φ v z)‖ ≤ C * b.M m z := by
  have ex (i : Fin 6) := hw.derivative_bound hn ct sub (m := m) (n := i.val)
    (i.isLt.trans_le hm)
  choose C pos bound using ex
  have hp : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun j _ => pos j
  refine ⟨(∑ i, C i) + 1, by linarith, ?_⟩
  intro z hz v hv n h
  let i : Fin 6 := ⟨n, Nat.lt_succ_of_le h⟩
  refine (bound i z hz v hv).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact (Finset.single_le_sum (f := C) (fun j _ => pos j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)

theorem diff_fit (b : Background) (z : E3) (hx : x ∈ b.U) :
    fderiv ℝ (b.K - CoreZero.fit b.K z) x = fderiv ℝ b.K x - crossLeftCLM (fitAxis b.K z) := by
  have h := b.core.extended.action.differentiableAt_generator b.fill.equilibrium.isOpen hx
  have he : fderiv ℝ (fit b.K z) x = crossLeftCLM (fitAxis b.K z) :=
    ContinuousLinearMap.ext fun v => (fderiv_rot_apply _ _ _ _).trans (crossLeftCLM_apply _ _).symm
  rw [fderiv_sub h (show DifferentiableAt ℝ (fit b.K z) x from differentiableAt_rot _ _ _), he]

theorem norm_two_fit (b : Background) (z : E3) (hx : x ∈ b.U) :
    ‖iteratedFDeriv ℝ 2 (b.K - CoreZero.fit b.K z) x‖ = ‖fderiv ℝ (fderiv ℝ b.K) x‖ := by
  have eq : fderiv ℝ (b.K - CoreZero.fit b.K z) =ᶠ[𝓝 x]
      fun y => fderiv ℝ b.K y - crossLeftCLM (fitAxis b.K z) := by
    filter_upwards [b.fill.equilibrium.isOpen.mem_nhds hx] with y hy
    exact b.diff_fit z hy
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, eq.fderiv_eq,
    fderiv_sub_const]

theorem fit_recovery (hw : b.Ready W) :
    ∃ V C, b.Ready V ∧ b.Recovery V C := by
  obtain ⟨D, hd, hn⟩ := hw.exists_prim
  obtain ⟨V, T, hv, ct, inc, sub, mem⟩ := hd.orbit_compact
  obtain ⟨A, ap, a⟩ := hd.uniform_bound hn ct inc (m := 6) le_rfl
  obtain ⟨C, cp, c⟩ := hd.uniform_bound hn ct inc (m := 16) (by decide)
  have hu z (hz : z ∈ V) := (hv.within hz).1
  have est (z : E3) (hz : z ∈ V) (t : ℝ) (n : ℕ) (hk : n ≤ 5) :
      ‖iteratedFDeriv ℝ n (b.K - CoreZero.fit b.K z) (b.Φ t z)‖ ≤ max A C * b.mass z :=
    (c z (sub hz) _ (mem z hz t) n hk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  refine ⟨V, max A C, hv, ap.trans_le (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro z hz t _ n hk
    exact (a z (sub hz) _ (mem z hz t) n hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  · intro z hz t
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using est z hz t 0 (by decide)
  · intro z hz t
    have he := est z hz t 1 (by decide)
    rw [norm_iteratedFDeriv_one, b.diff_fit z (b.core.extended.action.mem (hu z hz) _)] at he
    exact he
  · intro z hz
    have he := est z hz 0 2 (by decide)
    rw [b.core.extended.action.zero _ (hu z hz), b.norm_two_fit z (hu z hz)] at he
    exact he

end QS.CoreZero.Background
