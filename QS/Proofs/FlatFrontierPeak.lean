module

public import QS.Proofs.FlatFrontierTrajectory
public import QS.Proofs.FlatFrontierRotationTest
public import QS.Proofs.FlatFrontierHighSum
import Mathlib.Tactic.FinCases

/-! Choose the maximum of U and W on the meridian and compare it to
any observed field component, with at most one lost power of Λ. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq

variable {d : FlatCollar} {G : E3 → E3} {S : Plane → ℝ} {x B : ℝ} {n : ℤ}

theorem field_le (hn : n ≠ 0) (t : ℝ) (i : Fin 3) :
    ‖field d i n (x,t)‖ ≤ ‖modeRoot n‖ * ‖(orbit d G S n x).U t‖ := by
  let f := (orbit d G S n x).U t
  have he (j : Fin 6) : ‖f j‖ ≤ ‖f‖ := norm_le_pi_norm f j
  have hh (j : Fin 6) : ‖f j * modeRoot n‖ ≤ ‖modeRoot n‖ * ‖f‖ := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
  fin_cases i
  · exact (he 0).trans (le_mul_of_one_le_left (norm_nonneg _) (root_ge hn))
  · have H : f 1 * modeRoot n = field d 1 n (x,t) := div_mul_cancel₀ _ (root_ne hn)
    exact H ▸ hh 1
  · have H : f 2 * modeRoot n = field d 2 n (x,t) := div_mul_cancel₀ _ (root_ne hn)
    exact H ▸ hh 2

theorem peak (hv : d.Valid) (hn : n ≠ 0) {ε : ℝ} (hx : x ∈ Icc 0 ε)
    (hu : SmoothPeriod ε d.L (d.obsU G n)) (hw : SmoothPeriod ε d.L (slow d G n))
    {i : Fin 3} {t : ℝ} (ha : field d i n (x,t) ≠ 0) :
    ∃ B, Peak (orbit d G S n x) B := by
  let f := orbit d G S n x
  let g (m) := max ‖f.U m‖ ‖f.W m‖
  have hc : Continuous g := (hu.along hx).continuous.norm.max (hw.along hx).continuous.norm
  have hp : Function.Periodic g d.L := fun m => by
    unfold g
    simp only [f,orbit,hu.at_level hx m,hw.at_level hx m]
  obtain ⟨z,_,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv.length.le) hc.continuousOn
  have h (m : ℝ) : g m ≤ g z := by
    obtain ⟨b,hb,hb'⟩ := hp.exists_mem_Ico₀ hv.length m
    rw [hb']
    exact he (Ico_subset_Icc_self hb)
  have h1 (m) : ‖f.U m‖ ≤ g z := (le_max_left _ _).trans (h m)
  have h2 (m) : ‖f.W m‖ ≤ g z := (le_max_right _ _).trans (h m)
  refine ⟨g z,?_,h1,h2,z,le_max_iff.mp le_rfl⟩
  have hh := (norm_pos_iff.mpr ha).trans_le (field_le (d := d) (G := G) (S := S) (x := x) hn t i)
  exact (pos_of_mul_pos_right hh (norm_nonneg _)).trans_le (h1 t)

theorem large (q : Sample d) : Tendsto (fun i => ‖modeRoot (q.n i)‖) atTop atTop := by
  simp only [norm_root]
  exact Real.tendsto_sqrt_atTop.comp q.large

end QS.FrontierOrbit
