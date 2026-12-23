module

public import QS.Proofs.CoreBinormalScalar
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Uniform estimates from the normalized tests. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e : E3} {W Γ : Set E3} {X Y B K : E3 → E3} {p Ψ f g : E3 → ℝ}
    {d : ℕ} {P : Scan x} {r c : ℝ}

theorem compact_circle (hΓ : IsAxisCircle Γ o e r) : IsCompact Γ := by
  have he : Γ = Metric.sphere o r ∩ {v : E3 | inner ℝ (v - o) e = 0} := by
    ext y
    rw [hΓ.2.2]
    simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_sphere, dist_eq_norm, and_comm]
  rw [he]
  exact (isCompact_sphere o r).inter_right
    (isClosed_eq ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)

theorem eventually_ultra {α : Type*} {L : Filter α} {p : α → Prop}
    (h : ∀ u : Ultrafilter α, (u : Filter α) ≤ L → ∀ᶠ z in (u : Filter α), p z) :
    ∀ᶠ z in L, p z :=
  le_principal_iff.mp (le_iff_ultrafilter.mpr fun u hu => le_principal_iff.mpr (h u hu))

/-- If the inequality fails arbitrarily close to Γ for arbitrarily large
constants, normalize g to one along these counterexamples. -/
theorem uniform_domination (hΓ : IsCompact Γ) (hf : ∀ y, 0 ≤ f y)
    (h : ∀ x ∈ Γ, ∀ P : Scan x, P.Reads f 0 → P.Reads g 1 → False) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝ˢ Γ, g y ≤ C * f y := by
  have hev : ∀ᶠ z in (𝓝ˢ Γ) ×ˢ (atTop : Filter ℝ), g z.1 ≤ z.2 * f z.1 := by
    apply hΓ.mem_nhdsSet_prod_of_forall
    intro x hx
    apply eventually_ultra
    intro u hu
    by_contra hn
    have hu' : ∀ᶠ z in (u : Filter (E3 × ℝ)), z.2 * f z.1 < g z.1 :=
      (Ultrafilter.eventually_not.mpr hn).mono fun z hz => lt_of_not_ge hz
    have hT : Tendsto Prod.snd (u : Filter (E3 × ℝ)) atTop := tendsto_snd.mono_left hu
    have hpos := hT.eventually (eventually_gt_atTop (0 : ℝ))
    have hg : ∀ᶠ z in (u : Filter (E3 × ℝ)), 0 < g z.1 :=
      (hu'.and hpos).mono fun z hz => lt_of_le_of_lt (mul_nonneg hz.2.le (hf _)) hz.1
    let F := fun z : E3 × ℝ => (z.1, (g z.1)⁻¹)
    have hnear : Tendsto Prod.fst (Ultrafilter.map F u : Filter (E3 × ℝ)) (𝓝 x) := by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      exact tendsto_fst.mono_left hu
    let Q : Scan x := ⟨Ultrafilter.map F u, hnear⟩
    apply h x hx Q
    · change Tendsto _ (Ultrafilter.map F u : Filter (E3 × ℝ)) _
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp hT)
      · filter_upwards [hg] with z hz
        exact mul_nonneg (inv_pos.mpr hz).le (hf _)
      · filter_upwards [hg, hpos, hu'] with z hz hpos' hlt
        change (g z.1)⁻¹ * f z.1 ≤ z.2⁻¹
        rw [inv_mul_le_iff₀ hz, ← div_eq_mul_inv, le_div_iff₀ hpos', mul_comm]
        exact hlt.le
    · change Tendsto _ (Ultrafilter.map F u : Filter (E3 × ℝ)) _
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hg] with z hz
      exact (inv_mul_cancel₀ hz.ne').symm
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp hev
  obtain ⟨C, hC, hC'⟩ := (hb.and (eventually_gt_atTop 0)).exists
  exact ⟨C, hC', ha.mono fun y hy => hab hy hC⟩

theorem Scan.Reads.abs_zero (h : P.Reads f 0) : P.Reads (fun y => |f y|) 0 :=
  h.of_le (C := 1) (.of_forall fun y => by simp)

theorem Scan.Reads.mono_bound (h : P.Reads f 1) (hg : ∀ y, |g y| ≤ f y) : P.Bounded g := by
  apply Scan.bounded_of_le (C := 2)
  have ht : Tendsto (fun z => |z.2 * f z.1|) (P.u : Filter (E3 × ℝ)) (𝓝 1) := by
    simpa using Tendsto.abs h
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with z hz
  apply le_trans _ (le_of_lt hz)
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hg _).trans (le_abs_self _)) (abs_nonneg _)

@[expose] noncomputable def homogeneous (d : ℕ) (f : E3 → ℝ) (y : E3) :=
  ∑ l : Fin d → Fin 3, |pds (List.ofFn l) f y|

theorem abs_pds_le_homogeneous (f : E3 → ℝ) {l : List (Fin 3)} (hl : l.length = d) (y : E3) :
    |pds l f y| ≤ homogeneous d f y := by
  subst d
  exact (show |pds l f y| = |pds (List.ofFn l.get) f y| by rw [List.ofFn_get]).le.trans
    (Finset.single_le_sum (f := fun k : Fin l.length → Fin 3 => |pds (List.ofFn k) f y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l.get))

theorem scalar_estimate (hS : Setting W B K p) (hΓ : IsAxisCircle Γ o e r)
    (hΓW : Γ ⊆ W) (hc : 0 < c) (fr : ∀ x ∈ Γ, IsKernelFrame B K p Ψ o e r c x) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝ˢ Γ, ∀ l : List (Fin 3), l.length = d + 4 →
      |pds l (varu B K p o e) y| ≤ C * jetNorm (d+3) (varU B K o e) (varV B o e) y := by
  let u := varu B K p o e
  obtain ⟨C, hC, hev⟩ := uniform_domination (g := homogeneous (d+4) u)
    (f := jetNorm (d+3) (varU B K o e) (varV B o e))
    (compact_circle hΓ) (fun _ => jetNorm_nonneg _) (by
      intro x hx P hn ha
      have hb (k : List (Fin 3)) (hk : k.length = d+4) : P.Bounded (pds k u) :=
        ha.mono_bound (abs_pds_le_homogeneous u hk)
      have hv (l : Fin (d+4) → Fin 3) : P.Reads (pds (List.ofFn l) u) 0 := by
        have hh := scalar_vanish hS (hΓW hx) hΓ hx (fr x hx) hc hn hb
          ((List.ofFn l).map unitVec) (by simp)
        unfold Scan.sym at hh
        rw [ds_pds] at hh
        have hh' : P.val (pds (List.ofFn l) u) = 0 := hh
        exact hh' ▸ (show P.Reads (pds (List.ofFn l) u) (P.val (pds (List.ofFn l) u))
          from hb _ (by simp))
      have hz := Scan.reads_sum Finset.univ (fun (l : Fin (d+4) → Fin 3) y =>
        |pds (List.ofFn l) u y|) (fun _ => 0) (fun l _ => (hv l).abs_zero)
      simp only [Finset.sum_const_zero] at hz
      exact zero_ne_one (hz.unique ha))
  exact ⟨C, hC, hev.mono fun y hy l hl => (abs_pds_le_homogeneous _ hl y).trans hy⟩

end QS.CoreBinormal
