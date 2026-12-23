module

public import QS.Lib.ActiveClockFieldSpecialize
public import QS.Lib.ActiveClockFieldPilot
public import QS.Lib.ActiveClockFieldRates
import Mathlib.Tactic.Ring

/-!
# Transcendental tilt forces constant curvature and algebraic Y over Fₖ

Use the cubic term and differentiate the remaining quadratic coefficient with respect to Y.
This also treats constant curvature, without needing the sextic coefficient of Q₃.
-/

public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem taylor_second {f : ℝ → ℝ} (s : ℝ) :
    taylorAt (deriv^[2] f) s = derivative ℂ (derivative ℂ (taylorAt f s)) := by
  rw [show deriv^[2] f = deriv (deriv f) by rfl, taylor_deriv, taylor_deriv]

theorem jet_k_inv (hr : d.RegularOn J) (hs : s ∈ J) :
    jetVars d s 1 = (taylorAt d.k s)⁻¹ :=
  taylor_inv (hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)) (hr.positive s hs).ne'

theorem jet_const (E : IntermediateField ℂ ℂ⸨X⸩) (d : PressureData) (s : ℝ)
    (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) : jetVars d s i ∈ E := by
  unfold jetVars PressureRowModel.vars
  split <;> first | omega | rw [taylor_const]; exact C_mem E _

theorem q2_params (hr : d.RegularOn J) (hs : s ∈ J)
    {E : IntermediateField ℂ ℂ⸨X⸩} (hk : taylorAt d.k s ∈ E)
    (i : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ 25 ≤ i) : jetVars d s i ∈ E := by
  rcases hi with rfl | rfl | hi
  · exact hk
  · rw [jet_k_inv hr hs]
    exact E.inv_mem hk
  · exact jet_const _ _ _ i (by omega)

theorem q2_rest (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    {E : IntermediateField ℂ ℂ⸨X⸩} (hle : d.curvatureClockField s ≤ E)
    (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hy : taylorAt d.Yc s ∈ E) :
    ∀ i ∈ [0, 1, 2, 12, 13, 14, 19, 20, 25, 26, 27, 35, 37], jetVars d s i ∈ E := by
  have hclock : d.clockField s ≤ d.curvatureClockField s :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin ℂ _ (Set.mem_insert _ _)))
  have hpair := modes_mem hr hc hs (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  by_cases hp : i = 0 ∨ i = 1 ∨ i = 2 ∨ 25 ≤ i
  · exact q2_params hr hs (hle (curvature_le d s (k_mem d s))) _ hp
  rcases (show i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 19 ∨ i = 20 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact hy
  · change taylorAt (deriv d.Yc) s ∈ E
    rw [taylor_deriv]
    exact hd _ hy
  · change taylorAt (deriv^[2] d.Yc) s ∈ E
    rw [taylor_second]
    exact hd _ (hd _ hy)
  · exact hle (hclock hpair.1)
  · exact hle (hclock hpair.2)

theorem q2_motion (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (he : PilotEquations d s)
    {E : IntermediateField ℂ ℂ⸨X⸩} (hle : d.curvatureClockField s ≤ E)
    (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hy : taylorAt d.Yc s ∈ E)
    (hx : Transcendental E (taylorAt d.x s)) :
    derivative ℂ (taylorAt d.k s) = 0 ∧ IsAlgebraic (d.curvatureField s) (taylorAt d.Yc s) := by
  let A := d.curvatureField s
  let k := taylorAt d.k s
  let ν := (HahnSeries.C (d.profiles.n : ℂ) : ℂ⸨X⸩)
  let P := derivative ℂ k / k
  let m := 2 * ν / k ^ 2
  let b := ν ^ 2 * (1 - (k ^ 4)⁻¹)
  let c := b + m * taylorAt d.Yc s
  let R := derivative ℂ P + c
  let S := derivative ℂ (derivative ℂ P) + derivative ℂ c
  have hle' := (curvature_le d s).trans hle
  have hk : k ∈ A := k_mem d s
  have hν : ν ∈ A := C_mem A _
  have hp : P ∈ A := A.div_mem (curvature_D_mem d s _ hk) hk
  have hm : m ∈ A := A.div_mem (A.mul_mem (ofNat_mem A 2) hν) (pow_mem hk _)
  have hb : b ∈ A := A.mul_mem (pow_mem hν _) (A.sub_mem A.one_mem (A.inv_mem (pow_mem hk _)))
  have hcm : c ∈ E := E.add_mem (hle' hb) (E.mul_mem (hle' hm) hy)
  have hdp := curvature_D_mem d s _ hp
  have hR : R ∈ E := E.add_mem (hle' hdp) hcm
  have hS : S ∈ E := E.add_mem (hd _ (hle' hdp)) (hd _ hcm)
  have dx : derivative ℂ (taylorAt d.x s) = taylorAt d.x s ^ 2 + c := by
    rw [D_x hr hs h]
    unfold c b m ν k
    ring
  have h6 : jetVars d s 6 = R + jetVars d s 4 ^ 2 := by
    change taylorAt (deriv d.pD) s = R + taylorAt d.x s ^ 2
    rw [taylor_deriv, pD_eq hr hs, map_add, dx]
    change derivative ℂ P + _ = _
    unfold R
    ring
  have h7 : jetVars d s 7 = S + 2 * jetVars d s 4 * (jetVars d s 4 ^ 2 + c) := by
    change taylorAt (deriv^[2] d.pD) s = S + 2 * taylorAt d.x s * (taylorAt d.x s ^ 2 + c)
    rw [taylor_second, pD_eq hr hs, map_add, dx, map_add, map_add, sq, derivative_mul, dx]
    change derivative ℂ (derivative ℂ P) + _ = _
    unfold S
    ring
  obtain ⟨hp0, hq⟩ := x_specialize he.q2 hx (hle' hp) hR hS hcm
    (pD_eq hr hs) h6 h7 (q2_rest hr hc hs hle hd hy)
  refine ⟨(div_eq_zero_iff.mp hp0).resolve_right (taylor_ne_zero (hr.positive s hs).ne'), ?_⟩
  refine y_specialize hq (A.add_mem hdp hb) hb hm ?_ rfl ?_
  · change derivative ℂ P + (b + m * taylorAt d.Yc s) = (derivative ℂ P + b) + m * taylorAt d.Yc s
    rw [add_assoc]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    split_ifs <;> first | omega | exact A.zero_mem | exact q2_params hr hs hk _ (by omega)

end QS.ActiveClock
