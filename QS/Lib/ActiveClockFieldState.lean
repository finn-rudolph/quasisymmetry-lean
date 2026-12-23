module

public import QS.Lib.ActiveClockFieldModes
import QS.Lib.TaylorFieldReal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Taylor equations of the shifted state and the Riccati implication for torsion. -/

public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField Filter Topology
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem x_eq (d : PressureData) (s : ℝ) :
    taylorAt d.x s = -HahnSeries.C (d.profiles.n : ℂ) * taylorAt d.σ s := by
  unfold PressureData.x
  rw [taylor_const_mul, Complex.ofReal_neg, map_neg]

theorem pD_eq (hr : d.RegularOn J) (hs : s ∈ J) :
    taylorAt d.pD s = derivative ℂ (taylorAt d.k s) / taylorAt d.k s + taylorAt d.x s := by
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have hn := (hr.positive s hs).ne'
  have hx : ContDiffAt ℝ ∞ d.x s :=
    contDiffAt_const.mul (hr.tilt.contDiffAt (hr.isOpen.mem_nhds hs))
  have hq : ContDiffAt ℝ ∞ (fun l => deriv d.k l / d.k l) s := (contDiffAt_deriv hk).div hk hn
  unfold PressureData.pD
  rw [taylor_add hq hx,
    taylor_div (contDiffAt_deriv hk) hk hn, taylor_deriv]

theorem Yc_eq (hr : d.RegularOn J) (hs : s ∈ J) :
    taylorAt d.Yc s = taylorAt d.τ s - HahnSeries.C (d.profiles.I₂ : ℂ) +
      HahnSeries.C (d.profiles.n : ℂ) / (taylorAt d.k s) ^ 2 := by
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have ht := hr.torsion.contDiffAt (hr.isOpen.mem_nhds hs)
  have hn := pow_ne_zero 2 (hr.positive s hs).ne'
  have hq : ContDiffAt ℝ ∞ (fun l => d.profiles.n / d.k l ^ 2) s :=
    contDiffAt_const.div (hk.pow 2) hn
  unfold PressureData.Yc PressureData.kSq
  rw [taylor_add (ht.sub contDiffAt_const) hq,
    taylor_sub ht contDiffAt_const, taylor_div contDiffAt_const (hk.pow 2) hn,
    taylor_const, taylor_const, taylor_pow hk]

theorem Gc_eq (hr : d.RegularOn J) (hs : s ∈ J) :
    taylorAt d.Gc s = taylorAt d.pD s ^ 2 + taylorAt d.Yc s ^ 2 := by
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have ht := hr.torsion.contDiffAt (hr.isOpen.mem_nhds hs)
  have hn := (hr.positive s hs).ne'
  have hp : ContDiffAt ℝ ∞ d.pD s :=
    ((contDiffAt_deriv hk).div hk hn).add
      (contDiffAt_const.mul (hr.tilt.contDiffAt (hr.isOpen.mem_nhds hs)))
  have hY : ContDiffAt ℝ ∞ d.Yc s :=
    (ht.sub contDiffAt_const).add (contDiffAt_const.div (hk.pow 2) (pow_ne_zero _ hn))
  unfold PressureData.Gc
  rw [taylor_add (hp.pow 2) (hY.pow 2), taylor_pow hp, taylor_pow hY]

/-- Reality is used for the entire series, even when the constant term vanishes. -/
theorem zero_norm (hr : d.RegularOn J) (hs : s ∈ J) (h : taylorAt d.Gc s = 0) :
    taylorAt d.pD s = 0 ∧ taylorAt d.Yc s = 0 := by
  rw [Gc_eq hr hs, taylor_real, taylor_real] at h
  have he := not_not.mp (mt realToLaurent_sq_add_sq_ne_zero (not_not.mpr h))
  rw [taylor_real, taylor_real, he.1, he.2, map_zero]
  exact ⟨rfl, rfl⟩

theorem riccati (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r) :
    2 * taylorAt d.τ s + taylorAt d.k s ^ 2 * derivative ℂ (taylorAt d.σ s) +
      HahnSeries.C (d.profiles.n : ℂ) * ((taylorAt d.k s ^ 2)⁻¹ +
      taylorAt d.k s ^ 2 * (1 + taylorAt d.σ s ^ 2)) = 2 * HahnSeries.C (d.profiles.I₂ : ℂ) := by
  have hk := hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)
  have ht := hr.torsion.contDiffAt (hr.isOpen.mem_nhds hs)
  have hu := hr.tilt.contDiffAt (hr.isOpen.mem_nhds hs)
  have hn := pow_ne_zero 2 (hr.positive s hs).ne'
  have h1 := (contDiffAt_const (c := (2 : ℝ))).mul ht
  have h2 := (hk.pow 2).mul (contDiffAt_deriv hu)
  have h3 := (contDiffAt_const (c := (1 : ℝ))).add (hu.pow 2)
  have hi : ContDiffAt ℝ ∞ (fun l => (d.k l ^ 2)⁻¹) s := (hk.pow 2).inv hn
  have h4 := hi.add ((hk.pow 2).mul h3)
  have h5 := (contDiffAt_const (c := d.profiles.n)).mul h4
  have e := h.1
  unfold PressureData.kSq at e
  rw [taylor_sub ((h1.add h2).add h5) contDiffAt_const, sub_eq_zero,
    taylor_add (h1.add h2) h5, taylor_add h1 h2, taylor_const_mul, taylor_const_mul,
    taylor_mul (hk.pow 2) (contDiffAt_deriv hu), taylor_deriv,
    taylor_add hi ((hk.pow 2).mul h3), taylor_inv (hk.pow 2) hn,
    taylor_mul (hk.pow 2) h3, taylor_add contDiffAt_const (hu.pow 2),
    taylor_pow hu, taylor_const, taylor_const, taylor_pow hk] at e
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, map_mul,
    map_ofNat, map_one] using e

theorem tau_mem {E : IntermediateField ℂ ℂ⸨X⸩} (hr : d.RegularOn J) (hs : s ∈ J)
    (h : TaylorRowsThrough d s r) (hk : taylorAt d.k s ∈ E) (hu : taylorAt d.σ s ∈ E)
    (hdu : derivative ℂ (taylorAt d.σ s) ∈ E) : taylorAt d.τ s ∈ E := by
  have ht := riccati hr hs h
  rw [← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq] at ht
  have h2 : (2 : ℂ⸨X⸩) ∈ E := ofNat_mem E 2
  have hk2 := pow_mem hk 2
  have hmt : 2 * taylorAt d.τ s ∈ E := by
    rw [ht]
    exact E.sub_mem (E.sub_mem (E.mul_mem h2 (C_mem E _))
      (E.mul_mem (C_mem E _) (E.add_mem (E.inv_mem hk2)
        (E.mul_mem hk2 (E.add_mem E.one_mem (pow_mem hu 2)))))) (E.mul_mem hk2 hdu)
  simpa only [mul_div_cancel_left₀ _ two_ne] using E.div_mem hmt h2

/-- Torsion follows from tilt by separability and just the Taylor Riccati residual. -/
theorem tau_algebraic (hr : d.RegularOn J) (hs : s ∈ J) (h : TaylorRowsThrough d s r)
    (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s)) :
    IsAlgebraic (d.curvatureClockField s) (taylorAt d.τ s) := by
  let A := d.curvatureClockField s
  have hm : taylorAt d.σ s ∈ algebraicClosure A ℂ⸨X⸩ := mem_algebraicClosure_iff.mpr hu
  have hk := algebraic_of_mem (curvature_le d s (k_mem d s))
  exact mem_algebraicClosure_iff.mp (tau_mem (E := (algebraicClosure A ℂ⸨X⸩).restrictScalars ℂ)
    hr hs h (mem_algebraicClosure_iff.mpr hk) hm
    (laurentD.closure_mem (curvatureClock_D_mem d s) _ hm))

end QS.ActiveClock
