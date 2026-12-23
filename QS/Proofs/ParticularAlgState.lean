module

public import QS.Proofs.ParticularAlgArc
public import QS.Lib.ParticularAlgDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! From the norm, radial coordinate and tilt to the eight jets. All
Taylor identities here apply already to smooth data. -/

public section

namespace QS.ParticularAlg

open LaurentSeries TaylorField Pressure PressureRowModel Filter Topology
open scoped ContDiff

variable {s : ℝ} {f g : ℝ → ℝ} {d : PressureData} {J : Set ℝ}

theorem taylor_congr (h : f =ᶠ[𝓝 s] g) : taylorAt f s = taylorAt g s := by
  rw [taylor_eq, taylor_eq, taylorSeries_congr h]

theorem taylor_mul (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun l => f l * g l) s = taylorAt f s * taylorAt g s := by
  simp only [taylor_eq, taylorSeries_mul hf hg, map_mul]

theorem taylor_add (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun l => f l + g l) s = taylorAt f s + taylorAt g s := by
  simp only [taylor_eq, taylorSeries_add hf hg, map_add]

theorem taylor_sub (hf : ContDiffAt ℝ ∞ f s) (hg : ContDiffAt ℝ ∞ g s) :
    taylorAt (fun l => f l - g l) s = taylorAt f s - taylorAt g s := by
  simp only [taylor_eq, taylorSeries_sub hf hg, map_sub]

theorem taylor_pow (hf : ContDiffAt ℝ ∞ f s) (m : ℕ) :
    taylorAt (fun l => f l ^ m) s = taylorAt f s ^ m := by
  simp only [taylor_eq, taylorSeries_pow hf, map_pow]

theorem taylor_inv (hf : ContDiffAt ℝ ∞ f s) (h0 : f s ≠ 0) :
    taylorAt (fun l => (f l)⁻¹) s = (taylorAt f s)⁻¹ := by
  simp only [taylor_eq, taylorSeries_inv hf h0]
  exact realToLaurent_inv (by simpa using h0)

theorem taylor_x (hr : d.RegularOn J) (hs : s ∈ J) :
    taylorAt d.x s = algebraMap ℂ ℂ⸨X⸩ ((-d.profiles.n : ℝ) : ℂ) * taylorAt d.σ s := by
  unfold PressureData.x
  rw [taylor_mul contDiffAt_const (hr.tilt.contDiffAt (hr.isOpen.mem_nhds hs)), taylor_const]

theorem taylor_Gc (hr : d.RegularOn J) (hs : s ∈ J) :
    taylorAt d.Gc s = taylorAt d.pD s ^ 2 + taylorAt d.Yc s ^ 2 := by
  have hJ := hr.isOpen.mem_nhds hs
  have hp := (contDiffOn_pD hr).contDiffAt hJ
  have hY := (contDiffOn_Yc hr).contDiffAt hJ
  unfold PressureData.Gc
  rw [taylor_add (hp.pow 2) (hY.pow 2), taylor_pow hp, taylor_pow hY]

theorem taylor_k_rate (hr : d.RegularOn J) (hs : s ∈ J) :
    derivative ℂ (taylorAt d.k s) =
      taylorAt d.k s * (taylorAt d.pD s - taylorAt d.x s) := by
  have hJ := hr.isOpen.mem_nhds hs
  have hp := (contDiffOn_pD hr).contDiffAt hJ
  have hx := (contDiffOn_x hr).contDiffAt hJ
  have h : deriv d.k =ᶠ[𝓝 s] fun l => d.k l * (d.pD l - d.x l) :=
    eventuallyEq_of_mem hJ fun _ hl => deriv_k_eq hr hl
  rw [← taylor_deriv, taylor_congr h, taylor_mul (hr.curvature.contDiffAt hJ) (hp.sub hx),
    taylor_sub hp hx]

/-- No extra algebraicity tests on either first or second derivatives. -/
theorem lower_of_three (hr : d.RegularOn J) (hs : s ∈ J)
    (hG : taylorAt d.Gc s ∈ alg (taylorAt d.k s))
    (hp : taylorAt d.pD s ∈ alg (taylorAt d.k s))
    (hx : taylorAt d.x s ∈ alg (taylorAt d.k s)) : d.LowerAlgebraicAt s := by
  let k := taylorAt d.k s
  have hY : taylorAt d.Yc s ∈ alg k := by
    apply sq_mem
    rw [taylor_Gc hr hs] at hG
    simpa using sub_mem hG (pow_mem hp 2)
  have hσ : taylorAt d.σ s ∈ alg k := by
    have hn : algebraMap ℂ ℂ⸨X⸩ ((-d.profiles.n : ℝ) : ℂ) ≠ 0 := by
      exact map_ne_zero_iff _ (algebraMap ℂ ℂ⸨X⸩).injective |>.mpr
        (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hr.transverse))
    rw [taylor_x hr hs] at hx
    have h := div_mem hx (const_mem k ((-d.profiles.n : ℝ) : ℂ))
    rwa [mul_div_cancel_left₀ _ hn] at h
  have hD : derivative ℂ k ∈ alg k := by
    rw [show derivative ℂ k = _ from taylor_k_rate hr hs]
    exact mul_mem (self_mem k) (sub_mem hp hx)
  have hd : ∀ {u : ℝ → ℝ}, taylorAt u s ∈ alg k → taylorAt (deriv u) s ∈ alg k := by
    intro u hu
    rw [taylor_deriv]
    exact deriv_mem hD hu
  intro i
  apply mem_algebraicClosure_iff.mp
  fin_cases i
  · exact self_mem k
  · exact hσ
  · exact hp
  · exact hY
  · exact hd hp
  · exact hd hY
  · exact hd (hd hp)
  · exact hd (hd hY)

end QS.ParticularAlg
