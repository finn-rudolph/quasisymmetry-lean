module

public import QS.Proofs.ZeroMomentExampleField
import QS.Lib.Vector3
import QS.Proofs.FillingExampleCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! The quartic of `Ψ = ε v²` on `Γ`.

The `n`-th Fréchet derivative on the diagonal is the `n`-th iterated directional derivative
(`iteratedFDeriv_eq_dirD`). For `Ψ = ε v²` with `v = dv = 0` at `x`,
`D⁴Ψ(x)[d⁴] = 6 ε (D²v(x)[d, d])²` (`quartic_prim`). -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample
open scoped ContDiff

/-- The directional derivative `D_d f`. -/
noncomputable def dirD (d : E3) (f : E3 → ℝ) : E3 → ℝ := fun y => fderiv ℝ f y d

theorem dirD_smooth {S : Set E3} (hS : IsOpen S) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (d : E3) : ContDiffOn ℝ ∞ (dirD d f) S :=
  (hf.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem dirD_congr {S : Set E3} (hS : IsOpen S) {f g : E3 → ℝ} (h : ∀ y ∈ S, f y = g y)
    (d : E3) {y : E3} (hy : y ∈ S) : dirD d f y = dirD d g y := by
  unfold dirD
  have he : f =ᶠ[nhds y] g := Filter.eventually_of_mem (hS.mem_nhds hy) h
  rw [he.fderiv_eq]

theorem dirD_of_hasFDerivAt {f : E3 → ℝ} {f' : E3 →L[ℝ] ℝ} {y : E3} (h : HasFDerivAt f f' y)
    (d : E3) : dirD d f y = f' d := by
  unfold dirD; rw [h.fderiv]

/-- On the diagonal, the iterated Fréchet derivative is the iterated directional derivative. -/
theorem iteratedFDeriv_eq_dirD {S : Set E3} (hS : IsOpen S) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (d : E3) (n : ℕ) :
    ∀ y ∈ S, iteratedFDeriv ℝ n f y (fun _ => d) = (dirD d)^[n] f y := by
  induction n with
  | zero => intro y _; rfl
  | succ n ih =>
    intro y hy
    rw [iteratedFDeriv_succ_apply_left, Function.iterate_succ_apply']
    have hA : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y :=
      (hf.contDiffAt (hS.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n))
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E3) ℝ (fun _ => d)
    have hL : HasFDerivAt (fun z => iteratedFDeriv ℝ n f z (fun _ => d))
        (L.comp (fderiv ℝ (iteratedFDeriv ℝ n f) y)) y :=
      L.hasFDerivAt.comp y hA.hasFDerivAt
    have h1 : fderiv ℝ (iteratedFDeriv ℝ n f) y d (Fin.tail fun _ => d) =
        fderiv ℝ (fun z => iteratedFDeriv ℝ n f z (fun _ => d)) y d := by
      rw [hL.fderiv]; rfl
    rw [h1]
    exact dirD_congr hS ih d hy

theorem fderiv_apply_eq_dirD (f : E3 → ℝ) (y d : E3) : fderiv ℝ f y d = dirD d f y := rfl

theorem hasFDerivAt_of_smooth {S : Set E3} (hS : IsOpen S) {g : E3 → ℝ}
    (hg : ContDiffOn ℝ ∞ g S) {y : E3} (hy : y ∈ S) : HasFDerivAt g (fderiv ℝ g y) y :=
  ((hg.contDiffAt (hS.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

/-- `D⁴(ε v²)[d⁴] = 6 ε (D²v[d, d])²` where `v` and `dv` vanish. -/
theorem quartic_prim {S : Set E3} (hS : IsOpen S) {v : E3 → ℝ} (hv : ContDiffOn ℝ ∞ v S)
    (ε : ℝ) (d : E3) {x : E3} (hx : x ∈ S) (h0 : v x = 0) (h1 : fderiv ℝ v x = 0) :
    iteratedFDeriv ℝ 4 (fun y => ε * v y ^ 2) x (fun _ => d) =
      6 * ε * (fderiv ℝ (fderiv ℝ v) x d d) ^ 2 := by
  have s1 := dirD_smooth hS hv d
  have s2 := dirD_smooth hS s1 d
  have s3 := dirD_smooth hS s2 d
  have S1 : ∀ y ∈ S, dirD d (fun y => ε * v y ^ 2) y = 2 * ε * (v y * dirD d v y) := by
    intro y hy
    rw [dirD_of_hasFDerivAt (((hasFDerivAt_of_smooth hS hv hy).pow 2).const_mul ε)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, fderiv_apply_eq_dirD]
    push_cast; ring
  have S2 : ∀ y ∈ S, (dirD d)^[2] (fun y => ε * v y ^ 2) y =
      2 * ε * (dirD d v y * dirD d v y + v y * dirD d (dirD d v) y) := by
    intro y hy
    have D : HasFDerivAt (fun y => 2 * ε * (v y * dirD d v y)) _ y :=
      ((hasFDerivAt_of_smooth hS hv hy).mul (hasFDerivAt_of_smooth hS s1 hy)).const_mul (2 * ε)
    rw [Function.iterate_succ_apply', Function.iterate_one, dirD_congr hS S1 d hy,
      dirD_of_hasFDerivAt D]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      fderiv_apply_eq_dirD]
    ring
  have S3 : ∀ y ∈ S, (dirD d)^[3] (fun y => ε * v y ^ 2) y =
      2 * ε * (3 * (dirD d v y * dirD d (dirD d v) y) + v y * dirD d (dirD d (dirD d v)) y) := by
    intro y hy
    have D : HasFDerivAt (fun y => 2 * ε * (dirD d v y * dirD d v y +
        v y * dirD d (dirD d v) y)) _ y :=
      (((hasFDerivAt_of_smooth hS s1 hy).mul (hasFDerivAt_of_smooth hS s1 hy)).add ((hasFDerivAt_of_smooth hS hv hy).mul (hasFDerivAt_of_smooth hS s2 hy))).const_mul (2 * ε)
    rw [Function.iterate_succ_apply', dirD_congr hS S2 d hy, dirD_of_hasFDerivAt D]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      fderiv_apply_eq_dirD]
    ring
  have S4 : ∀ y ∈ S, (dirD d)^[4] (fun y => ε * v y ^ 2) y =
      2 * ε * (3 * (dirD d (dirD d v) y * dirD d (dirD d v) y) +
        4 * (dirD d v y * dirD d (dirD d (dirD d v)) y) +
        v y * dirD d (dirD d (dirD d (dirD d v))) y) := by
    intro y hy
    have D : HasFDerivAt (fun y => 2 * ε * (3 * (dirD d v y * dirD d (dirD d v) y) +
        v y * dirD d (dirD d (dirD d v)) y)) _ y :=
      ((((hasFDerivAt_of_smooth hS s1 hy).mul (hasFDerivAt_of_smooth hS s2 hy)).const_mul 3).add
        ((hasFDerivAt_of_smooth hS hv hy).mul (hasFDerivAt_of_smooth hS s3 hy))).const_mul (2 * ε)
    rw [Function.iterate_succ_apply', dirD_congr hS S3 d hy, dirD_of_hasFDerivAt D]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      nsmul_eq_mul, fderiv_apply_eq_dirD]
    push_cast
    ring
  have hsm : ContDiffOn ℝ ∞ (fun y => ε * v y ^ 2) S := contDiffOn_const.mul (hv.pow 2)
  rw [iteratedFDeriv_eq_dirD hS hsm d 4 x hx, S4 x hx, h0]
  have hv1 : dirD d v x = 0 := by show fderiv ℝ v x d = 0; rw [h1]; rfl
  have hv2 : dirD d (dirD d v) x = fderiv ℝ (fderiv ℝ v) x d d := by
    show fderiv ℝ (fun y => fderiv ℝ v y d) x d = _
    have hDv : DifferentiableAt ℝ (fderiv ℝ v) x :=
      ((hv.fderiv_of_isOpen hS (m := ∞) (by simp)).contDiffAt (hS.mem_nhds hx)).differentiableAt
        (by simp)
    rw [fderiv_clm_apply hDv (differentiableAt_const d)]
    simp
  rw [hv1, hv2]
  ring

end QS.ZeroMomentExample
