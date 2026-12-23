module

public import QS.Lib.RankDiskReconstructShear
public import QS.Lib.RankDiskReconstructJet
public import QS.Defs.PhysicalRankOneRows
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import Mathlib.Tactic.Ring

/-! The potential of the recurrence is the jet of the actual `H` in the moving variables.

`data.potential` is `H` through degree five with `y = z - s x` substituted. On the actual disk
its coefficients are the jets of `H ∘ unshear` through degree five (`jet_potential`). This is
the place where `hdiag` (`jet H 1 1 = 0`) enters the reconstruction: the potential in the
recurrence has no `x y` term. The constant and linear jets vanish by `H_zero` and `critical`
(`jet_H_zero_zero`, `jet_H_one_zero`, `jet_H_zero_one`).

The evaluation `evalAt l` of the axial coefficient functions at `l` turns a `Poly` into a real
binary polynomial with the same coefficients (`rcf_evalAt`); `jet_shear` then compares the jets
with the Taylor polynomial of `H` with `y = z - s x` substituted. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-! ### Evaluation of the axial coefficients -/

/-- The evaluation of the axial coefficient functions at `l`. -/
def evalAt (l : ℝ) : Poly →+* RPoly := MvPolynomial.map (Pi.evalRingHom (fun _ : ℝ => ℝ) l)

theorem rcf_evalAt (l : ℝ) (P : Poly) (i j : ℕ) : rcf (evalAt l P) i j = coeff P i j l := by
  simp [rcf, evalAt, coeff, MvPolynomial.coeff_map]

theorem evalAt_u (l : ℝ) : evalAt l u = X 0 := by simp [evalAt, u]

theorem evalAt_v (l : ℝ) : evalAt l v = X 1 := by simp [evalAt, v]

theorem evalAt_axial (l : ℝ) (f : ℝ → ℝ) : evalAt l (axial f) = C (f l) := by
  simp [evalAt, axial]

theorem evalAt_scalar (l r : ℝ) : evalAt l (scalar r) = C r := by
  simp [scalar, evalAt_axial]

/-! ### Low jets of `H` -/

theorem jet_eval_zero (F : ℝ × ℝ → ℝ) : BoozerDisk.jet F 0 0 = F ((0 : ℝ), (0 : ℝ)) := by
  simp [BoozerDisk.jet]

theorem jet_H_zero_zero (hd : IsStrengthDisk V B p d) : BoozerDisk.jet d.H 0 0 = 0 := by
  rw [jet_eval_zero]
  exact hd.H_zero

theorem jet_H_one_zero (hd : IsStrengthDisk V B p d) : BoozerDisk.jet d.H 1 0 = 0 := by
  have h := jet_du (base_isOpen d) (zero_mem_base' hd) hd.H_smooth 0 0
  rw [jet_eval_zero] at h
  have hc : fderiv ℝ d.H ((0 : ℝ), (0 : ℝ)) = 0 := hd.critical
  rw [hc] at h
  simpa using h.symm

theorem jet_H_zero_one (hd : IsStrengthDisk V B p d) : BoozerDisk.jet d.H 0 1 = 0 := by
  have h := jet_dv (base_isOpen d) (zero_mem_base' hd) hd.H_smooth 0 0
  rw [jet_eval_zero] at h
  have hc : fderiv ℝ d.H ((0 : ℝ), (0 : ℝ)) = 0 := hd.critical
  rw [hc] at h
  simpa using h.symm

/-! ### The potential -/

theorem monomial_two (i j : ℕ) (c : ℝ) :
    (monomial (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) c : RPoly) =
      C c * X 0 ^ i * X 1 ^ j := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul]
  simp

theorem taylor_eq_sum (G : ℝ × ℝ → ℝ) (N : ℕ) :
    taylor G N = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      if i + j ≤ N then C (BoozerDisk.jet G i j) * X 0 ^ i * X 1 ^ j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact monomial_two i j _
  · rfl

theorem shearHom_C (s c : ℝ) : shearHom s (C c) = C c := by simp [shearHom]

theorem Icc_four_five : Finset.Icc 4 5 = ({4, 5} : Finset ℕ) := by decide

/-- At each longitude the potential is the substituted Taylor polynomial of `H`. -/
theorem evalAt_potential (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    (l : ℝ) : evalAt l d.data.potential = shearHom (d.tilt l) (taylor d.H 5) := by
  have e2 : ∀ x : ℝ, 2 * x / 2 = x := fun x => by ring
  have e6 : ∀ x : ℝ, 6 * x / 6 = x := fun x => by ring
  rw [taylor_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Data.potential, Icc_four_five, Finset.sum_pair (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Disk.data, Disk.profile, map_add, map_mul, map_sub, map_pow, evalAt_u, evalAt_v,
    evalAt_axial, evalAt_scalar, shearHom_C, shearHom_X0, shearHom_X1, e2, e6, jet_H_zero_zero hd,
    jet_H_one_zero hd, jet_H_zero_one hd, hdiag]
  norm_num
  simp only [shearHom_X0, shearHom_X1]
  ring

/-- **The potential link.** The potential of the recurrence is the jet of `H ∘ unshear` through
degree five. -/
theorem jet_potential (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    HighOrder 6 (jetPoly (d.H ∘ d.unshear) 5 - d.data.potential) :=
  highOrder_of_cf fun i j hij => by
    rw [cf_sub, cf_jetPoly_of_le _ (by omega)]
    funext l
    have hs := jet_shear (d.tilt l) (base_isOpen d) (zero_mem_base' hd) 5 d.H hd.H_smooth i j
      (by omega)
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [← rcf_evalAt, evalAt_potential hd hdiag l, ← hs]
    exact sub_self _

end

end QS.RankDisk
