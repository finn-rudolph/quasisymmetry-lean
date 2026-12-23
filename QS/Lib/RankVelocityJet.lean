module

public import QS.Lib.RankDiskReconstructComp
import QS.Lib.RankDiskJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation of the transverse jet with respect to longitude.

The slices may depend on longitude. On their open union the joint derivative
in direction `(1, 0)` commutes with each transverse derivative. Induction
using the two jet shifts then gives the result for every coefficient. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure
open scoped ContDiff

noncomputable section

namespace Longitudinal

variable {W : ℝ → Set (ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}

/-- The joint domain of the slices in coordinates `(l,x,z)`. -/
def tube (W : ℝ → Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) := {p | p.2 ∈ W p.1}

/-- Joint directional derivative along a constant vector. -/
def dir (w : ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ F p w

theorem smooth_dir (ho : IsOpen (tube W)) (hF : ContDiffOn ℝ ∞ F (tube W))
    (w : ℝ × ℝ × ℝ) : ContDiffOn ℝ ∞ (dir w F) (tube W) :=
  (hF.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

theorem smooth_slice (hF : ContDiffOn ℝ ∞ F (tube W)) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => F (l, z)) (W l) :=
  hF.comp (f := fun z => (l, z)) (by fun_prop) (fun _ hz => hz)

theorem slice_partial {l : ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ F (l, z))
    (v : ℝ × ℝ) : partialAlong v F (l, z) = dir (0, v) F (l, z) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) l z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have h := hf.hasFDerivAt.comp z hi
  exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v) h.fderiv

private theorem dir_comm (ho : IsOpen (tube W)) (hF : ContDiffOn ℝ ∞ F (tube W))
    (v w : ℝ × ℝ × ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ tube W) :
    dir v (dir w F) p = dir w (dir v F) p := by
  have hf := hF.contDiffAt (ho.mem_nhds hp)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) p :=
    ((hF.fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).contDiffAt
      (ho.mem_nhds hp)).differentiableAt (by simp)
  unfold dir
  rw [fderiv_clm_apply hD (differentiableAt_const _),
    fderiv_clm_apply hD (differentiableAt_const _)]
  simp
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) _ _

variable (ho : IsOpen (tube W)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ W l)

include ho h0 in
private theorem step {i j a b : ℕ} {c : ℝ} (hc : c ≠ 0) (v : ℝ × ℝ)
    (shift : ∀ {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}, IsOpen U → ((0 : ℝ), (0 : ℝ)) ∈ U →
      ContDiffOn ℝ ∞ g U →
      BoozerDisk.jet (fun z => fderiv ℝ g z v) i j = c * BoozerDisk.jet g a b)
    (ih : ∀ G : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G (tube W) → ∀ l,
      HasDerivAt (fun t => BoozerDisk.jet (fun z => G (t, z)) i j)
        (BoozerDisk.jet (fun z => dir (1, 0) G (l, z)) i j) l)
    (hF : ContDiffOn ℝ ∞ F (tube W)) (l : ℝ) :
    HasDerivAt (fun t => BoozerDisk.jet (fun z => F (t, z)) a b)
      (BoozerDisk.jet (fun z => dir (1, 0) F (l, z)) a b) l := by
  have hW (t : ℝ) : IsOpen (W t) := ho.preimage (f := fun z => (t, z)) (by fun_prop)
  have hshift (G : ℝ × ℝ × ℝ → ℝ) (hG : ContDiffOn ℝ ∞ G (tube W)) (t : ℝ) :
      BoozerDisk.jet (fun z => G (t, z)) a b =
        BoozerDisk.jet (fun z => dir (0, v) G (t, z)) i j / c := by
    rw [eq_div_iff hc, mul_comm, ← shift (hW t) (h0 t) (smooth_slice hG t)]
    apply jet_congr (hW t) (h0 t)
    intro z hz
    exact slice_partial ((hG.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) v
  rw [funext (hshift F hF), hshift _ (smooth_dir ho hF _) l]
  have hcomm : Set.EqOn (fun z => dir (0, v) (dir (1, 0) F) (l, z))
      (fun z => dir (1, 0) (dir (0, v) F) (l, z)) (W l) :=
    fun _ hz => dir_comm ho hF _ _ hz
  rw [jet_congr (hW l) (h0 l) hcomm]
  exact (ih _ (smooth_dir ho hF _) l).div_const c

include ho h0 in
/-- At fixed moving coordinates the longitude derivative passes through every jet. -/
theorem hasDerivAt_jet (i j : ℕ) (F : ℝ × ℝ × ℝ → ℝ)
    (hF : ContDiffOn ℝ ∞ F (tube W)) (l : ℝ) :
    HasDerivAt (fun t => BoozerDisk.jet (fun z => F (t, z)) i j)
      (BoozerDisk.jet (fun z => dir (1, 0) F (l, z)) i j) l := by
  induction i generalizing F l with
  | succ i ih =>
    exact step ho h0 (c := (i : ℝ) + 1) (by positivity) (1, 0)
      (fun hu hz hg => jet_du hu hz hg i j) ih hF l
  | zero =>
    induction j generalizing F l with
    | succ j ih =>
      exact step ho h0 (c := (j : ℝ) + 1) (by positivity) (0, 1)
        (fun hu hz hg => jet_dv hu hz hg 0 j) ih hF l
    | zero =>
      have hf : DifferentiableAt ℝ F (l, ((0 : ℝ), (0 : ℝ))) :=
        (hF.contDiffAt (ho.mem_nhds (h0 l))).differentiableAt (by simp)
      have hi := (hasDerivAt_id l).prodMk (hasDerivAt_const l ((0 : ℝ), (0 : ℝ)))
      simp only [BoozerDisk.jet, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
        div_one]
      exact hf.hasFDerivAt.comp_hasDerivAt l hi

end Longitudinal

open Longitudinal

/-- Taking the transverse Taylor polynomial commutes with axial differentiation. -/
theorem jetPoly_D {W : ℝ → Set (ℝ × ℝ)} (ho : IsOpen (tube W))
    (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ W l) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (tube W)) (N : ℕ) :
    D (jetPoly F N) = jetPoly (dir (1, 0) F) N :=
  poly_ext fun i j => by
    rw [cf_D, cf_jetPoly, cf_jetPoly]
    split
    · exact funext fun l => (hasDerivAt_jet ho h0 i j F hF l).deriv
    · exact deriv_const' (0 : ℝ)

end

end QS.RankDisk
