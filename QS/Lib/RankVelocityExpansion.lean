module

public import QS.Lib.RankVelocityFrame
public import QS.Lib.RankDiskReconstructForce
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskChange
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Taylor comparison for the moving transport operator.

Bundle smoothness on each open slice with the comparison of the polynomial
and the Taylor coefficients. Transverse differentiation consumes one degree.
Only the longitude term of the transport operator needs joint smoothness. -/

@[expose] public section

namespace QS.RankDisk.Velocity

open QS.RankOne QS.Pressure Longitudinal
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}
variable {P Q : Poly} {F G : ℝ × ℝ × ℝ → ℝ} {N : ℕ}

/-- A smooth function on each slice with polynomial representative through degree `N`. -/
structure Expansion (d : RankOne.Disk) (N : ℕ) (P : Poly) (F : ℝ × ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (shearBase d l)
  agree : HighOrder (N + 1) (P - jetPoly F N)

namespace Expansion

variable (hd : IsStrengthDisk V B p d)

include hd in
theorem add (h : Expansion d N P F) (g : Expansion d N Q G) :
    Expansion d N (P + Q) (fun x => F x + G x) := by
  refine ⟨fun l => (h.smooth l).add (g.smooth l), ?_⟩
  rw [jetPoly_add shearBase_isOpen (zero_mem_shearBase hd) h.smooth g.smooth]
  convert h.agree.add g.agree using 1
  ring

include hd in
theorem sub (h : Expansion d N P F) (g : Expansion d N Q G) :
    Expansion d N (P - Q) (fun x => F x - G x) := by
  have hs (l : ℝ) := (h.smooth l).sub (g.smooth l)
  refine ⟨hs, ?_⟩
  have he := jetPoly_add (F := fun x => F x - G x) (G := G) shearBase_isOpen
    (zero_mem_shearBase hd) hs g.smooth N
  simp only [sub_add_cancel] at he
  rw [eq_sub_of_add_eq he.symm]
  convert h.agree.sub g.agree using 1
  ring

include hd in
theorem mul (h : Expansion d N P F) (g : Expansion d N Q G) :
    Expansion d N (P * Q) (fun x => F x * G x) := by
  refine ⟨fun l => (h.smooth l).mul (g.smooth l), ?_⟩
  have hm := jetPoly_mul (F := F) (G := G) shearBase_isOpen (zero_mem_shearBase hd)
    h.smooth g.smooth N
  convert ((h.agree.mul_right Q).add (g.agree.mul_left (jetPoly F N))).sub hm using 1
  ring

include hd in
theorem finish (h : Expansion d N P F)
    (he : ∀ x ∈ tube (shearBase d), G x = F x) : HighOrder (N + 1) (P - jetPoly G N) := by
  rw [jetPoly_congr (F := G) (G := F) shearBase_isOpen (zero_mem_shearBase hd)
    (fun l z hz => he (l, z) hz)]
  exact h.agree

include hd in
theorem dx (h : Expansion d (N + 1) P F) :
    Expansion d N (du P) (partialAlong (1, 0) F) := by
  refine ⟨partialAlong_smooth shearBase_isOpen h.smooth _, ?_⟩
  rw [← jetPoly_du shearBase_isOpen (zero_mem_shearBase hd) h.smooth, ← du_sub]
  exact highOrder_du h.agree

include hd in
theorem dz (h : Expansion d (N + 1) P F) :
    Expansion d N (dv P) (partialAlong (0, 1) F) := by
  refine ⟨partialAlong_smooth shearBase_isOpen h.smooth _, ?_⟩
  rw [← jetPoly_dv shearBase_isOpen (zero_mem_shearBase hd) h.smooth, ← dv_sub]
  exact highOrder_dv h.agree

theorem axialCoeff (c : ℝ → ℝ) : Expansion d N (axial c) (fun x => c x.1) := by
  refine ⟨fun l => (show ContDiffOn ℝ ∞ (fun _ => c l) (shearBase d l) from contDiffOn_const),
    highOrder_of_cf fun i j hij => ?_⟩
  rw [cf_sub, cf_axial, cf_jetPoly_of_le _ (by omega), sub_eq_zero]
  funext l
  simp only [jet_const]
  split <;> rfl

theorem negAxial (c : ℝ → ℝ) : Expansion d N (-axial c) (fun x => -c x.1) := by
  rw [show -axial c = axial (-c) from (map_neg MvPolynomial.C c).symm]
  exact axialCoeff (-c)

theorem unit : Expansion d N 1 (fun _ => 1) := by
  refine ⟨fun _ => contDiffOn_const, ?_⟩
  rw [jetPoly_one, sub_self]
  exact HighOrder.zero _

theorem coord : Expansion d 4 u (fun x => x.2.1) := by
  refine ⟨fun _ => contDiffOn_fst, highOrder_of_cf fun i j hij => ?_⟩
  rw [cf_sub, cf_u, cf_jetPoly_of_le _ (by omega), sub_eq_zero]
  funext l
  simp only [jet_fst]
  split <;> rfl

/-- Use all five degrees before taking a transverse derivative. -/
theorem shape (hF : ContDiffOn ℝ ∞ F (tube (shearBase d))) :
    Expansion d 5 (jetPoly F 5) F :=
  ⟨smooth_slice hF, by rw [sub_self]; exact HighOrder.zero _⟩

theorem through_four (hF : ContDiffOn ℝ ∞ F (tube (shearBase d))) :
    Expansion d 4 (jetPoly F 5) F :=
  ⟨smooth_slice hF, jetPoly_trunc F (by norm_num)⟩

include hd in
theorem longitude (hF : ContDiffOn ℝ ∞ F (tube (shearBase d))) :
    Expansion d 4 (D (jetPoly F 5)) (dir (1, 0) F) := by
  rw [jetPoly_D (tube_open hd) (zero_mem_shearBase hd) hF]
  exact through_four (smooth_dir (tube_open hd) hF _)

end Expansion

/-- The constant term in a sheared scalar jet is its unsheared central value. -/
private theorem center (d : RankOne.Disk) (f : ℝ × ℝ → ℝ) (n : ℕ) :
    HighOrder 1 (jetPoly (f ∘ d.unshear) n - scalar (f 0)) :=
  highOrder_of_cf fun i j hij => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [cf_sub, cf_jetPoly_of_le _ (by omega), cf_scalar, sub_eq_zero]
    funext l
    simp [jet_eval_zero, Disk.unshear]
    rfl

/-- Speed from the source induction, independently of the shape pivots. -/
theorem speed (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    Expansion d 4 d.data.longitudinal (d.q ∘ d.unshear) := by
  have hq := center d d.q 4
  rw [speed_center hd, scalar_one'] at hq
  have hs : SourcePivots d.data (jetPoly (d.q ∘ d.unshear) 4) (jetPoly (d.Λ ∘ d.unshear) 3) :=
    ⟨hq, center d d.Λ 3, normalized_of_pairing hd hdiag (jet_pairing hd hdiag),
      force_of_comp hd hdiag⟩
  refine ⟨sheared_smooth hd.speed_smooth, ?_⟩
  simpa only [neg_sub] using (longitudinal_close d.data hs).1.neg

theorem potential (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    Expansion d 5 d.data.potential (d.H ∘ d.unshear) := by
  refine ⟨sheared_smooth hd.H_smooth, ?_⟩
  simpa only [neg_sub] using (jet_potential hd hdiag).neg

/-- One scalar component of the transport operator, before the frame correction. -/
theorem advect (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    (hF : ContDiffOn ℝ ∞ F (tube (shearBase d))) :
    Expansion d 4 (d.data.advect (jetPoly F 5)) (transport d F) := by
  have hq := speed hd hdiag
  have hH := potential hd hdiag
  have hU := Expansion.shape hF
  have htilt := (hq.mul hd (Expansion.axialCoeff (deriv d.tilt))).mul hd Expansion.coord
  have hl := hq.mul hd (Expansion.longitude hd hF)
  have hx := (hH.dz hd).mul hd (hU.dx hd)
  have hz := ((hH.dx hd).add hd htilt).mul hd (hU.dz hd)
  exact (hl.sub hd hx).add hd hz

end

end QS.RankDisk.Velocity
