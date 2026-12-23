module

public import QS.Lib.RankDiskReconstructPotential
public import QS.Lib.RankDiskReconstructInduction
public import QS.Lib.RankDiskReconstructComp
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskChange
import Mathlib.Tactic.Ring

/-! The normalized equation on the jets, from the expansion of the pairing.

The jet calculus is completed by the jets of constants and coordinates (`jet_const`, `jet_fst`,
`jet_snd`), the sum rule (`jet_add`) and the Euler field (`jet_euler`: the jets of
`z ↦ dG(z) z` are `(i + j)` times those of `G`). On the jet polynomials of functions of
`(l, x, z)` this gives `jetPoly_add`, `jetPoly_congr`, `jetPoly_one`, `jetPoly_euler`.

The physical equation `a(H) q = 1 - Λ dH(z) z` (`normalized`) holds in the moving variables
with `H, q, Λ` composed with the shear, since the shear is linear (`fderiv_shear`). Its jets
through degree four, with `jetPoly_mul` and `jet_potential`, give `jet_normalized` from
`jet_pairing`: the jets of `a(H)` through degree four are `1 + a'(0) H + a''(0)/2 H²`
(`normalized_of_pairing`). This is `jet_comp` for `f = a` (with `a(0) = 1` and
`a'(0) = -2I - P`); `jet_comp` is the composition rule `jetPoly_comp` of
`RankDiskReconstructComp` for `H ∘ unshear`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

variable {W : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}

/-! ### Constants, coordinates, sums and the Euler field -/

theorem jet_const (c : ℝ) (i j : ℕ) :
    BoozerDisk.jet (fun _ => c) i j = if i = 0 ∧ j = 0 then c else 0 := by
  unfold BoozerDisk.jet
  simp only [iteratedDeriv_const]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

theorem iteratedDeriv_id_zero (j : ℕ) :
    iteratedDeriv j (fun v : ℝ => v) 0 = if j = 1 then 1 else 0 := by
  rcases j with _ | _ | j
  · simp
  · simp [iteratedDeriv_one]
  · rw [iteratedDeriv_succ', iteratedDeriv_succ']
    simp

theorem jet_fst (i j : ℕ) :
    BoozerDisk.jet (fun z : ℝ × ℝ => z.1) i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  unfold BoozerDisk.jet
  simp only [iteratedDeriv_const]
  by_cases hj : j = 0
  · subst hj
    simp only [if_true, iteratedDeriv_id_zero]
    by_cases hi : i = 1 <;> simp [hi]
  · simp [hj]

theorem jet_snd (i j : ℕ) :
    BoozerDisk.jet (fun z : ℝ × ℝ => z.2) i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  unfold BoozerDisk.jet
  simp only [iteratedDeriv_id_zero, iteratedDeriv_const]
  by_cases hi : i = 0 <;> by_cases hj : j = 1 <;> simp [hi, hj]

theorem jet_add {F G : ℝ × ℝ → ℝ} (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W) (i j : ℕ) :
    BoozerDisk.jet (fun z => F z + G z) i j = BoozerDisk.jet F i j + BoozerDisk.jet G i j := by
  have e : BoozerDisk.jet (fun z => F z + G z) i j =
      BoozerDisk.jet (fun z => F z - (-1) * G z) i j :=
    jet_congr isOpen_univ (Set.mem_univ _) (fun z _ => by ring) i j
  rw [e, jet_sub hW h0 hF (contDiffOn_const.mul hG), jet_const_mul]
  ring

theorem jet_fst_mul_succ (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (i j : ℕ) :
    BoozerDisk.jet (fun z => z.1 * g z) (i + 1) j = BoozerDisk.jet g i j := by
  rw [jet_mul hW h0 contDiffOn_fst hg, Finset.sum_eq_single 1, Finset.sum_eq_single 0]
  · simp [jet_fst]
  · intro b _ hb
    simp [jet_fst, hb]
  · intro h
    simp at h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [jet_fst, ha]
  · intro h
    simp at h

theorem jet_fst_mul_zero (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (j : ℕ) : BoozerDisk.jet (fun z => z.1 * g z) 0 j = 0 := by
  rw [jet_mul hW h0 contDiffOn_fst hg]
  simp [jet_fst]

theorem jet_snd_mul_succ (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (i j : ℕ) :
    BoozerDisk.jet (fun z => z.2 * g z) i (j + 1) = BoozerDisk.jet g i j := by
  rw [jet_mul hW h0 contDiffOn_snd hg, Finset.sum_eq_single 0, Finset.sum_eq_single 1]
  · simp [jet_snd]
  · intro b _ hb
    simp [jet_snd, hb]
  · intro h
    simp at h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [jet_snd, ha]
  · intro h
    simp at h

theorem jet_snd_mul_zero (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (i : ℕ) : BoozerDisk.jet (fun z => z.2 * g z) i 0 = 0 := by
  rw [jet_mul hW h0 contDiffOn_snd hg]
  simp [jet_snd]

/-- The Euler field `z ↦ dG(z) z` multiplies the jets of degree `n` by `n`. -/
theorem jet_euler (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W) (hg : ContDiffOn ℝ ∞ g W)
    (i j : ℕ) :
    BoozerDisk.jet (fun z => fderiv ℝ g z z) i j = ((i + j : ℕ) : ℝ) * BoozerDisk.jet g i j := by
  have hgu : ContDiffOn ℝ ∞ (fun q => fderiv ℝ g q (1, 0)) W :=
    (hg.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hgv : ContDiffOn ℝ ∞ (fun q => fderiv ℝ g q (0, 1)) W :=
    (hg.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hsplit : (fun z => fderiv ℝ g z z) =
      fun z => z.1 * fderiv ℝ g z (1, 0) + z.2 * fderiv ℝ g z (0, 1) := by
    funext z
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    calc fderiv ℝ g z z = fderiv ℝ g z (z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ))) := by
          congr 1
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hsplit, jet_add hW h0 (contDiffOn_fst.mul hgu) (contDiffOn_snd.mul hgv)]
  rcases i with _ | i <;> rcases j with _ | j
  · rw [jet_fst_mul_zero hW h0 hgu, jet_snd_mul_zero hW h0 hgv]
    simp
  · rw [jet_fst_mul_zero hW h0 hgu, jet_snd_mul_succ hW h0 hgv, jet_dv hW h0 hg]
    push_cast
    ring
  · rw [jet_fst_mul_succ hW h0 hgu, jet_snd_mul_zero hW h0 hgv, jet_du hW h0 hg]
    push_cast
    ring
  · rw [jet_fst_mul_succ hW h0 hgu, jet_snd_mul_succ hW h0 hgv, jet_du hW h0 hg,
      jet_dv hW h0 hg]
    push_cast
    ring

/-! ### Jet polynomials of functions of `(l, x, z)` -/

variable {Wl : ℝ → Set (ℝ × ℝ)} {F G : ℝ × ℝ × ℝ → ℝ}

theorem jetPoly_congr (hW : ∀ l, IsOpen (Wl l)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l)
    (h : ∀ l, Set.EqOn (fun z => F (l, z)) (fun z => G (l, z)) (Wl l)) (N : ℕ) :
    jetPoly F N = jetPoly G N :=
  poly_ext fun i j => by
    rw [cf_jetPoly, cf_jetPoly]
    split_ifs
    · funext l
      exact jet_congr (hW l) (h0 l) (h l) i j
    · rfl

theorem jetPoly_add (hW : ∀ l, IsOpen (Wl l)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l)
    (hF : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l))
    (hG : ∀ l, ContDiffOn ℝ ∞ (fun z => G (l, z)) (Wl l)) (N : ℕ) :
    jetPoly (fun x => F x + G x) N = jetPoly F N + jetPoly G N :=
  poly_ext fun i j => by
    rw [cf_add, cf_jetPoly, cf_jetPoly, cf_jetPoly]
    split_ifs
    · funext l
      exact jet_add (hW l) (h0 l) (hF l) (hG l) i j
    · simp

theorem jetPoly_one (N : ℕ) : jetPoly (fun _ => 1) N = 1 :=
  poly_ext fun i j => by
    rw [cf_jetPoly, cf_one]
    split_ifs with h1 h2 h2
    · funext l
      simp [jet_const, h2]
    · funext l
      simp [jet_const, h2]
    · exact absurd (by omega) h1
    · rfl

theorem jetPoly_euler (hW : ∀ l, IsOpen (Wl l)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l)
    (hF : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l)) (N : ℕ) :
    jetPoly (fun x => fderiv ℝ (fun z => F (x.1, z)) x.2 x.2) N = euler (jetPoly F N) :=
  poly_ext fun i j => by
    rw [cf_euler, cf_jetPoly, cf_jetPoly]
    split_ifs
    · funext l
      exact jet_euler (hW l) (h0 l) (hF l) i j
    · simp

/-- The jet polynomial through degree `M ≤ N` agrees with that through degree `N` below `M + 1`. -/
theorem jetPoly_trunc (F : ℝ × ℝ × ℝ → ℝ) {M N : ℕ} (h : M ≤ N) :
    HighOrder (M + 1) (jetPoly F N - jetPoly F M) :=
  highOrder_of_cf fun i j hij => by
    rw [cf_sub, cf_jetPoly_of_le _ (by omega), cf_jetPoly_of_le _ (by omega), sub_self]

theorem euler_sub (P Q : Poly) : euler (P - Q) = euler P - euler Q := by
  simp only [euler, du, dv, map_sub]
  ring

/-! ### The normalized equation -/

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-- The sheared disk at the longitude `l`. -/
def shearBase (d : RankOne.Disk) (l : ℝ) : Set (ℝ × ℝ) := shearMap (d.tilt l) ⁻¹' d.base

theorem shearBase_isOpen (l : ℝ) : IsOpen (shearBase d l) := shear_isOpen _ (base_isOpen d)

theorem zero_mem_shearBase (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ((0 : ℝ), (0 : ℝ)) ∈ shearBase d l := by
  show shearMap _ ((0 : ℝ), (0 : ℝ)) ∈ d.base
  rw [shearMap_zero]
  exact zero_mem_base' hd

/-- A function smooth on the disk is smooth on each sheared disk after the shear. -/
theorem sheared_smooth {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G d.base) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => (G ∘ d.unshear) (l, z)) (shearBase d l) :=
  shear_contDiffOn (d.tilt l) hG

theorem pairing_comp_smooth (hd : IsStrengthDisk V B p d) :
    ContDiffOn ℝ ∞ (fun z => d.a (d.H z)) d.base :=
  hd.pairing_smooth.comp hd.H_smooth fun z hz => hd.H_range z hz

/-- The Euler field of `H` in the moving variables. -/
def eulerH (d : RankOne.Disk) (x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun z => (d.H ∘ d.unshear) (x.1, z)) x.2 x.2

theorem eulerH_eq (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ} (hz : z ∈ shearBase d l) :
    eulerH d (l, z) = fderiv ℝ d.H (d.unshear (l, z)) (d.unshear (l, z)) :=
  fderiv_shear (d.tilt l) (base_isOpen d) hd.H_smooth hz z

theorem eulerH_smooth (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => eulerH d (l, z)) (shearBase d l) :=
  ((sheared_smooth hd.H_smooth l).fderiv_of_isOpen (shearBase_isOpen l) (by simp)).clm_apply
    contDiffOn_id

/-- The quadratic Taylor polynomial `c₀ + c₁ H + c₂/2 H²` composed with the potential. -/
def compTaylor (D : Data) (c₀ c₁ c₂ : ℝ) : Poly :=
  scalar c₀ + scalar c₁ * D.potential + scalar (c₂ / 2) * D.potential ^ 2

/-- **The analytic input of the source links.** A function `f` smooth on `[0, δ)` composed with
`H` in the moving variables has the jets of `f(0) + f'(0) H + f''(0)/2 H²` through degree four, with
the one-sided derivatives at `0`: `jetPoly_comp` (`RankDiskReconstructComp`) with `H_range`,
`H_zero`, then `jet_potential` (where `hdiag` enters) and `H = O(2)`, so `H³ = O(6)`. Used for the
pairing (`jet_pairing`) and for the two slopes in the force equation. -/
theorem jet_comp (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 d.δ)) :
    HighOrder 5 (jetPoly (fun x => f (d.H (d.unshear x))) 4 -
      compTaylor d.data (f 0) (BoozerDisk.slope f 0) (iteratedDerivWithin 2 f (Set.Ici 0) 0)) := by
  have hW := fun l => shearBase_isOpen (d := d) l
  have h0 := zero_mem_shearBase hd
  have hzero : ∀ l, (d.H ∘ d.unshear) (l, ((0 : ℝ), (0 : ℝ))) = 0 := fun l => by
    have e : d.unshear (l, ((0 : ℝ), (0 : ℝ))) = 0 := by
      simp [Disk.unshear]
    simp only [Function.comp, e, hd.H_zero]
  have hc : HighOrder 5 (jetPoly (fun x => f (d.H (d.unshear x))) 4 -
      compSum f 4 (jetPoly (d.H ∘ d.unshear) 4)) :=
    jetPoly_comp hW h0 (sheared_smooth hd.H_smooth) (fun l z hz => hd.H_range _ hz) hzero 4 f hf
  simp only [compSum, Finset.sum_range_succ, Finset.sum_range_zero, coefK_zero, coefK_one,
    coefK_two, pow_zero, pow_one, mul_one, zero_add] at hc
  have hpot : HighOrder 5 (jetPoly (d.H ∘ d.unshear) 4 - d.data.potential) := by
    have := ((jet_potential hd hdiag).of_le (by norm_num : 5 ≤ 6)).sub
      (jetPoly_trunc (d.H ∘ d.unshear) (by norm_num : 4 ≤ 5))
    convert this using 1
    ring
  have hP2 : HighOrder 2 (jetPoly (d.H ∘ d.unshear) 4) := by
    have := (highOrder_potential d.data).add (hpot.of_le (by norm_num))
    rwa [add_sub_cancel] at this
  have h3 := (hP2.pow 3).of_le (by norm_num : 5 ≤ 3 * 2)
  have h4 := (hP2.pow 4).of_le (by norm_num : 5 ≤ 4 * 2)
  have hsq := highOrder_pow_sub hpot 2
  have key : jetPoly (fun x => f (d.H (d.unshear x))) 4 -
      compTaylor d.data (f 0) (BoozerDisk.slope f 0) (iteratedDerivWithin 2 f (Set.Ici 0) 0) =
      (jetPoly (fun x => f (d.H (d.unshear x))) 4 -
          (scalar (f 0) + scalar (BoozerDisk.slope f 0) * jetPoly (d.H ∘ d.unshear) 4 +
            scalar (iteratedDerivWithin 2 f (Set.Ici 0) 0 / 2) *
              jetPoly (d.H ∘ d.unshear) 4 ^ 2 +
            scalar (coefK f 3) * jetPoly (d.H ∘ d.unshear) 4 ^ 3 +
            scalar (coefK f 4) * jetPoly (d.H ∘ d.unshear) 4 ^ 4)) +
        scalar (BoozerDisk.slope f 0) * (jetPoly (d.H ∘ d.unshear) 4 - d.data.potential) +
        scalar (iteratedDerivWithin 2 f (Set.Ici 0) 0 / 2) *
          (jetPoly (d.H ∘ d.unshear) 4 ^ 2 - d.data.potential ^ 2) +
        scalar (coefK f 3) * jetPoly (d.H ∘ d.unshear) 4 ^ 3 +
        scalar (coefK f 4) * jetPoly (d.H ∘ d.unshear) 4 ^ 4 := by
    simp only [compTaylor]
    ring
  rw [key]
  exact (((hc.add (hpot.mul_left _)).add (hsq.mul_left _)).add (h3.mul_left _)).add
    (h4.mul_left _)

/-- At the center the normalized pairing gives `q = 1`. -/
theorem speed_center (hd : IsStrengthDisk V B p d) : d.q 0 = 1 := by
  have h := hd.normalized 0 (zero_mem_base' hd)
  rw [hd.H_zero, hd.pairing_unit, map_zero, mul_zero, sub_zero, one_mul] at h
  exact h

/-- The axial slope of the pairing profile, `a'(0) = -2I - P` (as `RankDisk.central`). -/
theorem slope_pairing_center (hd : IsStrengthDisk V B p d) :
    BoozerDisk.slope d.a 0 = -2 * d.data.c.I - d.data.c.P := by
  have h := hd.force 0 (zero_mem_base' hd)
  rw [hd.H_zero, speed_center hd, map_zero, add_zero] at h
  show BoozerDisk.slope d.a 0 = -2 * d.Λ 0 - BoozerDisk.slope d.p 0
  have h1 : ((1 : ℝ) + (0 : ℝ × ℝ).1) ^ 2 = 1 := by simp
  rw [h1, div_one, one_mul] at h
  linarith

theorem scalar_one' : scalar 1 = 1 := by
  simp only [scalar, axial]
  exact map_one _

/-- The pairing through `H`: the jets of `a(H)` through degree four are those of
`1 + a'(0) H + a''(0)/2 H²`, by `jet_comp`. -/
theorem jet_pairing (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    HighOrder 5 (jetPoly (fun x => d.a (d.H (d.unshear x))) 4 - 1 - aTail d.data) := by
  have h := jet_comp hd hdiag hd.pairing_smooth
  rw [hd.pairing_unit, slope_pairing_center hd] at h
  convert h using 1
  have hA : d.data.c.A₁ = iteratedDerivWithin 2 d.a (Set.Ici 0) 0 := rfl
  simp only [compTaylor, aTail, scalar_one', hA]
  ring

/-- The normalized equation `a(H) q = 1 - Λ E H` on the jets through degree four, from the
expansion of the pairing. -/
theorem normalized_of_pairing (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0)
    (hpair : HighOrder 5 (jetPoly (fun x => d.a (d.H (d.unshear x))) 4 - 1 - aTail d.data)) :
    HighOrder 5 (jetPoly (d.q ∘ d.unshear) 4 - 1 + aTail d.data * jetPoly (d.q ∘ d.unshear) 4 +
      jetPoly (d.Λ ∘ d.unshear) 3 * euler d.data.potential) := by
  have hW := fun l => shearBase_isOpen (d := d) l
  have h0 := zero_mem_shearBase hd
  have hA : ∀ l, ContDiffOn ℝ ∞ (fun z => d.a (d.H (d.unshear (l, z)))) (shearBase d l) :=
    sheared_smooth (pairing_comp_smooth hd)
  have hq : ∀ l, ContDiffOn ℝ ∞ (fun z => (d.q ∘ d.unshear) (l, z)) (shearBase d l) :=
    sheared_smooth hd.speed_smooth
  have hL : ∀ l, ContDiffOn ℝ ∞ (fun z => (d.Λ ∘ d.unshear) (l, z)) (shearBase d l) :=
    sheared_smooth hd.lambda_smooth
  have hH : ∀ l, ContDiffOn ℝ ∞ (fun z => (d.H ∘ d.unshear) (l, z)) (shearBase d l) :=
    sheared_smooth hd.H_smooth
  have hE := eulerH_smooth hd
  -- the physical equation on the sheared disks
  have hsum : jetPoly (fun x => d.a (d.H (d.unshear x)) * (d.q ∘ d.unshear) x +
      (d.Λ ∘ d.unshear) x * eulerH d x) 4 = 1 := by
    rw [← jetPoly_one 4]
    refine jetPoly_congr hW h0 (fun l z hz => ?_) 4
    have hn := hd.normalized (d.unshear (l, z)) hz
    simp only [Function.comp, eulerH_eq hd hz]
    linarith
  rw [jetPoly_add (F := fun x => d.a (d.H (d.unshear x)) * (d.q ∘ d.unshear) x)
    (G := fun x => (d.Λ ∘ d.unshear) x * eulerH d x) hW h0 (fun l => (hA l).mul (hq l))
    (fun l => (hL l).mul (hE l))] at hsum
  have h1 := jetPoly_mul (F := fun x => d.a (d.H (d.unshear x))) (G := d.q ∘ d.unshear) hW h0
    hA hq 4
  have h2 := jetPoly_mul (F := d.Λ ∘ d.unshear) (G := eulerH d) hW h0 hL hE 4
  -- the Euler field of the potential
  have hEu : jetPoly (eulerH d) 4 = euler (jetPoly (d.H ∘ d.unshear) 4) :=
    jetPoly_euler hW h0 hH 4
  have hpot : HighOrder 5 (jetPoly (d.H ∘ d.unshear) 4 - d.data.potential) := by
    have := ((jet_potential hd hdiag).of_le (by norm_num : 5 ≤ 6)).sub
      (jetPoly_trunc (d.H ∘ d.unshear) (by norm_num : 4 ≤ 5))
    convert this using 1
    ring
  have hEpot : HighOrder 5 (jetPoly (eulerH d) 4 - euler d.data.potential) := by
    rw [hEu, ← euler_sub]
    exact highOrder_euler (by norm_num) hpot
  have hLtr : HighOrder 4 (jetPoly (d.Λ ∘ d.unshear) 4 - jetPoly (d.Λ ∘ d.unshear) 3) :=
    jetPoly_trunc _ (by norm_num)
  have hEP : HighOrder 2 (euler d.data.potential) :=
    highOrder_euler (by norm_num) (highOrder_potential d.data)
  have h6 := (hLtr.mul hEP).of_le (by norm_num : 5 ≤ 4 + 2)
  have key : jetPoly (d.q ∘ d.unshear) 4 - 1 + aTail d.data * jetPoly (d.q ∘ d.unshear) 4 +
      jetPoly (d.Λ ∘ d.unshear) 3 * euler d.data.potential =
      -((jetPoly (fun x => d.a (d.H (d.unshear x))) 4 - 1 - aTail d.data) *
          jetPoly (d.q ∘ d.unshear) 4) -
        (jetPoly (fun x => d.a (d.H (d.unshear x)) * (d.q ∘ d.unshear) x) 4 -
          jetPoly (fun x => d.a (d.H (d.unshear x))) 4 * jetPoly (d.q ∘ d.unshear) 4) -
        (jetPoly (fun x => (d.Λ ∘ d.unshear) x * eulerH d x) 4 -
          jetPoly (d.Λ ∘ d.unshear) 4 * jetPoly (eulerH d) 4) +
        (jetPoly (fun x => d.a (d.H (d.unshear x)) * (d.q ∘ d.unshear) x) 4 +
          jetPoly (fun x => (d.Λ ∘ d.unshear) x * eulerH d x) 4 - 1) -
        jetPoly (d.Λ ∘ d.unshear) 4 * (jetPoly (eulerH d) 4 - euler d.data.potential) -
        (jetPoly (d.Λ ∘ d.unshear) 4 - jetPoly (d.Λ ∘ d.unshear) 3) *
          euler d.data.potential := by
    ring
  rw [key, hsum, sub_self, add_zero]
  exact ((((hpair.mul_right _).neg.sub h1).sub h2).sub (hEpot.mul_left _)).sub h6

end

end QS.RankDisk
