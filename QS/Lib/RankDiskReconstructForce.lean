module

public import QS.Lib.RankDiskReconstructSource
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The force equation on the jets, from the expansion of the two slopes.

The physical equation `2Λ + dΛ(z) z = -p'(H)/(1 + x)² - q a'(H)` (`force`) holds in the moving
variables with `Λ, H, q` composed with the shear. Its jets through degree three give
`jet_force` (`force_of_comp`) from `jet_comp` applied to the one-sided slopes `p'` and `a'`
(smooth on `[0, δ)`, `slope_smooth`; their slopes at `0` are the second one-sided derivatives,
`slope_slope`), and the jets of `1/(1 + x)²` (`jetPoly_invStrength`: `invF` is its Taylor
polynomial, `invF_mul`). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-! ### One-sided slopes -/

/-- The jets of a slope through `H` through degree three: `f'(0) + f''(0) H`. -/
theorem jet_slope (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 d.δ)) :
    HighOrder 4 (jetPoly (fun x => BoozerDisk.slope f (d.H (d.unshear x))) 3 -
      (scalar (BoozerDisk.slope f 0) +
        scalar (iteratedDerivWithin 2 f (Set.Ici 0) 0) * d.data.potential)) := by
  have h := (jet_comp hd hdiag (slope_smooth hf)).of_le (by norm_num : 4 ≤ 5)
  rw [slope_slope] at h
  have ht := jetPoly_trunc (fun x => BoozerDisk.slope f (d.H (d.unshear x)))
    (by norm_num : 3 ≤ 4)
  have hP := highOrder_potential d.data
  have h2 : HighOrder 4 (scalar (iteratedDerivWithin 2 (BoozerDisk.slope f) (Set.Ici 0) 0 / 2) *
      d.data.potential ^ 2) := by
    rw [sq]
    exact (hP.mul hP).mul_left _
  have := (h.sub ht).add h2
  convert this using 1
  simp only [compTaylor]
  ring

/-! ### The reciprocal strength -/

/-- `1/(1 + x)²` as a function of `(l, x, z)`. -/
def invStrength (x : ℝ × ℝ × ℝ) : ℝ := ((1 + x.2.1) ^ 2)⁻¹

/-- The open half plane `1 + x > 0`. -/
def strengthSet : Set (ℝ × ℝ) := {z | 0 < 1 + z.1}

theorem strengthSet_isOpen : IsOpen strengthSet := isOpen_lt continuous_const (by fun_prop)

theorem zero_mem_strengthSet : ((0 : ℝ), (0 : ℝ)) ∈ strengthSet := by
  show (0 : ℝ) < 1 + 0
  norm_num

theorem invStrength_smooth (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => invStrength (l, z)) strengthSet := by
  show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((1 + z.1) ^ 2)⁻¹) strengthSet
  exact ((contDiffOn_const.add contDiffOn_fst).pow 2).inv fun z hz => (pow_pos hz 2).ne'

theorem sq_strength_smooth (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => (fun x : ℝ × ℝ × ℝ => (1 + x.2.1) ^ 2) (l, z)) strengthSet :=
  (contDiffOn_const.add contDiffOn_fst).pow 2

theorem jet_sq_strength (i j : ℕ) : BoozerDisk.jet (fun z : ℝ × ℝ => (1 + z.1) ^ 2) i j =
    if j = 0 then (if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else 0) else 0 := by
  have e : (fun z : ℝ × ℝ => (1 + z.1) ^ 2) = fun z => 1 + z.1 * (2 + z.1) := by
    funext z
    ring
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => 2 + z.1) Set.univ :=
    contDiffOn_const.add contDiffOn_fst
  rw [e, jet_add isOpen_univ (Set.mem_univ _) contDiffOn_const (contDiffOn_fst.mul hg)]
  rcases i with _ | i
  · rw [jet_fst_mul_zero isOpen_univ (Set.mem_univ _) hg, jet_const]
    rcases j with _ | j <;> simp
  · rw [jet_fst_mul_succ isOpen_univ (Set.mem_univ _) hg,
      jet_add isOpen_univ (Set.mem_univ _) contDiffOn_const contDiffOn_fst, jet_const, jet_const,
      jet_fst]
    rcases i with _ | _ | i <;> rcases j with _ | j <;> simp

theorem cf_sq_strength (i j : ℕ) : coeff ((1 + u) ^ 2) i j =
    fun _ => if j = 0 then (if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else 0)
      else 0 := by
  have e : ((1 + u) ^ 2 : Poly) = 1 + u * (2 + u) := by ring
  rw [e, cf_add, cf_one]
  rcases i with _ | i
  · rw [cf_u_mul_zero]
    funext l
    rcases j with _ | j <;> simp
  · rw [cf_u_mul_succ, cf_add, cf_ofNat, cf_u]
    funext l
    rcases i with _ | _ | i <;> rcases j with _ | j <;> simp

theorem jetPoly_sq_strength {N : ℕ} (hN : 2 ≤ N) :
    jetPoly (fun x : ℝ × ℝ × ℝ => (1 + x.2.1) ^ 2) N = (1 + u) ^ 2 :=
  poly_ext fun i j => by
    rw [cf_jetPoly, cf_sq_strength]
    by_cases h : i + j ≤ N
    · rw [if_pos h]
      funext l
      exact jet_sq_strength i j
    · rw [if_neg h]
      funext l
      rcases j with _ | j
      · simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
      · simp

theorem scalar_eq_hom (r : ℝ) :
    scalar r = ((C : (ℝ → ℝ) →+* Poly).comp (Pi.constRingHom ℝ ℝ)) r := rfl

theorem invF_mul : (1 + u) ^ 2 * Data.invF - 1 = u ^ 5 * (6 + 5 * u) := by
  simp only [Data.invF, scalar_eq_hom, map_mul, map_pow, map_neg, map_one, map_add, map_natCast,
    Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- The jets of `1/(1 + x)²` through degree `N ≤ 4` are those of `invF`. -/
theorem jetPoly_invStrength_le {N : ℕ} (h2 : 2 ≤ N) (h4 : N ≤ 4) :
    HighOrder (N + 1) (jetPoly invStrength N - Data.invF) := by
  have hW : ∀ _ : ℝ, IsOpen strengthSet := fun _ => strengthSet_isOpen
  have h0 : ∀ _ : ℝ, ((0 : ℝ), (0 : ℝ)) ∈ strengthSet := fun _ => zero_mem_strengthSet
  have hm := jetPoly_mul (F := invStrength) (G := fun x : ℝ × ℝ × ℝ => (1 + x.2.1) ^ 2) hW h0
    invStrength_smooth sq_strength_smooth N
  have hone : jetPoly (fun x => invStrength x * (1 + x.2.1) ^ 2) N = 1 := by
    rw [← jetPoly_one N]
    refine jetPoly_congr hW h0 (fun l z hz => ?_) N
    show ((1 + z.1) ^ 2)⁻¹ * (1 + z.1) ^ 2 = 1
    exact inv_mul_cancel₀ (pow_pos hz 2).ne'
  rw [hone, jetPoly_sq_strength h2] at hm
  have h5 : HighOrder 5 ((1 + u) ^ 2 * Data.invF - 1) := by
    rw [invF_mul]
    exact (highOrder_u_pow 5).mul_right _
  have key : jetPoly invStrength N - Data.invF =
      -((1 - jetPoly invStrength N * (1 + u) ^ 2) + ((1 + u) ^ 2 * Data.invF - 1)) * Data.invF -
        (jetPoly invStrength N - Data.invF) * ((1 + u) ^ 2 * Data.invF - 1) := by
    ring
  rw [key]
  exact ((hm.add (h5.of_le (by omega))).neg.mul_right _).sub
    ((h5.mul_left _).of_le (by omega))

theorem jetPoly_invStrength : HighOrder 4 (jetPoly invStrength 3 - Data.invF) :=
  jetPoly_invStrength_le (by norm_num) (by norm_num)

/-! ### The force equation -/

/-- The Euler field of `G` in the moving variables. -/
def eulerOf (d : RankOne.Disk) (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun z => (G ∘ d.unshear) (x.1, z)) x.2 x.2

theorem eulerOf_eq {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G d.base) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    eulerOf d G (l, z) = fderiv ℝ G (d.unshear (l, z)) (d.unshear (l, z)) :=
  fderiv_shear (d.tilt l) (base_isOpen d) hG hz z

theorem eulerOf_smooth {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G d.base) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => eulerOf d G (l, z)) (shearBase d l) :=
  ((sheared_smooth hG l).fderiv_of_isOpen (shearBase_isOpen l) (by simp)).clm_apply contDiffOn_id

theorem jetPoly_zero_fun (N : ℕ) : jetPoly (fun _ => 0) N = 0 :=
  poly_ext fun i j => by
    rw [cf_jetPoly, cf_zero]
    split_ifs
    · funext l
      simp [jet_const]
    · rfl

/-- The force equation `(2 + E) Λ = -p'(H)/(1+x)² - q a'(H)` on the jets through degree three. -/
theorem force_of_comp (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    HighOrder 4 (2 * jetPoly (d.Λ ∘ d.unshear) 3 + euler (jetPoly (d.Λ ∘ d.unshear) 3) +
      Data.invF * pSlope d.data + jetPoly (d.q ∘ d.unshear) 4 * aSlope d.data) := by
  have hW := fun l => shearBase_isOpen (d := d) l
  have h0 := zero_mem_shearBase hd
  set Ps : ℝ × ℝ × ℝ → ℝ := fun x => BoozerDisk.slope d.p (d.H (d.unshear x)) with hPs
  set As : ℝ × ℝ × ℝ → ℝ := fun x => BoozerDisk.slope d.a (d.H (d.unshear x)) with hAs
  have hcomp : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Set.Ico 0 d.δ) →
      ∀ l, ContDiffOn ℝ ∞ (fun z => f (d.H (d.unshear (l, z)))) (shearBase d l) :=
    fun hf => sheared_smooth (hf.comp hd.H_smooth fun z hz => hd.H_range z hz)
  have hPsm : ∀ l, ContDiffOn ℝ ∞ (fun z => Ps (l, z)) (shearBase d l) :=
    hcomp (slope_smooth hd.pressure_smooth)
  have hAsm : ∀ l, ContDiffOn ℝ ∞ (fun z => As (l, z)) (shearBase d l) :=
    hcomp (slope_smooth hd.pairing_smooth)
  have hq : ∀ l, ContDiffOn ℝ ∞ (fun z => (d.q ∘ d.unshear) (l, z)) (shearBase d l) :=
    sheared_smooth hd.speed_smooth
  have hL : ∀ l, ContDiffOn ℝ ∞ (fun z => (d.Λ ∘ d.unshear) (l, z)) (shearBase d l) :=
    sheared_smooth hd.lambda_smooth
  have hE := eulerOf_smooth (d := d) hd.lambda_smooth
  have hR : ∀ l, ContDiffOn ℝ ∞ (fun z => invStrength (l, z)) (shearBase d l) := fun l =>
    (invStrength_smooth l).mono fun z hz => hd.strength_pos (d.unshear (l, z)) hz
  -- the physical equation on the sheared disks
  have hsum : jetPoly (fun x => (d.Λ ∘ d.unshear) x + (d.Λ ∘ d.unshear) x +
      eulerOf d d.Λ x + Ps x * invStrength x + (d.q ∘ d.unshear) x * As x) 3 = 0 := by
    rw [← jetPoly_zero_fun 3]
    refine jetPoly_congr hW h0 (fun l z hz => ?_) 3
    have hf := hd.force (d.unshear (l, z)) hz
    have h1 : (d.unshear (l, z)).1 = z.1 := rfl
    rw [h1, neg_div, div_eq_mul_inv] at hf
    simp only [Function.comp, hPs, hAs, invStrength, eulerOf_eq hd.lambda_smooth hz]
    linarith
  rw [jetPoly_add hW h0 (fun l => (((hL l).add (hL l)).add (hE l)).add ((hPsm l).mul (hR l)))
      (fun l => (hq l).mul (hAsm l)),
    jetPoly_add hW h0 (fun l => ((hL l).add (hL l)).add (hE l)) (fun l => (hPsm l).mul (hR l)),
    jetPoly_add hW h0 (fun l => (hL l).add (hL l)) hE,
    jetPoly_add hW h0 hL hL] at hsum
  have hEu : jetPoly (eulerOf d d.Λ) 3 = euler (jetPoly (d.Λ ∘ d.unshear) 3) :=
    jetPoly_euler hW h0 hL 3
  rw [hEu] at hsum
  have hPR := jetPoly_mul (F := Ps) (G := invStrength) hW h0 hPsm hR 3
  have hqA := jetPoly_mul (F := d.q ∘ d.unshear) (G := As) hW h0 hq hAsm 3
  have hPj : HighOrder 4 (jetPoly Ps 3 - pSlope d.data) := by
    exact jet_slope hd hdiag hd.pressure_smooth
  have hAj : HighOrder 4 (jetPoly As 3 - aSlope d.data) := by
    have := jet_slope hd hdiag hd.pairing_smooth
    rw [slope_pairing_center hd] at this
    exact this
  have hRj := jetPoly_invStrength
  have hQt := jetPoly_trunc (d.q ∘ d.unshear) (by norm_num : 3 ≤ 4)
  have key : 2 * jetPoly (d.Λ ∘ d.unshear) 3 + euler (jetPoly (d.Λ ∘ d.unshear) 3) +
      Data.invF * pSlope d.data + jetPoly (d.q ∘ d.unshear) 4 * aSlope d.data =
      (jetPoly (d.Λ ∘ d.unshear) 3 + jetPoly (d.Λ ∘ d.unshear) 3 +
          euler (jetPoly (d.Λ ∘ d.unshear) 3) + jetPoly (fun x => Ps x * invStrength x) 3 +
          jetPoly (fun x => (d.q ∘ d.unshear) x * As x) 3) -
        (jetPoly (fun x => Ps x * invStrength x) 3 - jetPoly Ps 3 * jetPoly invStrength 3) -
        (jetPoly (fun x => (d.q ∘ d.unshear) x * As x) 3 -
          jetPoly (d.q ∘ d.unshear) 3 * jetPoly As 3) -
        (jetPoly Ps 3 - pSlope d.data) * jetPoly invStrength 3 -
        pSlope d.data * (jetPoly invStrength 3 - Data.invF) -
        jetPoly (d.q ∘ d.unshear) 3 * (jetPoly As 3 - aSlope d.data) +
        (jetPoly (d.q ∘ d.unshear) 4 - jetPoly (d.q ∘ d.unshear) 3) * aSlope d.data := by
    ring
  rw [key, hsum, zero_sub]
  exact (((((hPR.neg.sub hqA).sub (hPj.mul_right _)).sub (hRj.mul_left _)).sub
    (hAj.mul_left _)).add (hQt.mul_right _))

end

end QS.RankDisk
