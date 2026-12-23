module

public import QS.Lib.RankDiskReconstructForce
public import QS.Lib.RankVelocityFrame
import QS.Lib.RankVelocityExpansion
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrameAxis
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The actual jets, the frame components of `B/F`, and the normal pivot.

The actual objects are the jet polynomials of the speed `q ∘ unshear` (through degree four), of
`Λ ∘ unshear` (through degree three) and of the three components `(n, v, w)` of the actual
displacement in `(N/k, kL, T)` (through degree five) (`actualSpeed`, `actualLambda`,
`actualShape`).

`B/F = dX(Y)` (`velocity`) in the moving variables is `movingField`; its components in the basis
`(N/k, kL, T)` are `fieldN`, `fieldL`, `fieldT`. The frame link `jet_velocity` says that
their jets through degree four are `velocity` of the actual shape. From it, the normal pivot
`jet_norm` follows (`norm_of_velocity`): `|B/F|² = 1/F` (`strength`), the metric of the basis is
`diag(1/K, K, 1)`, and the jets of `1/(1 + x)²` are `invF`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-- The actual axial speed `q ∘ unshear` through degree four. -/
def actualSpeed (d : RankOne.Disk) : Poly := jetPoly (d.q ∘ d.unshear) 4

/-- The actual `Λ ∘ unshear` through degree three. -/
def actualLambda (d : RankOne.Disk) : Poly := jetPoly (d.Λ ∘ d.unshear) 3

/-- The actual displacement in `(N/k, kL, T)` through degree five. -/
def actualShape (d : RankOne.Disk) : Triple :=
  ⟨jetPoly d.normal 5, jetPoly d.binormal 5, jetPoly d.tangent 5⟩

/-! ### The frame components of `B/F` -/

/-- The jets of the frame components of `B/F` through degree four. -/
def actualField (d : RankOne.Disk) : Triple :=
  ⟨jetPoly (fieldN d) 4, jetPoly (fieldL d) 4, jetPoly (fieldT d) 4⟩

/-- The jets of `B/F` through degree four are `velocity` of the actual shape.

In moving variables, `Y = q ∂ₗ - H̃_z ∂ₓ + (H̃ₓ + q s' x) ∂_z` with `H̃ = H ∘ unshear`.
The frame correction comes from `T' = kN`, `(kL)' = k'L - kτN` and
`(N/k)' = -(k'/k)(N/k) - T + (τ/K)(kL)` where `K = k²`.
`RankVelocityFrame` differentiates the three projections of the displacement.
`RankVelocityExpansion` compares the transport term to the polynomial operator
using joint smoothness for the axial derivative at fixed `x,z`. -/
theorem jet_velocity (hd : IsStrengthDisk V B p d) (hdiag : BoozerDisk.jet d.H 1 1 = 0) :
    Close 5 (actualField d) (d.data.velocity (actualShape d)) := by
  have hq := Velocity.speed hd hdiag
  have hn := Velocity.normal_smooth hd
  have hv := Velocity.binormal_smooth hd
  have hw := Velocity.tangent_smooth hd
  have n := Velocity.Expansion.through_four hn
  have v := Velocity.Expansion.through_four hv
  have w := Velocity.Expansion.through_four hw
  have K : Velocity.Expansion d 4 (axial d.data.K) (fun x => d.data.K x.1) :=
    Velocity.Expansion.axialCoeff _
  refine ⟨?_, ?_, ?_⟩
  · have ln := (Velocity.Expansion.negAxial d.data.L₀).mul hd n
    have ktv := (K.mul hd (Velocity.Expansion.axialCoeff d.data.τ)).mul hd v
    have corr := hq.mul hd ((ln.sub hd ktv).add hd (K.mul hd w))
    exact ((Velocity.advect hd hdiag hn).add hd corr).finish hd
      (G := fieldN d) (fun _ hx => Velocity.fieldN_eq hd hx)
  · have lv := (Velocity.Expansion.axialCoeff d.data.L₀).mul hd v
    have tn := (Velocity.Expansion.axialCoeff (fun l => d.data.τ l / d.data.K l)).mul hd n
    have corr := hq.mul hd (lv.add hd tn)
    exact ((Velocity.advect hd hdiag hv).add hd corr).finish hd
      (G := fieldL d) (fun _ hx => Velocity.fieldL_eq hd hx)
  · have corr := hq.mul hd (Velocity.Expansion.unit.sub hd n)
    exact ((Velocity.advect hd hdiag hw).add hd corr).finish hd
      (G := fieldT d) (fun _ hx => Velocity.fieldT_eq hd hx)

theorem movingField_smooth (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => movingField d (l, z)) (shearBase d l) := by
  have hX' : ContDiffOn ℝ ∞ (fderiv ℝ d.X) d.domain :=
    hd.smooth.fderiv_of_isOpen (domain_isOpen d) (by simp)
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ))
      (shearBase d l) := by
    show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((l, z.1, z.2 - d.tilt l * z.1) : ℝ × ℝ × ℝ)) _
    fun_prop
  have hmaps : Set.MapsTo (fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ))
      (shearBase d l) d.domain := fun z hz => ⟨trivial, hz⟩
  have hHx : ContDiffOn ℝ ∞ d.Hx d.base :=
    (hd.H_smooth.fderiv_of_isOpen (base_isOpen d) (by simp)).clm_apply contDiffOn_const
  have hHy : ContDiffOn ℝ ∞ d.Hy d.base :=
    (hd.H_smooth.fderiv_of_isOpen (base_isOpen d) (by simp)).clm_apply contDiffOn_const
  have hY : ContDiffOn ℝ ∞ d.Y d.base := hd.speed_smooth.prodMk (hHy.neg.prodMk hHx)
  have hYs : ContDiffOn ℝ ∞ (fun z => d.Y (d.unshear (l, z))) (shearBase d l) := by
    show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => d.Y ((z.1, z.2 - d.tilt l * z.1) : ℝ × ℝ)) _
    exact hY.comp (by fun_prop) (fun z hz => hz)
  exact (hX'.comp hc hmaps).clm_apply hYs

theorem fieldN_smooth (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => fieldN d (l, z)) (shearBase d l) := by
  show ContDiffOn ℝ ∞ (fun z => Frenet.curvature d.axis l *
    inner ℝ (movingField d (l, z)) (Frenet.normal d.axis l)) _
  exact contDiffOn_const.mul ((movingField_smooth hd l).inner ℝ contDiffOn_const)

theorem fieldL_smooth (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => fieldL d (l, z)) (shearBase d l) := by
  show ContDiffOn ℝ ∞ (fun z => inner ℝ (movingField d (l, z)) (Frenet.binormal d.axis l) /
    Frenet.curvature d.axis l) _
  exact ((movingField_smooth hd l).inner ℝ contDiffOn_const).div_const _

theorem fieldT_smooth (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => fieldT d (l, z)) (shearBase d l) := by
  show ContDiffOn ℝ ∞ (fun z => inner ℝ (movingField d (l, z)) (deriv d.axis l)) _
  exact (movingField_smooth hd l).inner ℝ contDiffOn_const

/-- The norm of `B/F` in the moving variables: `|B/F|² = 1/(1 + x)²`. -/
theorem norm_movingField (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) : ‖movingField d (l, z)‖ ^ 2 = invStrength (l, z) := by
  have hu : ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
  have hvel := hd.velocity _ hu
  have hstr := hd.strength _ hu
  have hpos : 0 < 1 + z.1 := hd.strength_pos (d.unshear (l, z)) hz
  have e : (d.unshear (l, z)).1 = z.1 := rfl
  simp only [e] at hvel hstr
  have h1 : (1 + z.1) ^ 2 * ‖movingField d (l, z)‖ = 1 + z.1 := by
    have := congrArg norm hvel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hpos 2), hstr] at this
    exact this.symm
  have h2 : (1 + z.1) * ‖movingField d (l, z)‖ = 1 := by
    have : (1 + z.1) * ((1 + z.1) * ‖movingField d (l, z)‖) = (1 + z.1) * 1 := by
      rw [mul_one, ← mul_assoc, ← sq]
      exact h1
    exact mul_left_cancel₀ hpos.ne' this
  rw [eq_inv_of_mul_eq_one_right h2, invStrength, inv_pow]

/-- The norm in the frame `(T, N, L)`. -/
theorem norm_sq_frame (hd : IsStrengthDisk V B p d) (l : ℝ) (w : E3) :
    ‖w‖ ^ 2 = inner ℝ w (deriv d.axis l) ^ 2 + inner ℝ w (Frenet.normal d.axis l) ^ 2 +
      inner ℝ w (Frenet.binormal d.axis l) ^ 2 := by
  have hs := Frame.frame_sum hd.smooth_axis hd.unit_speed hd.curvature_pos l w
  rw [← real_inner_self_eq_norm_sq]
  calc inner ℝ w w = inner ℝ w (inner ℝ w (deriv d.axis l) • deriv d.axis l +
        inner ℝ w (Frenet.normal d.axis l) • Frenet.normal d.axis l +
        inner ℝ w (Frenet.binormal d.axis l) • Frenet.binormal d.axis l) := by rw [← hs]
    _ = _ := by
      simp only [inner_add_right, inner_smul_right]
      ring

/-- `|B/F|²` in the metric `diag(1/K, K, 1)` of `(N/k, kL, T)`. -/
theorem field_metric (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    (d.data.K l)⁻¹ * (fieldN d (l, z) * fieldN d (l, z)) +
      d.data.K l * (fieldL d (l, z) * fieldL d (l, z)) + fieldT d (l, z) * fieldT d (l, z) =
      invStrength (l, z) := by
  rw [← norm_movingField hd hz, norm_sq_frame hd l]
  have hk := (hd.curvature_pos l).ne'
  simp only [fieldN, fieldL, fieldT, Data.K, Disk.data]
  field_simp
  ring

/-! ### Jets with axial factors -/

theorem jetPoly_axial_mul (c : ℝ → ℝ) (G : ℝ × ℝ × ℝ → ℝ) (N : ℕ) :
    jetPoly (fun x => c x.1 * G x) N = axial c * jetPoly G N :=
  poly_ext fun i j => by
    rw [show coeff (axial c * jetPoly G N) i j = c * coeff (jetPoly G N) i j by
      rw [coeff, axial, coeff_C_mul]; rfl]
    rw [cf_jetPoly, cf_jetPoly]
    split_ifs
    · funext l
      exact jet_const_mul (c l) (fun z => G (l, z)) i j
    · simp

/-- The normal pivot from the frame link. -/
theorem norm_of_velocity (hd : IsStrengthDisk V B p d)
    (hv : Close 5 (actualField d) (d.data.velocity (actualShape d))) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → degreePart (d.data.normResidual (actualShape d)) m = 0 := by
  intro m _ hm4
  refine degreePart_zero_of_highOrder (HighOrder.of_le (by omega : m + 1 ≤ 5) ?_)
  have hW := fun l => shearBase_isOpen (d := d) l
  have h0 := zero_mem_shearBase hd
  have hN := fieldN_smooth hd
  have hL := fieldL_smooth hd
  have hT := fieldT_smooth hd
  set W := d.data.velocity (actualShape d) with hWdef
  -- the physical identity on the jets
  have hsum : jetPoly (fun x => (d.data.K x.1)⁻¹ * (fieldN d x * fieldN d x) +
      d.data.K x.1 * (fieldL d x * fieldL d x) + fieldT d x * fieldT d x) 4 =
      jetPoly invStrength 4 :=
    jetPoly_congr hW h0 (fun l z hz => field_metric hd hz) 4
  have hsN : ∀ l, ContDiffOn ℝ ∞ (fun z => (d.data.K l)⁻¹ * (fieldN d (l, z) * fieldN d (l, z)))
      (shearBase d l) := fun l => contDiffOn_const.mul ((hN l).mul (hN l))
  have hsL : ∀ l, ContDiffOn ℝ ∞ (fun z => d.data.K l * (fieldL d (l, z) * fieldL d (l, z)))
      (shearBase d l) := fun l => contDiffOn_const.mul ((hL l).mul (hL l))
  rw [jetPoly_add hW h0 (fun l => (hsN l).add (hsL l)) (fun l => (hT l).mul (hT l)),
    jetPoly_add hW h0 hsN hsL,
    jetPoly_axial_mul (fun l => (d.data.K l)⁻¹) (fun x => fieldN d x * fieldN d x),
    jetPoly_axial_mul d.data.K (fun x => fieldL d x * fieldL d x)] at hsum
  have mN := jetPoly_mul (F := fieldN d) (G := fieldN d) hW h0 hN hN 4
  have mL := jetPoly_mul (F := fieldL d) (G := fieldL d) hW h0 hL hL 4
  have mT := jetPoly_mul (F := fieldT d) (G := fieldT d) hW h0 hT hT 4
  have hI := jetPoly_invStrength_le (by norm_num : 2 ≤ 4) le_rfl
  have dN := hv.N
  have dL := hv.L
  have dT := hv.T
  simp only [actualField] at dN dL dT
  have key : d.data.normResidual (actualShape d) =
      (axial (fun l => (d.data.K l)⁻¹) * jetPoly (fun x => fieldN d x * fieldN d x) 4 +
          axial d.data.K * jetPoly (fun x => fieldL d x * fieldL d x) 4 +
          jetPoly (fun x => fieldT d x * fieldT d x) 4 - jetPoly invStrength 4) +
        (jetPoly invStrength 4 - Data.invF) -
        axial (fun l => (d.data.K l)⁻¹) *
          (jetPoly (fun x => fieldN d x * fieldN d x) 4 - jetPoly (fieldN d) 4 * jetPoly (fieldN d) 4) -
        axial d.data.K *
          (jetPoly (fun x => fieldL d x * fieldL d x) 4 - jetPoly (fieldL d) 4 * jetPoly (fieldL d) 4) -
        (jetPoly (fun x => fieldT d x * fieldT d x) 4 - jetPoly (fieldT d) 4 * jetPoly (fieldT d) 4) +
        axial (fun l => (d.data.K l)⁻¹) * ((W.N - jetPoly (fieldN d) 4) * W.N +
          jetPoly (fieldN d) 4 * (W.N - jetPoly (fieldN d) 4)) +
        axial d.data.K * ((W.L - jetPoly (fieldL d) 4) * W.L +
          jetPoly (fieldL d) 4 * (W.L - jetPoly (fieldL d) 4)) +
        ((W.T - jetPoly (fieldT d) 4) * W.T + jetPoly (fieldT d) 4 * (W.T - jetPoly (fieldT d) 4)) := by
    simp only [Data.normResidual, Data.metric, hWdef]
    ring
  rw [key, hsum, sub_self, zero_add]
  exact (((((((hI.sub (mN.mul_left _)).sub (mL.mul_left _)).sub mT).add
    (((dN.mul_right _).add (dN.mul_left _)).mul_left _)).add
    (((dL.mul_right _).add (dL.mul_left _)).mul_left _)).add
    ((dT.mul_right _).add (dT.mul_left _))))

end

end QS.RankDisk
