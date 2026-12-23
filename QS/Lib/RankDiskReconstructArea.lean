module

public import QS.Lib.RankDiskReconstructVelocity
import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskFrame
import QS.Lib.RankDiskFrameAxis
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The binormal (area) pivot from the frame link.

`det(∂ₓX, ∂_z X, B/F) = q/F` in the moving variables: the shear has determinant one,
`B/F = q Xₗ - H_y Xₓ + Hₓ X_y` (`velocity`) and `(1 + x)² ⟪Xₓ, X_y × Xₗ⟫ = 1` (`area`). In the
basis `(N/k, kL, T)` (determinant one, `det_frame`) the components of `∂ₓX`, `∂_z X` are the
partial derivatives of the actual components `(n, v, w)` (`partial_normal` etc.), whose jets
are `Xu`, `Xv` of the actual shape (`jetPoly_du`, `jetPoly_dv`). With the frame link
`jet_velocity` for `B/F` this gives `jet_area` (`area_of_velocity`).

The bookkeeping uses `JetEq N P F` (`P` has the jets of `F` through degree `N`) with the rules
for sums, differences and products (`JetEq.add`, `JetEq.sub`, `JetEq.mul`, `JetEq.det`). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

/-! ### Jet bookkeeping -/

variable {Wl : ℝ → Set (ℝ × ℝ)}

/-- Open slices containing the center. -/
structure Slices (Wl : ℝ → Set (ℝ × ℝ)) : Prop where
  isOpen : ∀ l, IsOpen (Wl l)
  center : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l

/-- Smooth slices. -/
def SmoothSl (Wl : ℝ → Set (ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l)

theorem SmoothSl.add {F G : ℝ × ℝ × ℝ → ℝ} (hF : SmoothSl Wl F) (hG : SmoothSl Wl G) :
    SmoothSl Wl (fun x => F x + G x) := fun l => (hF l).add (hG l)

theorem SmoothSl.sub {F G : ℝ × ℝ × ℝ → ℝ} (hF : SmoothSl Wl F) (hG : SmoothSl Wl G) :
    SmoothSl Wl (fun x => F x - G x) := fun l => (hF l).sub (hG l)

theorem SmoothSl.mul {F G : ℝ × ℝ × ℝ → ℝ} (hF : SmoothSl Wl F) (hG : SmoothSl Wl G) :
    SmoothSl Wl (fun x => F x * G x) := fun l => (hF l).mul (hG l)

/-- `P` has the jets of `F` through degree `N`. -/
def JetEq (N : ℕ) (P : Poly) (F : ℝ × ℝ × ℝ → ℝ) : Prop :=
  HighOrder (N + 1) (jetPoly F N - P)

theorem jetPoly_sub (hs : Slices Wl) {F G : ℝ × ℝ × ℝ → ℝ} (hF : SmoothSl Wl F)
    (hG : SmoothSl Wl G) (N : ℕ) :
    jetPoly (fun x => F x - G x) N = jetPoly F N - jetPoly G N :=
  poly_ext fun i j => by
    rw [cf_sub, cf_jetPoly, cf_jetPoly, cf_jetPoly]
    split_ifs
    · funext l
      exact jet_sub (hs.isOpen l) (hs.center l) (hF l) (hG l) i j
    · simp

theorem JetEq.add (hs : Slices Wl) {N : ℕ} {P Q : Poly} {F G : ℝ × ℝ × ℝ → ℝ}
    (hF : SmoothSl Wl F) (hG : SmoothSl Wl G) (h1 : JetEq N P F) (h2 : JetEq N Q G) :
    JetEq N (P + Q) (fun x => F x + G x) := by
  unfold JetEq at *
  rw [jetPoly_add hs.isOpen hs.center hF hG]
  convert h1.add h2 using 1
  ring

theorem JetEq.sub (hs : Slices Wl) {N : ℕ} {P Q : Poly} {F G : ℝ × ℝ × ℝ → ℝ}
    (hF : SmoothSl Wl F) (hG : SmoothSl Wl G) (h1 : JetEq N P F) (h2 : JetEq N Q G) :
    JetEq N (P - Q) (fun x => F x - G x) := by
  unfold JetEq at *
  rw [jetPoly_sub hs hF hG]
  convert h1.sub h2 using 1
  ring

theorem JetEq.mul (hs : Slices Wl) {N : ℕ} {P Q : Poly} {F G : ℝ × ℝ × ℝ → ℝ}
    (hF : SmoothSl Wl F) (hG : SmoothSl Wl G) (h1 : JetEq N P F) (h2 : JetEq N Q G) :
    JetEq N (P * Q) (fun x => F x * G x) := by
  unfold JetEq at *
  have hm := jetPoly_mul (F := F) (G := G) hs.isOpen hs.center hF hG N
  have key : jetPoly (fun x => F x * G x) N - P * Q =
      (jetPoly (fun x => F x * G x) N - jetPoly F N * jetPoly G N) +
        (jetPoly F N - P) * jetPoly G N + P * (jetPoly G N - Q) := by
    ring
  rw [key]
  exact (hm.add (h1.mul_right _)).add (h2.mul_left _)

theorem JetEq.congr (hs : Slices Wl) {N : ℕ} {P : Poly} {F G : ℝ × ℝ × ℝ → ℝ}
    (h : ∀ l, Set.EqOn (fun z => F (l, z)) (fun z => G (l, z)) (Wl l)) (hF : JetEq N P F) :
    JetEq N P G := by
  unfold JetEq at *
  rwa [← jetPoly_congr hs.isOpen hs.center h N]

theorem JetEq.of_le {M N : ℕ} {P : Poly} {F : ℝ × ℝ × ℝ → ℝ} (h : M ≤ N) (hF : JetEq N P F) :
    JetEq M P F := by
  unfold JetEq at *
  have := (hF.of_le (by omega : M + 1 ≤ N + 1)).sub (jetPoly_trunc F h)
  convert this using 1
  ring

/-- The determinant of three triples has the jets of the determinant of their components. -/
theorem JetEq.det (hs : Slices Wl) {N : ℕ} {A B C : Triple}
    {aN aL aT bN bL bT cN cL cT : ℝ × ℝ × ℝ → ℝ}
    (saN : SmoothSl Wl aN) (saL : SmoothSl Wl aL) (saT : SmoothSl Wl aT)
    (sbN : SmoothSl Wl bN) (sbL : SmoothSl Wl bL) (sbT : SmoothSl Wl bT)
    (scN : SmoothSl Wl cN) (scL : SmoothSl Wl cL) (scT : SmoothSl Wl cT)
    (haN : JetEq N A.N aN) (haL : JetEq N A.L aL) (haT : JetEq N A.T aT)
    (hbN : JetEq N B.N bN) (hbL : JetEq N B.L bL) (hbT : JetEq N B.T bT)
    (hcN : JetEq N C.N cN) (hcL : JetEq N C.L cL) (hcT : JetEq N C.T cT) :
    JetEq N (det A B C) (fun x => (aL x * bT x - aT x * bL x) * cN x +
      (aT x * bN x - aN x * bT x) * cL x + (aN x * bL x - aL x * bN x) * cT x) := by
  have t1 := (((haL.mul hs saL sbT hbT).sub hs (saL.mul sbT) (saT.mul sbL)
    (haT.mul hs saT sbL hbL))).mul hs ((saL.mul sbT).sub (saT.mul sbL)) scN hcN
  have t2 := (((haT.mul hs saT sbN hbN).sub hs (saT.mul sbN) (saN.mul sbT)
    (haN.mul hs saN sbT hbT))).mul hs ((saT.mul sbN).sub (saN.mul sbT)) scL hcL
  have t3 := (((haN.mul hs saN sbL hbL).sub hs (saN.mul sbL) (saL.mul sbN)
    (haL.mul hs saL sbN hbN))).mul hs ((saN.mul sbL).sub (saL.mul sbN)) scT hcT
  have s12 := t1.add hs (((saL.mul sbT).sub (saT.mul sbL)).mul scN)
    (((saT.mul sbN).sub (saN.mul sbT)).mul scL) t2
  exact s12.add hs ((((saL.mul sbT).sub (saT.mul sbL)).mul scN).add
    (((saT.mul sbN).sub (saN.mul sbT)).mul scL)) (((saN.mul sbL).sub (saL.mul sbN)).mul scT) t3

/-! ### The determinant in the frame -/

variable {V : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : RankOne.Disk}

/-- The determinant formula of `det` on real triples. -/
def detR (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  (a2 * b3 - a3 * b2) * c1 + (a3 * b1 - a1 * b3) * c2 + (a1 * b2 - a2 * b1) * c3

theorem detR_scale {k : ℝ} (hk : k ≠ 0) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    detR (k * a1) (a2 / k) a3 (k * b1) (b2 / k) b3 (k * c1) (c2 / k) c3 =
      detR a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
  unfold detR
  field_simp

/-- The triple product in coordinates of an orthonormal-like triple `(n, ℓ, t)`. -/
theorem detR_inner (a b c n ℓ t : E3) :
    detR (inner ℝ a n) (inner ℝ a ℓ) (inner ℝ a t) (inner ℝ b n) (inner ℝ b ℓ) (inner ℝ b t)
      (inner ℝ c n) (inner ℝ c ℓ) (inner ℝ c t) =
      inner ℝ (cross a b) c * inner ℝ (cross n ℓ) t := by
  unfold detR
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

theorem inner_cross_frame (hd : IsStrengthDisk V B p d) (l : ℝ) :
    inner ℝ (cross (Frenet.normal d.axis l) (Frenet.binormal d.axis l)) (deriv d.axis l) = 1 := by
  rw [inner_cross_eq, Frame.cross_binormal_tangent hd.smooth_axis hd.unit_speed hd.curvature_pos l,
    real_inner_self_eq_norm_sq, Frame.norm_normal hd.curvature_pos l, one_pow]

/-- The determinant of the components in `(N/k, kL, T)` is the triple product. -/
theorem det_frame (hd : IsStrengthDisk V B p d) (l : ℝ) (a b c : E3) :
    let k := Frenet.curvature d.axis l
    let n := Frenet.normal d.axis l
    let ℓ := Frenet.binormal d.axis l
    let t := deriv d.axis l
    detR (k * inner ℝ a n) (inner ℝ a ℓ / k) (inner ℝ a t) (k * inner ℝ b n) (inner ℝ b ℓ / k)
      (inner ℝ b t) (k * inner ℝ c n) (inner ℝ c ℓ / k) (inner ℝ c t) =
      inner ℝ (cross a b) c := by
  intro k n ℓ t
  rw [detR_scale (hd.curvature_pos l).ne', detR_inner, inner_cross_frame hd l, mul_one]

/-! ### The partial derivatives of the actual components -/

/-- The chart in the moving variables at the longitude `l`. -/
def chartMoving (d : RankOne.Disk) (l : ℝ) (z : ℝ × ℝ) : E3 := d.X (l, d.unshear (l, z))

theorem chartMoving_smooth (hd : IsStrengthDisk V B p d) (l : ℝ) :
    ContDiffOn ℝ ∞ (chartMoving d l) (shearBase d l) := by
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ))
      (shearBase d l) := by
    show ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => ((l, z.1, z.2 - d.tilt l * z.1) : ℝ × ℝ × ℝ)) _
    fun_prop
  exact hd.smooth.comp hc fun z hz => ⟨trivial, hz⟩

theorem hasFDerivAt_chartMoving (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    HasFDerivAt (chartMoving d l) (fderiv ℝ (chartMoving d l) z) z :=
  (((chartMoving_smooth hd l).differentiableOn (by simp) z hz).differentiableAt
    ((shearBase_isOpen l).mem_nhds hz)).hasFDerivAt

/-- The derivative of a scaled frame component of a moving vector. -/
theorem fderiv_component {f : ℝ × ℝ → E3} {z : ℝ × ℝ} (hf : HasFDerivAt f (fderiv ℝ f z) z)
    (c n : E3) (κ : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => κ * inner ℝ (f z - c) n) z v = κ * inner ℝ (fderiv ℝ f z v) n := by
  have h := ((innerSL ℝ n).hasFDerivAt.comp z (hf.sub_const c)).const_mul κ
  have e : (fun z => κ * inner ℝ (f z - c) n) = fun z => κ * ((innerSL ℝ n) ∘ fun z => f z - c) z := by
    funext w
    simp [real_inner_comm]
  rw [e, h.fderiv]
  simp [real_inner_comm]

theorem normal_eq (l : ℝ) (z : ℝ × ℝ) :
    d.normal (l, z) = Frenet.curvature d.axis l *
      inner ℝ (chartMoving d l z - d.axis l) (Frenet.normal d.axis l) := rfl

theorem binormal_eq' (l : ℝ) (z : ℝ × ℝ) :
    d.binormal (l, z) = (Frenet.curvature d.axis l)⁻¹ *
      inner ℝ (chartMoving d l z - d.axis l) (Frenet.binormal d.axis l) := by
  simp only [Disk.binormal, Disk.displacement, chartMoving]
  ring

theorem tangent_eq' (l : ℝ) (z : ℝ × ℝ) :
    d.tangent (l, z) = 1 * inner ℝ (chartMoving d l z - d.axis l) (deriv d.axis l) := by
  simp only [Disk.tangent, Disk.displacement, chartMoving, one_mul]

theorem partial_normal (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ} (hz : z ∈ shearBase d l)
    (v : ℝ × ℝ) : partialAlong v d.normal (l, z) = Frenet.curvature d.axis l *
      inner ℝ (fderiv ℝ (chartMoving d l) z v) (Frenet.normal d.axis l) := by
  show fderiv ℝ (fun z => d.normal (l, z)) z v = _
  simp only [normal_eq]
  exact fderiv_component (hasFDerivAt_chartMoving hd hz) _ _ _ v

theorem partial_binormal (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) (v : ℝ × ℝ) : partialAlong v d.binormal (l, z) =
      inner ℝ (fderiv ℝ (chartMoving d l) z v) (Frenet.binormal d.axis l) /
        Frenet.curvature d.axis l := by
  show fderiv ℝ (fun z => d.binormal (l, z)) z v = _
  simp only [binormal_eq']
  rw [fderiv_component (hasFDerivAt_chartMoving hd hz) _ _ _ v, div_eq_inv_mul]

theorem partial_tangent (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) (v : ℝ × ℝ) : partialAlong v d.tangent (l, z) =
      inner ℝ (fderiv ℝ (chartMoving d l) z v) (deriv d.axis l) := by
  show fderiv ℝ (fun z => d.tangent (l, z)) z v = _
  simp only [tangent_eq']
  rw [fderiv_component (hasFDerivAt_chartMoving hd hz) _ _ _ v, one_mul]

theorem normal_smooth (hd : IsStrengthDisk V B p d) : SmoothSl (shearBase d) d.normal := fun l => by
  show ContDiffOn ℝ ∞ (fun z => Frenet.curvature d.axis l *
    inner ℝ (chartMoving d l z - d.axis l) (Frenet.normal d.axis l)) _
  exact contDiffOn_const.mul (((chartMoving_smooth hd l).sub contDiffOn_const).inner ℝ
    contDiffOn_const)

theorem binormal_smooth (hd : IsStrengthDisk V B p d) : SmoothSl (shearBase d) d.binormal :=
  fun l => by
    have e : (fun z => d.binormal (l, z)) = fun z => (Frenet.curvature d.axis l)⁻¹ *
        inner ℝ (chartMoving d l z - d.axis l) (Frenet.binormal d.axis l) :=
      funext (binormal_eq' l)
    rw [e]
    exact contDiffOn_const.mul (((chartMoving_smooth hd l).sub contDiffOn_const).inner ℝ
      contDiffOn_const)

theorem tangent_smooth (hd : IsStrengthDisk V B p d) : SmoothSl (shearBase d) d.tangent :=
  fun l => by
    show ContDiffOn ℝ ∞ (fun z => inner ℝ (chartMoving d l z - d.axis l) (deriv d.axis l)) _
    exact ((chartMoving_smooth hd l).sub contDiffOn_const).inner ℝ contDiffOn_const

/-! ### The area identity -/

theorem fderiv_chartMoving (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) (v : ℝ × ℝ) :
    fderiv ℝ (chartMoving d l) z v =
      fderiv ℝ d.X (l, d.unshear (l, z)) (0, v.1, v.2 - d.tilt l * v.1) := by
  have hu : ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
  have hX := hasFDerivAt_X hd hu
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - d.tilt l • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hA : HasFDerivAt (fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ)) A z := by
    have e : (fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ)) =
        fun w => ((l, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) + A w := by
      funext w
      simp [A, Disk.unshear]
    rw [e]
    exact (A.hasFDerivAt).const_add _
  have hc := hX.comp z hA
  have h := hc.fderiv
  show fderiv ℝ (d.X ∘ fun z : ℝ × ℝ => ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ)) z v = _
  rw [h]
  simp [A]

/-- `det(∂ₓX, ∂_z X, B/F) = q/F` in the moving variables. -/
theorem area_moving (hd : IsStrengthDisk V B p d) {l : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ shearBase d l) :
    inner ℝ (cross (fderiv ℝ (chartMoving d l) z (1, 0)) (fderiv ℝ (chartMoving d l) z (0, 1)))
      (movingField d (l, z)) = (d.q ∘ d.unshear) (l, z) * invStrength (l, z) := by
  have hu : ((l, d.unshear (l, z)) : ℝ × ℝ × ℝ) ∈ d.domain := ⟨trivial, hz⟩
  have harea := hd.area _ hu
  have hpos : 0 < 1 + z.1 := hd.strength_pos (d.unshear (l, z)) hz
  have e1 : (d.unshear (l, z)).1 = z.1 := rfl
  simp only [e1] at harea
  rw [fderiv_chartMoving hd hz, fderiv_chartMoving hd hz]
  set D := fderiv ℝ d.X (l, d.unshear (l, z))
  have hx : D (0, (1, 0).1, (1, 0).2 - d.tilt l * (1, 0).1) =
      D (0, 1, 0) - d.tilt l • D (0, 0, 1) := by
    have e : ((0 : ℝ), ((1 : ℝ), (0 : ℝ)).1, ((1 : ℝ), (0 : ℝ)).2 - d.tilt l * ((1 : ℝ), (0 : ℝ)).1) =
        ((0 : ℝ), (1 : ℝ), (0 : ℝ)) - d.tilt l • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e, map_sub, map_smul]
  have hz' : D (0, (0, 1).1, (0, 1).2 - d.tilt l * (0, 1).1) = D (0, 0, 1) := by
    norm_num
  have hV : movingField d (l, z) = d.q (d.unshear (l, z)) • D (1, 0, 0) -
      d.Hy (d.unshear (l, z)) • D (0, 1, 0) + d.Hx (d.unshear (l, z)) • D (0, 0, 1) := by
    show D (d.Y (d.unshear (l, z))) = _
    rw [Disk.Y, clm_triple D, neg_smul, ← sub_eq_add_neg]
  rw [hx, hz', hV]
  have hXx : d.Xx (l, d.unshear (l, z)) = D (0, 1, 0) := rfl
  have hXy : d.Xy (l, d.unshear (l, z)) = D (0, 0, 1) := rfl
  have hXl : d.Xl (l, d.unshear (l, z)) = D (1, 0, 0) := rfl
  rw [hXx, hXy, hXl] at harea
  have key : inner ℝ (cross (D (0, 1, 0) - d.tilt l • D (0, 0, 1)) (D (0, 0, 1)))
      (d.q (d.unshear (l, z)) • D (1, 0, 0) - d.Hy (d.unshear (l, z)) • D (0, 1, 0) +
        d.Hx (d.unshear (l, z)) • D (0, 0, 1)) =
      d.q (d.unshear (l, z)) * inner ℝ (D (0, 1, 0)) (cross (D (0, 0, 1)) (D (1, 0, 0))) := by
    simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [key]
  rw [eq_inv_of_mul_eq_one_right harea]
  rfl

/-! ### The binormal pivot -/

theorem shearSlices (hd : IsStrengthDisk V B p d) : Slices (shearBase d) :=
  ⟨fun l => shearBase_isOpen l, zero_mem_shearBase hd⟩

/-- The binormal pivot from the frame link. -/
theorem area_of_velocity (hd : IsStrengthDisk V B p d)
    (hv : Close 5 (actualField d) (d.data.velocity (actualShape d)))
    (hq : HighOrder 5 (actualSpeed d - d.data.longitudinal)) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 →
      degreePart (d.data.areaResidual (actualShape d)) (m - 1) = 0 := by
  intro m h2 hm4
  refine degreePart_zero_of_highOrder (HighOrder.of_le (by omega : m - 1 + 1 ≤ 4) ?_)
  have hs := shearSlices hd
  have snN := normal_smooth hd
  have snL := binormal_smooth hd
  have snT := tangent_smooth hd
  have spx := fun (F : ℝ × ℝ × ℝ → ℝ) (hF : SmoothSl (shearBase d) F) =>
    partialAlong_smooth (Wl := shearBase d) hs.isOpen hF (1, 0)
  have spz := fun (F : ℝ × ℝ × ℝ → ℝ) (hF : SmoothSl (shearBase d) F) =>
    partialAlong_smooth (Wl := shearBase d) hs.isOpen hF (0, 1)
  -- the jets of the partial derivatives of the components
  have jx : ∀ F, SmoothSl (shearBase d) F → JetEq 3 (du (jetPoly F 5)) (partialAlong (1, 0) F) :=
    fun F hF => by
      have e : du (jetPoly F 5) = jetPoly (partialAlong (1, 0) F) 4 :=
        jetPoly_du hs.isOpen hs.center hF 4
      unfold JetEq
      rw [e]
      have := jetPoly_trunc (partialAlong (1, 0) F) (by norm_num : 3 ≤ 4)
      convert this.neg using 1
      ring
  have jz : ∀ F, SmoothSl (shearBase d) F → JetEq 3 (dv (jetPoly F 5)) (partialAlong (0, 1) F) :=
    fun F hF => by
      have e : dv (jetPoly F 5) = jetPoly (partialAlong (0, 1) F) 4 :=
        jetPoly_dv hs.isOpen hs.center hF 4
      unfold JetEq
      rw [e]
      have := jetPoly_trunc (partialAlong (0, 1) F) (by norm_num : 3 ≤ 4)
      convert this.neg using 1
      ring
  -- the jets of the field components
  have jf : ∀ (F : ℝ × ℝ × ℝ → ℝ) (P : Poly), HighOrder 5 (P - jetPoly F 4) → JetEq 3 P F :=
    fun F P h => by
      unfold JetEq
      have := (jetPoly_trunc F (by norm_num : 3 ≤ 4)).add (h.of_le (by norm_num))
      convert this.neg using 1
      ring
  have hfN := fieldN_smooth hd
  have hfL := fieldL_smooth hd
  have hfT := fieldT_smooth hd
  have hdet := JetEq.det hs (spx _ snN) (spx _ snL) (spx _ snT) (spz _ snN) (spz _ snL)
    (spz _ snT) hfN hfL hfT (A := Xu (actualShape d)) (B := Xv (actualShape d))
    (C := d.data.velocity (actualShape d)) (jx _ snN) (jx _ snL) (jx _ snT) (jz _ snN)
    (jz _ snL) (jz _ snT) (jf _ _ hv.N) (jf _ _ hv.L) (jf _ _ hv.T)
  -- the physical identity
  have hdet' := hdet.congr hs (G := fun x => (d.q ∘ d.unshear) x * invStrength x) fun l z hz => by
    simp only [partial_normal hd hz, partial_binormal hd hz, partial_tangent hd hz]
    rw [← area_moving hd hz, ← det_frame hd l]
    simp only [detR, fieldN, fieldL, fieldT]
  -- the right side
  have hqJ : JetEq 3 d.data.longitudinal (d.q ∘ d.unshear) := jf _ _ (by
    have := hq.neg
    rwa [neg_sub] at this)
  have hR : SmoothSl (shearBase d) invStrength := fun l =>
    (invStrength_smooth l).mono fun z hz => hd.strength_pos (d.unshear (l, z)) hz
  have hqs : SmoothSl (shearBase d) (d.q ∘ d.unshear) := sheared_smooth hd.speed_smooth
  have hrhs := hqJ.mul hs hqs hR jetPoly_invStrength
  unfold JetEq at hdet' hrhs
  have := hrhs.sub hdet'
  simp only [Data.areaResidual]
  convert this using 1
  ring

end

end QS.RankDisk
