module

public import QS.Proofs.ZeroMomentExampleMeridian
public import QS.Proofs.CoreExampleMeridian
import QS.Lib.Vector3
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleGeometry
import QS.Proofs.FillingExampleResonant
import QS.Proofs.RotationExampleAction
import QS.Proofs.ZeroMomentExampleField
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The small solid of the signed witness of `ZeroHessianMoments`.

For a meridian label `f` (`IsMeridianLabel`), with `u = t - 1` and `z` about the core `(1, 0)`:

* `exists_starData`: for every `r₀ > 0` there are `r ≤ r₀` and `b = r²/16 ≤ r²` such that `f`
  increases strictly along every ray of the closed disk `u² + z² ≤ r²` (which lies in the
  domain), is positive off the core, and `f ≥ b` on the boundary circle (`IsStarData`). The
  proof is the Taylor estimate `df(c₀ + k) k ≥ ‖k‖²/4` from the Hessian, and
  `f(c₀ + k) ≥ ‖k‖²/8` along rays.
* `IsStarData.signedSolid`: the solid `mSolid f r b = {0 < t, u² + z² < r², f < b}` (in
  `t = R²`) has every field of `SignedSolid` except two, which are hypotheses: it is an open
  solid torus, and its leaves are connected.

The meridian section is a smooth disk by `exists_meridianChart_of_star`
(`ZeroMomentExampleChart`), so the solid is an open solid torus. The leaves are
connected by their charts (`ZeroMomentExampleLeaf`). -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample CoreExample Real
open scoped ContDiff

/-- The meridian section `{t > 0, (t - 1)² + z² < r², f < b}`. -/
def mSection (f : ℝ × ℝ → ℝ) (r b : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ (p.1 - 1) ^ 2 + p.2 ^ 2 < r ^ 2 ∧ f p < b}

/-- The solid of revolution of `mSection f r b`. -/
def mSolid (f : ℝ × ℝ → ℝ) (r b : ℝ) : Set E3 :=
  {x | 0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2 ∧ f (mer x) < b}

/-- Star-shaped levels of `f` in the closed meridian disk of radius `r` about `(1, 0)`, and
`f ≥ b` on its boundary circle. -/
structure IsStarData (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (r b : ℝ) : Prop where
  r_pos : 0 < r
  r_lt : r ^ 2 < 1
  b_pos : 0 < b
  disk : ∀ u z : ℝ, u ^ 2 + z ^ 2 ≤ r ^ 2 → ((1 + u, z) : ℝ × ℝ) ∈ D
  star : ∀ u z : ℝ, 0 < u ^ 2 + z ^ 2 → u ^ 2 + z ^ 2 ≤ r ^ 2 →
    0 < u * pt f (1 + u, z) + z * pz f (1 + u, z)
  pos : ∀ u z : ℝ, 0 < u ^ 2 + z ^ 2 → u ^ 2 + z ^ 2 ≤ r ^ 2 → 0 < f (1 + u, z)
  boundary : ∀ u z : ℝ, u ^ 2 + z ^ 2 = r ^ 2 → b ≤ f (1 + u, z)

variable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-! ### Star data from the Hessian -/

theorem norm_sq_le_add (k : ℝ × ℝ) : ‖k‖ ^ 2 ≤ k.1 ^ 2 + k.2 ^ 2 := by
  rw [Prod.norm_def]
  rcases max_cases ‖k.1‖ ‖k.2‖ with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm, Real.norm_eq_abs, sq_abs] <;>
    nlinarith [sq_nonneg k.1, sq_nonneg k.2]

theorem add_le_norm_sq (k : ℝ × ℝ) : k.1 ^ 2 + k.2 ^ 2 ≤ 2 * ‖k‖ ^ 2 := by
  have h1 : |k.1| ≤ ‖k‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le k
  have h2 : |k.2| ≤ ‖k‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le k
  have e1 : k.1 ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e2 : k.2 ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

theorem core_add (u z : ℝ) : ((1, 0) : ℝ × ℝ) + (u, z) = (1 + u, z) := by
  ext <;> simp

theorem norm_lt_of_sq {u z r δ : ℝ} (hr : 0 < r) (hrδ : r < δ) (h : u ^ 2 + z ^ 2 ≤ r ^ 2) :
    ‖((u, z) : ℝ × ℝ)‖ < δ := by
  have hu : |u| ≤ r := abs_le.2 ⟨by nlinarith [sq_nonneg z], by nlinarith [sq_nonneg z]⟩
  have hz : |z| ≤ r := abs_le.2 ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
  have : ‖((u, z) : ℝ × ℝ)‖ ≤ r :=
    norm_prod_le_iff.2 ⟨by rw [Real.norm_eq_abs]; exact hu, by rw [Real.norm_eq_abs]; exact hz⟩
  linarith

namespace IsMeridianLabel

/-- **The Taylor estimate.** Near the core, `df(c₀ + k) k ≥ ‖k‖²/4`, from `df(c₀) = 0` and
`D²f(c₀)(k, k) = k₁²/2 + 2k₂² ≥ ‖k‖²/2`. -/
theorem exists_radius (h : IsMeridianLabel D f) : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ × ℝ, ‖k‖ < δ →
    ((1, 0) : ℝ × ℝ) + k ∈ D ∧ ‖k‖ ^ 2 / 4 ≤ fderiv ℝ f ((1, 0) + k) k := by
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (1, 0)) (1, 0) :=
    (((h.smooth.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).contDiffAt
      (h.isOpen.mem_nhds h.core)).differentiableAt (by simp)).hasFDerivAt
  have hev := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hdf).def (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.1 h.isOpen _ h.core
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk => ⟨hball ?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hk (min_le_right _ _)
  · have e := @hδ₁' k (by rw [dist_zero_right]; exact lt_of_lt_of_le hk (min_le_left _ _))
    rw [h.critical, sub_zero] at e
    have hle := (fderiv ℝ f ((1, 0) + k) - fderiv ℝ (fderiv ℝ f) (1, 0) k).le_opNorm k
    rw [ContinuousLinearMap.sub_apply, h.hessian, Real.norm_eq_abs] at hle
    have hb := mul_le_mul_of_nonneg_right e (norm_nonneg k)
    have habs := (abs_le.1 (hle.trans hb)).1
    have hn := norm_sq_le_add k
    nlinarith [sq_nonneg k.2]

/-- Along the ray, `f(c₀ + k) ≥ ‖k‖²/8`. -/
theorem lower_bound (h : IsMeridianLabel D f) {δ : ℝ} (hδ : ∀ k : ℝ × ℝ, ‖k‖ < δ →
    ((1, 0) : ℝ × ℝ) + k ∈ D ∧ ‖k‖ ^ 2 / 4 ≤ fderiv ℝ f ((1, 0) + k) k)
    {k : ℝ × ℝ} (hk : ‖k‖ < δ) : ‖k‖ ^ 2 / 8 ≤ f ((1, 0) + k) := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖s • k‖ < δ := fun s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖k‖ ≤ 1 * ‖k‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg k)
      _ < δ := by rw [one_mul]; exact hk
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => f ((1, 0) + s • k) - s ^ 2 * ‖k‖ ^ 2 / 8)
      (fderiv ℝ f ((1, 0) + s • k) k - s * ‖k‖ ^ 2 / 4) s := by
    intro s hs
    have hf : DifferentiableAt ℝ f ((1, 0) + s • k) :=
      differentiableAt_of_smooth h.isOpen h.smooth (hδ _ (hmem s hs)).1
    have hray : HasDerivAt (fun s : ℝ => ((1, 0) : ℝ × ℝ) + s • k) k s := by
      simpa using ((hasDerivAt_id s).smul_const k).const_add ((1, 0) : ℝ × ℝ)
    have h1 := hf.hasFDerivAt.comp_hasDerivAt s hray
    have h2 := ((hasDerivAt_pow 2 s).mul_const (‖k‖ ^ 2)).div_const 8
    refine (h1.sub h2).congr_deriv ?_
    norm_num
    ring
  have hmono : MonotoneOn (fun s : ℝ => f ((1, 0) + s • k) - s ^ 2 * ‖k‖ ^ 2 / 8)
      (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Icc] at hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    rw [(hd s hsI).deriv]
    have hb := (hδ _ (hmem s hsI)).2
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1] at hb
    have h3 : s * (s * ‖k‖ ^ 2 / 4) ≤ s * fderiv ℝ f ((1, 0) + s • k) k := by nlinarith [hb]
    have h4 := le_of_mul_le_mul_left h3 hs.1
    linarith
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [zero_smul, add_zero, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, zero_div, sub_zero, one_pow, one_mul] at h01
  rw [h.value] at h01
  linarith

/-- **Star data for every small radius.** -/
theorem exists_starData (h : IsMeridianLabel D f) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ r b : ℝ, r ≤ r₀ ∧ b ≤ r ^ 2 ∧ IsStarData D f r b := by
  obtain ⟨δ, hδ, hk⟩ := h.exists_radius
  have hr0 : 0 < min (min r₀ (1 / 2)) (δ / 2) := lt_min (lt_min hr₀ (by norm_num)) (by linarith)
  have hr1 : min (min r₀ (1 / 2)) (δ / 2) ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrδ : min (min r₀ (1 / 2)) (δ / 2) < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨min (min r₀ (1 / 2)) (δ / 2), (min (min r₀ (1 / 2)) (δ / 2)) ^ 2 / 16,
    (min_le_left _ _).trans (min_le_left _ _),
    by have := sq_nonneg (min (min r₀ (1 / 2)) (δ / 2)); linarith, ?_⟩
  set r := min (min r₀ (1 / 2)) (δ / 2)
  have hpos : ∀ u z : ℝ, 0 < u ^ 2 + z ^ 2 → 0 < ‖((u, z) : ℝ × ℝ)‖ ^ 2 := fun u z h0 => by
    have := add_le_norm_sq ((u, z) : ℝ × ℝ)
    simp only at this
    linarith
  exact {
    r_pos := hr0
    r_lt := by nlinarith
    b_pos := by positivity
    disk := fun u z huz => by
      have := (hk _ (norm_lt_of_sq hr0 hrδ huz)).1
      rwa [core_add] at this
    star := fun u z h0 h1 => by
      have hb := (hk _ (norm_lt_of_sq hr0 hrδ h1)).2
      rw [core_add, apply_pair] at hb
      have := hpos u z h0
      show 0 < u * fderiv ℝ f (1 + u, z) (1, 0) + z * fderiv ℝ f (1 + u, z) (0, 1)
      linarith
    pos := fun u z h0 h1 => by
      have hb := h.lower_bound hk (norm_lt_of_sq hr0 hrδ h1)
      rw [core_add] at hb
      have := hpos u z h0
      linarith
    boundary := fun u z h1 => by
      have hb := h.lower_bound hk (norm_lt_of_sq hr0 hrδ h1.le)
      rw [core_add] at hb
      have := add_le_norm_sq ((u, z) : ℝ × ℝ)
      simp only at this
      linarith }

end IsMeridianLabel

/-! ### The solid -/

theorem mer_eq (x : E3) : mer x = (1 + (q x - 1), x 2) := by simp [mer]

namespace IsStarData

variable {r b : ℝ}

theorem mer_mem (hs : IsStarData D f r b) {x : E3} (hx : (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2) :
    mer x ∈ D := by
  rw [mer_eq]; exact hs.disk _ _ hx

theorem continuousOn_disk (h : IsMeridianLabel D f) (hs : IsStarData D f r b) :
    ContinuousOn (fun x => f (mer x)) (Axi.meridianDisk r) :=
  h.smooth.continuousOn.comp continuous_mer.continuousOn fun _ hx => hs.mer_mem hx

theorem label_pos (hs : IsStarData D f r b) {x : E3} (hx : x ∈ Axi.meridianDisk r)
    (hxΓ : x ∉ Γ) : 0 < f (mer x) := by
  rw [mer_eq]; exact hs.pos _ _ (Axi.sq_ne_zero_of_not_Γ hxΓ) hx

theorem label_Γ (h : IsMeridianLabel D f) {x : E3} (hx : x ∈ Γ) : f (mer x) = 0 := by
  rw [mer_Γ hx]; exact h.value

theorem isOpen_mSolid (h : IsMeridianLabel D f) (hs : IsStarData D f r b) (t : ℝ) :
    IsOpen (mSolid f r t) := by
  have hO : IsOpen {x : E3 | 0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2} :=
    (isOpen_lt continuous_const continuous_q).inter
      (isOpen_lt (((continuous_q.sub continuous_const).pow 2).add (continuous_coord2.pow 2))
        continuous_const)
  have hc : ContinuousOn (fun x => f (mer x))
      {x : E3 | 0 < q x ∧ (q x - 1) ^ 2 + x 2 ^ 2 < r ^ 2} :=
    (hs.continuousOn_disk h).mono fun x hx => le_of_lt hx.2
  have := hc.isOpen_inter_preimage hO (isOpen_Iio (a := t))
  convert this using 1
  ext x
  simp only [mSolid, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
  tauto

/-- A leaf of the solid is a level of `v` in the closed meridian disk. -/
theorem leaf_eq (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 b) :
    leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t =
      Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' {t} := by
  ext x
  constructor
  · rintro ⟨⟨⟨_, hd, _⟩, _⟩, hxt⟩
    exact ⟨le_of_lt hd, hxt⟩
  · rintro ⟨hd, hxt⟩
    have hxt' : f (mer x) = t := hxt
    refine ⟨⟨⟨Axi.q_pos_of_disk hs.r_lt hd, ?_, by rw [hxt']; exact ht.2⟩, fun hΓ => ?_⟩, hxt⟩
    · rcases lt_or_eq_of_le (show (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2 from hd) with h' | h'
      · exact h'
      · have := hs.boundary _ _ h'
        rw [← mer_eq x, hxt'] at this
        exact absurd ht.2 (not_lt.2 this)
    · rw [label_Γ h hΓ] at hxt'
      exact absurd hxt' ht.1.ne

/-- Everything up to the level `t` is the sublevel of `v` in the closed meridian disk. -/
theorem inside_eq (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 b) :
    inside (mSolid f r b) Γ (fun x => f (mer x)) t =
      Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' Set.Iic t := by
  ext x
  constructor
  · rintro (hΓ | ⟨⟨⟨_, hd, _⟩, _⟩, hxt⟩)
    · refine ⟨?_, ?_⟩
      · show (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2
        rw [hΓ.1, hΓ.2]; simpa using sq_nonneg r
      · show f (mer x) ≤ t
        rw [label_Γ h hΓ]; exact ht.1.le
    · exact ⟨le_of_lt hd, hxt⟩
  · rintro ⟨hd, hxt⟩
    have hxt' : f (mer x) ≤ t := hxt
    by_cases hΓ : x ∈ Γ
    · exact Or.inl hΓ
    · refine Or.inr ⟨⟨⟨Axi.q_pos_of_disk hs.r_lt hd, ?_, lt_of_le_of_lt hxt' ht.2⟩, hΓ⟩, hxt'⟩
      rcases lt_or_eq_of_le (show (q x - 1) ^ 2 + x 2 ^ 2 ≤ r ^ 2 from hd) with h' | h'
      · exact h'
      · have := hs.boundary _ _ h'
        rw [← mer_eq x] at this
        exact absurd (lt_of_le_of_lt hxt' ht.2) (not_lt.2 this)

theorem isCompact_sub (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {S : Set ℝ}
    (hS : IsClosed S) : IsCompact (Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' S) :=
  Metric.isCompact_of_isClosed_isBounded
    ((hs.continuousOn_disk h).preimage_isClosed_of_isClosed (Axi.isClosed_meridianDisk r) hS)
    ((Axi.isBounded_meridianDisk hs.r_lt).subset Set.inter_subset_left)

theorem Γ_subset (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {t : ℝ} (ht : 0 < t) :
    Γ ⊆ mSolid f r t := fun x hx =>
  ⟨by rw [hx.1]; exact one_pos, by rw [hx.1, hx.2]; simpa using pow_pos hs.r_pos 2,
    by rw [label_Γ h hx]; exact ht⟩

/-- The label is regular off the core (the star condition). -/
theorem regular (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {x : E3}
    (hx : x ∈ mSolid f r b \ Γ) : gradient (fun x => f (mer x)) x ≠ 0 := by
  have hq := hx.1.1
  have hd : DifferentiableAt ℝ f (mer x) :=
    differentiableAt_of_smooth h.isOpen h.smooth (hs.mer_mem (le_of_lt hx.1.2.1))
  rw [gradient_mer hd]
  intro h0
  have h0' := congrArg (fun w : E3 => w 0) h0
  have h1' := congrArg (fun w : E3 => w 1) h0
  have h2' := congrArg (fun w : E3 => w 2) h0
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2,
    PiLp.zero_apply] at h0' h1' h2'
  have hP : pt f (mer x) = 0 := by
    have hqd : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
    have : q x * pt f (mer x) = 0 := by
      rw [hqd]; linear_combination (x 0 / 2) * h0' + (x 1 / 2) * h1'
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hq.ne'
    · exact h'
  have hst := hs.star (q x - 1) (x 2) (Axi.sq_ne_zero_of_not_Γ hx.2) (le_of_lt hx.1.2.1)
  rw [← mer_eq x, hP, h2'] at hst
  simp at hst

/-- **The label part of the solid**. -/
theorem signedSolid (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    (hsolid : IsOpenSolidTorus (mSolid f r b))
    (hconn : ∀ t ∈ Set.Ioo 0 b, IsConnected (leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t)) :
    SignedSolid (fun x => f (mer x)) (mSolid f r b) b where
  pos := hs.b_pos
  solid := hsolid
  isOpen := hs.isOpen_mSolid h b
  rot_mem := fun θ x hx => ⟨by rw [q_rot]; exact hx.1, by rw [q_rot, rot_apply2]; exact hx.2.1,
    by show f (mer (rotatePoint 0 north θ x)) < b; rw [mer_rot]; exact hx.2.2⟩
  axis := hs.Γ_subset h hs.b_pos
  image_eq := by
    ext t
    constructor
    · rintro ⟨x, ⟨hxW, hxΓ⟩, rfl⟩
      exact ⟨hs.label_pos (le_of_lt hxW.2.1) hxΓ, hxW.2.2⟩
    · intro ht
      have hcont : ContinuousOn (fun s : ℝ => f (1 + s, 0)) (Set.Icc 0 r) := by
        refine h.smooth.continuousOn.comp
          (by fun_prop : Continuous fun s : ℝ => ((1 + s, 0) : ℝ × ℝ)).continuousOn
          fun s hs' => ?_
        exact hs.disk s 0 (by nlinarith [hs'.1, hs'.2])
      have hf0 : f (1 + 0, 0) = 0 := by rw [add_zero]; exact h.value
      have hfr : b ≤ f (1 + r, 0) := hs.boundary r 0 (by ring)
      obtain ⟨s, hsI, hfs⟩ := intermediate_value_Icc hs.r_pos.le hcont
        ⟨by show f (1 + 0, 0) ≤ t; rw [hf0]; exact ht.1.le,
          by show t ≤ f (1 + r, 0); linarith [ht.2]⟩
      have hfs' : f (1 + s, 0) = t := hfs
      have hs0 : 0 < s := by
        rcases eq_or_lt_of_le hsI.1 with h' | h'
        · rw [← h', hf0] at hfs'; exact absurd hfs' ht.1.ne
        · exact h'
      have hsr : s < r := by
        rcases eq_or_lt_of_le hsI.2 with h' | h'
        · rw [h'] at hfs'; rw [hfs'] at hfr; exact absurd ht.2 (not_lt.2 hfr)
        · exact h'
      set x : E3 := !₂[√(1 + s), 0, 0]
      have hqx : q x = 1 + s := by
        simp only [x, q_vec3]; rw [Real.sq_sqrt (by linarith)]; ring
      have hz : x 2 = 0 := by simp [x]
      have hmer : mer x = (1 + s, 0) := by
        show (q x, x 2) = _
        rw [hqx, hz]
      refine ⟨x, ⟨⟨by rw [hqx]; linarith, by rw [hqx, hz]; nlinarith,
        by show f (mer x) < b; rw [hmer, hfs']; exact ht.2⟩, fun hΓ => ?_⟩, ?_⟩
      · have := hΓ.1
        rw [hqx] at this
        linarith
      · show f (mer x) = t
        rw [hmer, hfs']
  regular := fun x hx => hs.regular h hx
  compact := fun t ht => by
    rw [hs.leaf_eq h ht]
    exact hs.isCompact_sub h isClosed_singleton
  connected := hconn
  enclosed := fun t ht => by
    refine ⟨by rw [hs.inside_eq h ht]; exact hs.isCompact_sub h isClosed_Iic, fun x hx => ?_⟩
    refine interior_maximal (fun y hy => ?_) (hs.isOpen_mSolid h t)
      (Set.mem_of_mem_of_subset hx (hs.Γ_subset h ht.1))
    rw [hs.inside_eq h ht]
    exact ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩
  shrinking := fun W' hW' hΓ => by
    have hb := hs.b_pos
    have hb2 : b / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
    have hKc : IsCompact ((Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' Set.Iic (b / 2)) \ W') :=
      (hs.isCompact_sub h isClosed_Iic).diff hW'
    rcases Set.eq_empty_or_nonempty
        ((Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' Set.Iic (b / 2)) \ W') with hKe | hKne
    · refine ⟨b / 2, hb2, fun x hx => ?_⟩
      rw [hs.inside_eq h hb2] at hx
      by_contra hxW
      have : x ∈ (Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' Set.Iic (b / 2)) \ W' :=
        ⟨hx, hxW⟩
      rw [hKe] at this
      exact this
    · obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne
        ((hs.continuousOn_disk h).mono fun x hx => hx.1.1)
      have hm : 0 < f (mer x₀) := hs.label_pos hx₀.1.1 fun h' => hx₀.2 (hΓ h')
      have ht : min (f (mer x₀) / 2) (b / 2) ∈ Set.Ioo 0 b :=
        ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      refine ⟨min (f (mer x₀) / 2) (b / 2), ht, fun x hx => ?_⟩
      rw [hs.inside_eq h ht] at hx
      by_contra hxW
      have hx2 : f (mer x) ≤ min (f (mer x₀) / 2) (b / 2) := hx.2
      have hxK : x ∈ (Axi.meridianDisk r ∩ (fun x => f (mer x)) ⁻¹' Set.Iic (b / 2)) \ W' :=
        ⟨⟨hx.1, le_trans hx2 (min_le_right _ _)⟩, hxW⟩
      have h1 : f (mer x₀) ≤ f (mer x) := hmin hxK
      have h2 : f (mer x) ≤ f (mer x₀) / 2 := le_trans hx2 (min_le_left _ _)
      linarith

end IsStarData

end QS.ZeroMomentExample
