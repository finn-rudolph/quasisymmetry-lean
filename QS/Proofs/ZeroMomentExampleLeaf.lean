module

public import QS.Proofs.ZeroMomentExampleChart
public import QS.Proofs.CoreExampleBoozer
public import QS.Proofs.ZeroMomentExampleField
public import QS.Proofs.ZeroMomentExampleLevel
import QS.Proofs.FillingExampleBoozer
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.FillingExampleGeometry
import QS.Proofs.RotationExampleAction
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Boozer charts of the leaves of the small solid of the signed witness.

On a leaf `v = t` of the solid, the field is `B = rankOneField (ε v²)`. An equivariant chart
with constant poloidal Boozer row (`LeafRotChart`) gives a primitive
representation of phase `(1, 0)` (`signedCharts_of_rotChart`). Three facts are proved:
* the toroidal row is `(1, 2εt)`: `B·K = 1` and `B × K = ∇(εv²) = 2εv ∇v`
  (`IsSignedLabel.boozer_toroidal`);
* the strength depends on the first angle only (`IsSignedLabel.phase`);
* for small `r` the strength takes different values on every leaf (`IsStarData.varying`). At the
  outer midplane point it is at most `1`, by the Taylor bound `|df| ≤ M|k|`. At the inner one it
  is more than `1`.

The equivariant chart itself, `exists_rotChart_of_star`, is the chart of `exists_levelChart`
(`ZeroMomentExampleLevel`); the immersion follows from its poloidal row and the toroidal row. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample CoreExample Real
open scoped ContDiff

/-- An equivariant chart of a leaf `S` whose poloidal Boozer row is constant, for a field `B`
and a label `s`. -/
structure LeafRotChart (S : Set E3) (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) : Prop where
  contDiff : ContDiff ℝ 1 X
  range_eq : Set.range X = S
  fibers : ∀ u v : ℝ × ℝ, X u = X v ↔ SameAngle u.1 v.1 ∧ SameAngle u.2 v.2
  immersion : ∀ u : ℝ × ℝ, Function.Injective (fderiv ℝ X u)
  orbit : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1
  poloidal : ∃ bθ cθ : ℝ, HasBoozerCoefficients B s X (1, 0) bθ cθ

variable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {r b : ℝ}

/-! ### The toroidal row and the phase -/

theorem norm_cross_north_sq (x : E3) : ‖cross north x‖ ^ 2 = q x := by
  rw [norm_sq_eq3, cross_north_apply]; simp [q]; ring

namespace IsSignedLabel

variable {W : Set E3} {v : E3 → ℝ}

/-- `B × K = ∇(εv²)`. -/
theorem cross_field_K (hL : IsSignedLabel W v) (ε : ℝ) {x : E3} (hx : x ∈ W) :
    cross (rankOneField (ZeroMomentExample.prim ε v) x) (cross north x) = (2 * ε * v x) • gradient v x := by
  have horth : inner ℝ ((2 * ε * v x) • gradient v x) (cross north x) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hL.inner_cross_north_gradient hx, mul_zero]
  have hK : inner ℝ (cross north x) (cross north x) = q x := by
    rw [real_inner_self_eq_norm_sq, norm_cross_north_sq]
  rw [hL.field_eq ε hx, cross_smul_left, cross_add_left, cross_self_eq_zero, add_zero,
    cross_cross_eq_left, horth, hK, zero_smul, sub_zero, smul_smul,
    inv_mul_cancel₀ (hL.q_ne hx), one_smul]

/-- The toroidal Boozer row on the leaf `v = t` is `(1, 2εt)`. -/
theorem boozer_toroidal (hL : IsSignedLabel W v) (ε : ℝ) {X : ℝ × ℝ → E3} {t : ℝ}
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1)
    (hW : ∀ u, X u ∈ W) (hreg : ∀ u, gradient v (X u) ≠ 0) (hlev : ∀ u, v (X u) = t) :
    HasBoozerCoefficients (rankOneField (ZeroMomentExample.prim ε v)) v X (0, 1) 1 (2 * ε * t) := by
  intro u
  dsimp only
  rw [Axi.orbit_deriv horb u]
  refine ⟨hL.pairing ε (hW u), ?_⟩
  rw [hL.cross_field_K ε (hW u), real_inner_smul_right, real_inner_self_eq_norm_sq, hlev u]
  have hn : ‖gradient v (X u)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hreg u))
  rw [mul_div_assoc, div_self hn, mul_one]

theorem norm_field_rot (hL : IsSignedLabel W v) (ε : ℝ) {x : E3} (hx : x ∈ W) (θ : ℝ) :
    ‖rankOneField (ZeroMomentExample.prim ε v) (rotatePoint 0 north θ x)‖ = ‖rankOneField (ZeroMomentExample.prim ε v) x‖ := by
  rw [hL.field_rot ε hx θ, Axi.norm_rotateVector_north]

/-- In an equivariant chart the strength is a function of the first angle. -/
theorem phase (hL : IsSignedLabel W v) (ε : ℝ) {X : ℝ × ℝ → E3}
    (horb : HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1)
    (hW : ∀ u, X u ∈ W) (hper : ∀ θ : ℝ, X (θ + 2 * π, 0) = X (θ, 0))
    (hvar : ∃ θ θ' : ℝ, ‖rankOneField (ZeroMomentExample.prim ε v) (X (θ, 0))‖ ≠
      ‖rankOneField (ZeroMomentExample.prim ε v) (X (θ', 0))‖) :
    HasPrimitivePhase (rankOneField (ZeroMomentExample.prim ε v)) X 1 0
      (fun θ => ‖rankOneField (ZeroMomentExample.prim ε v) (X (θ, 0))‖) := by
  refine ⟨by decide, fun θ => by dsimp only; rw [hper], hvar, fun u => ?_⟩
  rw [Axi.orbit_point horb u, hL.norm_field_rot ε (hW (u.1, 0))]
  simp

end IsSignedLabel

/-- **The equivariant leaf chart**. On each leaf `v = t`, `0 < t < b`, of a star solid, take the
chart `X (θ, φ) = rot (φ + G θ) (√(m₁(a θ)), 0, m₂(a θ))` of `exists_levelChart`, which runs
along the meridian level curve with constant poloidal Boozer row. It is an immersion because
the poloidal row and the toroidal row `(1, 2εt)` are independent. -/
theorem exists_rotChart_of_star (h : IsMeridianLabel D f) (hs : IsStarData D f r b) (ε : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 b) :
    ∃ X : ℝ × ℝ → E3, LeafRotChart (leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t)
      (rankOneField (ZeroMomentExample.prim ε fun x => f (mer x))) (fun x => f (mer x)) X := by
  obtain ⟨X, hX1, hX2, hX3, hX4, hX5, hX6, hX7, bθ, cθ, hX8, hdet⟩ := exists_levelChart h hs ε ht
  exact ⟨X, hX1, hX2, hX3, injective_of_boozer hX8
    (h.isSignedLabel.boozer_toroidal ε hX4 (fun u => hs.mer_mem (hX5 u).1.2.1.le) hX7 hX6) hdet,
    hX4, bθ, cθ, hX8⟩

/-! ### Two midplane points of a leaf with different strength -/

/-- The Taylor bound `‖df(c₀ + k)‖ ≤ M ‖k‖` near the core. -/
theorem IsMeridianLabel.exists_grad_bound (h : IsMeridianLabel D f) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧
      ∀ k : ℝ × ℝ, ‖k‖ < δ → ‖fderiv ℝ f ((1, 0) + k)‖ ≤ M * ‖k‖ := by
  have hdf : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (1, 0)) (1, 0) :=
    (((h.smooth.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).contDiffAt
      (h.isOpen.mem_nhds h.core)).differentiableAt (by simp)).hasFDerivAt
  have hev := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hdf).def (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, ‖fderiv ℝ (fderiv ℝ f) (1, 0)‖ + 1, hδ, by positivity, fun k hk => ?_⟩
  have e := @hδ' k (by rw [dist_zero_right]; exact hk)
  rw [h.critical, sub_zero] at e
  calc ‖fderiv ℝ f ((1, 0) + k)‖
      = ‖(fderiv ℝ f ((1, 0) + k) - fderiv ℝ (fderiv ℝ f) (1, 0) k) +
          fderiv ℝ (fderiv ℝ f) (1, 0) k‖ := by rw [sub_add_cancel]
    _ ≤ ‖fderiv ℝ f ((1, 0) + k) - fderiv ℝ (fderiv ℝ f) (1, 0) k‖ +
          ‖fderiv ℝ (fderiv ℝ f) (1, 0) k‖ := norm_add_le _ _
    _ ≤ 1 * ‖k‖ + ‖fderiv ℝ (fderiv ℝ f) (1, 0)‖ * ‖k‖ :=
          add_le_add e ((fderiv ℝ (fderiv ℝ f) (1, 0)).le_opNorm k)
    _ = (‖fderiv ℝ (fderiv ℝ f) (1, 0)‖ + 1) * ‖k‖ := by ring

/-- `‖B‖²` at the midplane point `R² = 1 + s`. -/
theorem norm_field_mid_sq (h : IsMeridianLabel D f) (ε : ℝ) {s : ℝ} (hs1 : 0 < 1 + s)
    (hD : ((1 + s, 0) : ℝ × ℝ) ∈ D) :
    ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) !₂[√(1 + s), 0, 0]‖ ^ 2 =
      (1 + pz (fun p => ε * f p ^ 2) (1 + s, 0) ^ 2) / (1 + s) +
        4 * pt (fun p => ε * f p ^ 2) (1 + s, 0) ^ 2 := by
  have hqx : q !₂[√(1 + s), 0, 0] = 1 + s := by rw [q_vec3, Real.sq_sqrt hs1.le]; ring
  have hmer : mer !₂[√(1 + s), 0, 0] = (1 + s, 0) := by simp only [mer, hqx]; simp
  have hd : DifferentiableAt ℝ (fun p => ε * f p ^ 2) (mer !₂[√(1 + s), 0, 0]) := by
    rw [hmer]
    exact ((differentiableAt_of_smooth h.isOpen h.smooth hD).pow 2).const_mul ε
  have e : rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) !₂[√(1 + s), 0, 0] = _ :=
    rankOneField_mer (g := fun p => ε * f p ^ 2) hd (by rw [hqx]; exact hs1.ne')
  rw [e, norm_sq_eq3]
  simp only [vec3_apply0, vec3_apply1, vec3_apply2, fin3_apply0, fin3_apply1, fin3_apply2]
  rw [hmer, hqx]
  have hR : √(1 + s) ^ 2 = 1 + s := Real.sq_sqrt hs1.le
  have hne : (1 + s) ≠ 0 := hs1.ne'
  have e1 : ((√(1 + s) * pz (fun p => ε * f p ^ 2) (1 + s, 0) - 0) / (1 + s)) ^ 2 =
      pz (fun p => ε * f p ^ 2) (1 + s, 0) ^ 2 / (1 + s) := by
    rw [sub_zero, div_pow, mul_pow, hR, div_eq_div_iff (by positivity) hne]; ring
  have e2 : ((0 * pz (fun p => ε * f p ^ 2) (1 + s, 0) + √(1 + s)) / (1 + s)) ^ 2 =
      1 / (1 + s) := by
    rw [zero_mul, zero_add, div_pow, hR, div_eq_div_iff (by positivity) hne]; ring
  rw [e1, e2]
  ring

namespace IsStarData

/-- Every leaf meets the midplane on both sides of the core. -/
theorem mid_exists (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 b) :
    (∃ s, 0 < s ∧ s < r ∧ f (1 + s, 0) = t) ∧ ∃ s, -r < s ∧ s < 0 ∧ f (1 + s, 0) = t := by
  have hr0 := hs.r_pos
  have hcont : ContinuousOn (fun s : ℝ => f (1 + s, 0)) (Set.Icc (-r) r) :=
    h.smooth.continuousOn.comp
      (by fun_prop : Continuous fun s : ℝ => ((1 + s, 0) : ℝ × ℝ)).continuousOn
      fun s hs' => hs.disk s 0 (by nlinarith [hs'.1, hs'.2])
  have hf0 : f (1 + 0, 0) = 0 := by rw [add_zero]; exact h.value
  have hfr : b ≤ f (1 + r, 0) := hs.boundary r 0 (by ring)
  have hfr' : b ≤ f (1 + -r, 0) := hs.boundary (-r) 0 (by ring)
  constructor
  · obtain ⟨s, hsI, hfs⟩ := intermediate_value_Icc hr0.le
      (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
      (show t ∈ Set.Icc (f (1 + 0, 0)) (f (1 + r, 0)) from
        ⟨by rw [hf0]; exact ht.1.le, by linarith [ht.2]⟩)
    have hfs' : f (1 + s, 0) = t := hfs
    refine ⟨s, ?_, ?_, hfs'⟩
    · rcases eq_or_lt_of_le hsI.1 with h' | h'
      · rw [← h', hf0] at hfs'; exact absurd hfs' ht.1.ne
      · exact h'
    · rcases eq_or_lt_of_le hsI.2 with h' | h'
      · rw [h'] at hfs'; rw [hfs'] at hfr; exact absurd ht.2 (not_lt.2 hfr)
      · exact h'
  · obtain ⟨s, hsI, hfs⟩ := intermediate_value_Icc' (by linarith : -r ≤ 0)
      (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith)))
      (show t ∈ Set.Icc (f (1 + 0, 0)) (f (1 + -r, 0)) from
        ⟨by rw [hf0]; exact ht.1.le, by linarith [ht.2]⟩)
    have hfs' : f (1 + s, 0) = t := hfs
    refine ⟨s, ?_, ?_, hfs'⟩
    · rcases eq_or_lt_of_le hsI.1 with h' | h'
      · rw [← h'] at hfs'; rw [hfs'] at hfr'; exact absurd ht.2 (not_lt.2 hfr')
      · exact h'
    · rcases eq_or_lt_of_le hsI.2 with h' | h'
      · rw [h', hf0] at hfs'; exact absurd hfs' ht.1.ne
      · exact h'

theorem mid_mem (hs : IsStarData D f r b) {s t : ℝ} (hs2 : s ^ 2 < r ^ 2)
    (hst : f (1 + s, 0) = t) (htb : t < b) (hs0 : s ≠ 0) :
    !₂[√(1 + s), 0, 0] ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t := by
  have hr := hs.r_lt
  have hs1 : 0 < 1 + s := by nlinarith
  have hqx : q !₂[√(1 + s), 0, 0] = 1 + s := by rw [q_vec3, Real.sq_sqrt hs1.le]; ring
  have hz : (!₂[√(1 + s), 0, 0] : E3) 2 = 0 := by simp
  have hmer : mer !₂[√(1 + s), 0, 0] = (1 + s, 0) := by simp only [mer, hqx]; simp
  refine ⟨⟨⟨by rw [hqx]; exact hs1, by rw [hqx, hz]; nlinarith, ?_⟩, fun hΓ => hs0 ?_⟩, ?_⟩
  · show f (mer !₂[√(1 + s), 0, 0]) < b
    rw [hmer, hst]; exact htb
  · have := hΓ.1
    rw [hqx] at this
    linarith
  · show f (mer !₂[√(1 + s), 0, 0]) = t
    rw [hmer, hst]

/-- **The strength varies on every leaf** of a small star solid: it is at most `1` at the outer
midplane point and more than `1` at the inner one. -/
theorem varying (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {δ M : ℝ}
    (hM : ∀ k : ℝ × ℝ, ‖k‖ < δ → ‖fderiv ℝ f ((1, 0) + k)‖ ≤ M * ‖k‖)
    (hrδ : r < δ) (hr2 : r ≤ 1 / 2) (hrM : 36 * M ^ 2 * r ≤ 1) (hb : b ≤ r ^ 2)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : t ∈ Set.Ioo 0 b) :
    ∃ x ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t,
      ∃ y ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t,
        ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) x‖ ≠
          ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) y‖ := by
  obtain ⟨⟨s₁, h1, h1r, hf1⟩, ⟨s₂, h2r, h2, hf2⟩⟩ := hs.mid_exists h ht
  have hr0 := hs.r_pos
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1s : 0 < 1 + s₁ := by linarith
  have h2s : 0 < 1 + s₂ := by linarith
  have hD1 : ((1 + s₁, 0) : ℝ × ℝ) ∈ D := hs.disk s₁ 0 (by nlinarith)
  have hD2 : ((1 + s₂, 0) : ℝ × ℝ) ∈ D := hs.disk s₂ 0 (by nlinarith)
  refine ⟨_, hs.mid_mem (by nlinarith) hf1 ht.2 h1.ne', _,
    hs.mid_mem (by nlinarith) hf2 ht.2 h2.ne, fun heq => ?_⟩
  -- the outer point
  have hd1 := differentiableAt_of_smooth h.isOpen h.smooth hD1
  obtain ⟨et, ez⟩ := pt_sq ε hd1
  have hk : ‖((s₁, 0) : ℝ × ℝ)‖ = s₁ := by
    rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_of_pos h1, max_eq_left h1.le]
  have hg := hM (s₁, 0) (by rw [hk]; linarith)
  rw [core_add, hk] at hg
  have hP : |pt f (1 + s₁, 0)| ≤ M * s₁ := by
    have := (fderiv ℝ f (1 + s₁, 0)).le_opNorm (1, 0)
    rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp, mul_one, Real.norm_eq_abs] at this
    exact this.trans hg
  have hZ : |pz f (1 + s₁, 0)| ≤ M * s₁ := by
    have := (fderiv ℝ f (1 + s₁, 0)).le_opNorm (0, 1)
    rw [show ‖((0 : ℝ), (1 : ℝ))‖ = 1 by simp, mul_one, Real.norm_eq_abs] at this
    exact this.trans hg
  have hP2 : pt f (1 + s₁, 0) ^ 2 ≤ (M * s₁) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP 2
  have hZ2 : pz f (1 + s₁, 0) ^ 2 ≤ (M * s₁) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
  have hr4 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have htl : t < 1 := by linarith [ht.2]
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le htl.le
  have a1 : t ^ 2 * pz f (1 + s₁, 0) ^ 2 ≤ pz f (1 + s₁, 0) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) ht2
  have a2 : (1 + s₁) * t ^ 2 ≤ 2 := by
    have := mul_le_mul_of_nonneg_left ht2 h1s.le
    linarith
  have a3 : (1 + s₁) * t ^ 2 * pt f (1 + s₁, 0) ^ 2 ≤ 2 * pt f (1 + s₁, 0) ^ 2 :=
    mul_le_mul_of_nonneg_right a2 (sq_nonneg _)
  have a4 : 36 * M ^ 2 * s₁ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h1r.le (by positivity)) hrM
  have a5 : 36 * M ^ 2 * s₁ ^ 2 ≤ s₁ := by
    have := mul_le_mul_of_nonneg_left a4 h1.le
    linarith
  have e1 : (2 * ε * t * pz f (1 + s₁, 0)) ^ 2 = 4 * t ^ 2 * pz f (1 + s₁, 0) ^ 2 := by
    have : (2 * ε * t * pz f (1 + s₁, 0)) ^ 2 = 4 * ε ^ 2 * t ^ 2 * pz f (1 + s₁, 0) ^ 2 := by
      ring
    rw [this, hε2]; ring
  have e2 : (2 * ε * t * pt f (1 + s₁, 0)) ^ 2 = 4 * t ^ 2 * pt f (1 + s₁, 0) ^ 2 := by
    have : (2 * ε * t * pt f (1 + s₁, 0)) ^ 2 = 4 * ε ^ 2 * t ^ 2 * pt f (1 + s₁, 0) ^ 2 := by
      ring
    rw [this, hε2]; ring
  have hout : ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) !₂[√(1 + s₁), 0, 0]‖ ^ 2 ≤ 1 := by
    rw [norm_field_mid_sq h ε h1s hD1, et, ez, hf1, e1, e2, div_add' _ _ _ h1s.ne',
      div_le_one h1s]
    linarith [a1, a3, hZ2, hP2, a5]
  -- the inner point
  have hin : 1 < ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) !₂[√(1 + s₂), 0, 0]‖ ^ 2 := by
    rw [norm_field_mid_sq h ε h2s hD2]
    have : 1 < (1 + pz (fun p => ε * f p ^ 2) (1 + s₂, 0) ^ 2) / (1 + s₂) := by
      rw [lt_div_iff₀ h2s]; nlinarith [sq_nonneg (pz (fun p => ε * f p ^ 2) (1 + s₂, 0))]
    have := sq_nonneg (pt (fun p => ε * f p ^ 2) (1 + s₂, 0))
    linarith
  have e : ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) !₂[√(1 + s₁), 0, 0]‖ ^ 2 =
      ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) !₂[√(1 + s₂), 0, 0]‖ ^ 2 := by
    rw [heq]
  linarith

end IsStarData

/-! ### The leaf charts and the small solid -/

/-- An equivariant chart with constant poloidal row on a leaf with varying strength is a
primitive representation of phase `(1, 0)`. -/
theorem signedCharts_of_rotChart (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {ε t : ℝ}
    {X : ℝ × ℝ → E3}
    (hX : LeafRotChart (leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t)
      (rankOneField (ZeroMomentExample.prim ε fun x => f (mer x))) (fun x => f (mer x)) X)
    (hvar : ∃ x ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t,
      ∃ y ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t,
        ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) x‖ ≠
          ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) y‖) :
    ∃ (X : ℝ × ℝ → E3) (M N : ℤ) (c : ℝ → ℝ) (ε₀ : ℝ),
      IsPrimitiveRepresentation (leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t)
        (rankOneField fun x => ε * f (mer x) ^ 2) (fun x => f (mer x)) X M N c ∧
      (ε₀ = 1 ∨ ε₀ = -1) ∧ HasAngularOrbit (rotatePoint 0 north) (cross north) X M N ε₀ := by
  have hL := h.isSignedLabel
  have hmem : ∀ u, X u ∈ leaf (mSolid f r b \ Γ) (fun x => f (mer x)) t := fun u =>
    hX.range_eq ▸ Set.mem_range_self u
  have hW : ∀ u, X u ∈ mer ⁻¹' D := fun u => hs.mer_mem (le_of_lt (hmem u).1.1.2.1)
  have hreg : ∀ u, gradient (fun x => f (mer x)) (X u) ≠ 0 := fun u =>
    hs.regular h (hmem u).1
  have hlev : ∀ u, (fun x => f (mer x)) (X u) = t := fun u => (hmem u).2
  obtain ⟨bθ, cθ, hθ⟩ := hX.poloidal
  have hper : ∀ θ : ℝ, X (θ + 2 * π, 0) = X (θ, 0) := fun θ =>
    (hX.fibers _ _).2 ⟨⟨1, by dsimp only; push_cast; ring⟩, ⟨0, by simp⟩⟩
  have hvar' : ∃ θ θ' : ℝ, ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) (X (θ, 0))‖ ≠
      ‖rankOneField (ZeroMomentExample.prim ε fun x => f (mer x)) (X (θ', 0))‖ := by
    obtain ⟨x, hx, y, hy, hne⟩ := hvar
    rw [← hX.range_eq] at hx hy
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨u', rfl⟩ := hy
    refine ⟨u.1, u'.1, ?_⟩
    rwa [Axi.orbit_point hX.orbit u, Axi.orbit_point hX.orbit u',
      hL.norm_field_rot ε (hW _), hL.norm_field_rot ε (hW _)] at hne
  exact ⟨X, 1, 0, _, 1, ⟨⟨hX.contDiff, hX.range_eq, hX.fibers, hX.immersion, bθ, 1, cθ,
    2 * ε * t, hθ, hL.boozer_toroidal ε hX.orbit hW hreg hlev⟩,
    hL.phase ε hX.orbit hW hper hvar'⟩, Or.inl rfl, hX.orbit⟩

/-- **The leaf charts** of every small star solid, for both signs. -/
theorem exists_signedCharts_of_star (h : IsMeridianLabel D f) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r b : ℝ, r ≤ r₀ → b ≤ r ^ 2 → IsStarData D f r b →
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → SignedCharts (fun x => f (mer x)) (mSolid f r b) b ε := by
  obtain ⟨δ, M, hδ, hM0, hM⟩ := h.exists_grad_bound
  refine ⟨min (δ / 2) (min (1 / 2) (1 / (36 * M ^ 2 + 1))),
    lt_min (by linarith) (lt_min (by norm_num) (by positivity)),
    fun r b hr hb hs ε hε t ht => ?_⟩
  have hrδ : r < δ := lt_of_le_of_lt (hr.trans (min_le_left _ _)) (by linarith)
  have hr2 : r ≤ 1 / 2 := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ 1 / (36 * M ^ 2 + 1) := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrM : 36 * M ^ 2 * r ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hr3
    nlinarith [hs.r_pos]
  obtain ⟨X, hX⟩ := exists_rotChart_of_star h hs ε ht
  exact signedCharts_of_rotChart h hs hX (hs.varying h hM hrδ hr2 hrM hb hε ht)

/-- **The small solid of the signed witness**, from the leaf charts. -/
theorem IsMeridianLabel.exists_signedSolid (h : IsMeridianLabel D f) :
    ∃ (W : Set E3) (b : ℝ), W ⊆ mer ⁻¹' D ∧ SignedSolid (fun x => f (mer x)) W b ∧
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → SignedCharts (fun x => f (mer x)) W b ε := by
  obtain ⟨r₀, hr₀, hch⟩ := exists_signedCharts_of_star h
  obtain ⟨r, b, hr, hb, hs⟩ := h.exists_starData hr₀
  obtain ⟨C, hC⟩ := exists_meridianChart_of_star h hs
  have hcharts := hch r b hr hb hs
  have hsolid : IsOpenSolidTorus (mSolid f r b) :=
    isOpenSolidTorus_revolve (S := mSection f r b) hC fun _ hp => hp.1
  refine ⟨mSolid f r b, b, fun x hx => hs.mer_mem (le_of_lt hx.2.1),
    hs.signedSolid h hsolid fun t ht => ?_, hcharts⟩
  obtain ⟨X, M, N, c, ε₀, hX, -, -⟩ := hcharts 1 (Or.inl rfl) t ht
  rw [← hX.1.range_eq]
  exact isConnected_range hX.1.contDiff.continuous

end QS.ZeroMomentExample
