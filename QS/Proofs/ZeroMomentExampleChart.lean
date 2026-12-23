module

public import QS.Proofs.ZeroMomentExampleStar
import QS.Proofs.FillingExampleGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The meridian section of the small solid of the signed witness is a smooth disk
(`exists_meridianChart_of_star`), so the solid is an open solid torus
(`isOpenSolidTorus_revolve`, used in `ZeroMomentExampleLeaf`).

As in `CoreControlMeridian`, use the star-shaped level sets. Here the label is `f` and the
hypotheses are those of `IsStarData`. With `v = (t - 1, z)` and `w = |v|² + b - f > 0` on the
section `S`, the map `F = v / √w` (`secF`) maps `S` bijectively onto the unit disk with
bijective derivative; the chart is its inverse. The inverse function step is
`exists_smooth_inverse`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open Real FillingExample CoreExample
open scoped ContDiff Topology

/-! ### The inverse function step -/

/-- The left inverse `G` of `F` is smooth with bijective derivative at `F a`. -/
theorem inverse_at {F G : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ F x))
    (hGF : ∀ x ∈ S, G (F x) = x) {a : ℝ × ℝ} (ha : a ∈ S) :
    ContDiffAt ℝ ∞ G (F a) ∧ Function.Bijective (fderiv ℝ G (F a)) := by
  have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt (hS.mem_nhds ha)
  set e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ F a).toLinearMap (hbij a ha)).toContinuousLinearEquiv
  have he : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F a := by ext <;> rfl
  have hd : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := by
    rw [he]; exact (hFa.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hFa.hasStrictFDerivAt hd (by simp)
  have hev : ∀ᶠ x in 𝓝 a, G (F x) = x := Filter.eventually_of_mem (hS.mem_nhds ha) hGF
  have hloc := hstrict.localInverse_unique hev
  have hcd : ContDiffAt ℝ ∞ G (F a) :=
    (hFa.to_localInverse hd (by simp)).congr_of_eventuallyEq hloc
  have hG' := hstrict.to_local_left_inverse hev
  refine ⟨hcd, ?_⟩
  rw [hG'.hasFDerivAt.fderiv]
  exact e.symm.bijective

/-- **Smooth inverse.** An injective smooth map of an open set `S` onto `T` with bijective
derivative has a smooth inverse on `T`, injective with bijective derivative, with image `S`. -/
theorem exists_smooth_inverse {F : ℝ × ℝ → ℝ × ℝ} {S T : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hinj : Set.InjOn F S) (himg : F '' S = T)
    (hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ F x)) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ G T ∧ G '' T = S ∧ Set.InjOn G T ∧
      ∀ y ∈ T, Function.Bijective (fderiv ℝ G y) := by
  set G := Function.invFunOn F S
  have hGF : ∀ x ∈ S, G (F x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hT : ∀ y ∈ T, ∃ a ∈ S, F a = y := fun y hy => by
    rw [← himg] at hy; exact hy
  refine ⟨G, fun y hy => ?_, ?_, fun y hy y' hy' h => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hT y hy
    exact (inverse_at hS hF hbij hGF ha).1.contDiffWithinAt
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hT y hy
      rw [hGF a ha]; exact ha
    · intro hx
      exact ⟨F x, himg ▸ Set.mem_image_of_mem F hx, hGF x hx⟩
  · obtain ⟨a, ha, rfl⟩ := hT y hy
    obtain ⟨a', ha', rfl⟩ := hT y' hy'
    rw [hGF a ha, hGF a' ha'] at h
    rw [h]
  · obtain ⟨a, ha, rfl⟩ := hT y hy
    exact (inverse_at hS hF hbij hGF ha).2

/-! ### Calculus of `f` along lines -/

variable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

theorem hasDerivAt_line {a c u z s : ℝ} (hf : DifferentiableAt ℝ f (a + s * u, c + s * z)) :
    HasDerivAt (fun s => f (a + s * u, c + s * z))
      (u * pt f (a + s * u, c + s * z) + z * pz f (a + s * u, c + s * z)) s := by
  have h1 : HasDerivAt (fun s : ℝ => a + s * u) u s := by
    simpa using ((hasDerivAt_id s).mul_const u).const_add a
  have h2 : HasDerivAt (fun s : ℝ => c + s * z) z s := by
    simpa using ((hasDerivAt_id s).mul_const z).const_add c
  refine (hf.hasFDerivAt.comp_hasDerivAt s (h1.prodMk h2)).congr_deriv ?_
  rw [apply_pair]; rfl

theorem hasDerivAt_ray {u z s : ℝ} (hf : DifferentiableAt ℝ f (1 + s * u, s * z)) :
    HasDerivAt (fun s => f (1 + s * u, s * z))
      (u * pt f (1 + s * u, s * z) + z * pz f (1 + s * u, s * z)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s * u) u s := by
    simpa using ((hasDerivAt_id s).mul_const u).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => s * z) z s := by
    simpa using (hasDerivAt_id s).mul_const z
  refine (hf.hasFDerivAt.comp_hasDerivAt s (h1.prodMk h2)).congr_deriv ?_
  rw [apply_pair]; rfl

namespace IsStarData

variable {r b : ℝ}

theorem section_sub (hs : IsStarData D f r b) {p : ℝ × ℝ}
    (hp : (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ r ^ 2) : p ∈ D := by
  have := hs.disk (p.1 - 1) p.2 hp
  rwa [add_sub_cancel] at this

theorem ray_mem (hs : IsStarData D f r b) {u z s : ℝ} (h : (s * u) ^ 2 + (s * z) ^ 2 ≤ r ^ 2) :
    ((1 + s * u, s * z) : ℝ × ℝ) ∈ D :=
  hs.disk _ _ h

theorem hasDerivAt_ray' (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {u z s : ℝ}
    (hsr : (s * u) ^ 2 + (s * z) ^ 2 ≤ r ^ 2) :
    HasDerivAt (fun s => f (1 + s * u, s * z))
      (u * pt f (1 + s * u, s * z) + z * pz f (1 + s * u, s * z)) s :=
  hasDerivAt_ray (differentiableAt_of_smooth h.isOpen h.smooth (hs.ray_mem hsr))

/-- `f` increases strictly along the ray through `(u, z)` up to radius `r`. -/
theorem strictMonoOn_ray (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    {u z S : ℝ} (h0 : 0 < u ^ 2 + z ^ 2) (hS : S ^ 2 * (u ^ 2 + z ^ 2) ≤ r ^ 2) :
    StrictMonoOn (fun s => f (1 + s * u, s * z)) (Set.Icc 0 S) := by
  have hsq : ∀ s ∈ Set.Icc 0 S, (s * u) ^ 2 + (s * z) ^ 2 ≤ r ^ 2 := fun s hs' => by
    have hs2 : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs'.1 hs'.2 2
    nlinarith [mul_le_mul_of_nonneg_right hs2 h0.le]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 S)
    (fun s hs' => (hs.hasDerivAt_ray' h (hsq s hs')).continuousAt.continuousWithinAt)
    fun s hs' => ?_
  rw [interior_Icc] at hs'
  have hsI : s ∈ Set.Icc 0 S := ⟨hs'.1.le, hs'.2.le⟩
  rw [(hs.hasDerivAt_ray' h (hsq s hsI)).deriv]
  have h1 := hs.star (s * u) (s * z) (by nlinarith [mul_pos (pow_pos hs'.1 2) h0]) (hsq s hsI)
  have : 0 < s * (u * pt f (1 + s * u, s * z) + z * pz f (1 + s * u, s * z)) := by linarith
  exact pos_of_mul_pos_right this hs'.1.le

theorem continuousOn_ray (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {u z S : ℝ}
    (hS : ∀ s ∈ Set.Icc 0 S, (s * u) ^ 2 + (s * z) ^ 2 ≤ r ^ 2) :
    ContinuousOn (fun s => f (1 + s * u, s * z)) (Set.Icc 0 S) := fun s hs' =>
  (hs.hasDerivAt_ray' h (hS s hs')).continuousAt.continuousWithinAt

end IsStarData

/-! ### The map onto the unit disk -/

/-- `w = |v|² + b - f`, with `v = p - (1, 0)`. -/
noncomputable def secW (f : ℝ × ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - 1) ^ 2 + p.2 ^ 2 + b - f p

/-- The map of the meridian section onto the unit disk. -/
noncomputable def secF (f : ℝ × ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - 1) / √(secW f b p), p.2 / √(secW f b p))

variable {r b : ℝ}

theorem secW_gt {p : ℝ × ℝ} (hp : p ∈ mSection f r b) : (p.1 - 1) ^ 2 + p.2 ^ 2 < secW f b p := by
  have := hp.2.2; unfold secW; linarith

theorem secW_pos {p : ℝ × ℝ} (hp : p ∈ mSection f r b) : 0 < secW f b p :=
  lt_of_le_of_lt (by positivity) (secW_gt hp)

namespace IsStarData

theorem isOpen_mSection (h : IsMeridianLabel D f) (hs : IsStarData D f r b) :
    IsOpen (mSection f r b) := by
  set O := {p : ℝ × ℝ | 0 < p.1} ∩ {p | (p.1 - 1) ^ 2 + p.2 ^ 2 < r ^ 2} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (f := fun p : ℝ × ℝ => (p.1 - 1) ^ 2 + p.2 ^ 2) (by fun_prop) continuous_const)
  have hc := (h.smooth.continuousOn.mono fun p (hp : p ∈ O) => hs.section_sub hp.2.le)
  have h' := hc.isOpen_inter_preimage hO (isOpen_Iio (a := b))
  convert h' using 1
  ext p
  simp only [mSection, hOdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_Iio]
  tauto

theorem contDiffOn_secF (h : IsMeridianLabel D f) (hs : IsStarData D f r b) :
    ContDiffOn ℝ ∞ (secF f b) (mSection f r b) := by
  have hg := h.smooth.mono fun p (hp : p ∈ mSection f r b) => hs.section_sub hp.2.1.le
  have hw : ContDiffOn ℝ ∞ (secW f b) (mSection f r b) := by
    unfold secW
    exact ((((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)).add
      contDiff_const).contDiffOn.sub hg
  have hsq : ContDiffOn ℝ ∞ (fun p => √(secW f b p)) (mSection f r b) :=
    hw.sqrt fun p hp => (secW_pos hp).ne'
  have hne : ∀ p ∈ mSection f r b, √(secW f b p) ≠ 0 := fun p hp =>
    (Real.sqrt_pos.2 (secW_pos hp)).ne'
  exact ((contDiff_fst.sub contDiff_const).contDiffOn.div hsq hne).prodMk
    (contDiff_snd.contDiffOn.div hsq hne)

end IsStarData

/-- A point of `S` is `(1, 0) + s F(p)` with `s = √w` a root of `ψ`. -/
theorem secF_root {p : ℝ × ℝ} (hp : p ∈ mSection f r b) :
    p = (1 + √(secW f b p) * (secF f b p).1, √(secW f b p) * (secF f b p).2) ∧
      √(secW f b p) ^ 2 * (1 - ((secF f b p).1 ^ 2 + (secF f b p).2 ^ 2)) + f p - b = 0 := by
  have hw := secW_pos hp
  have hs := Real.sqrt_pos.2 hw
  have hs2 := Real.sq_sqrt hw.le
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · simp only [secF]; field_simp; ring
  · simp only [secF]; field_simp
  · simp only [secF]
    rw [div_pow, div_pow, hs2]
    field_simp
    unfold secW
    ring

theorem secF_mem {p : ℝ × ℝ} (hp : p ∈ mSection f r b) : secF f b p ∈ unitDisk := by
  have hw := secW_pos hp
  show ((p.1 - 1) / √(secW f b p)) ^ 2 + (p.2 / √(secW f b p)) ^ 2 < 1
  rw [div_pow, div_pow, Real.sq_sqrt hw.le, ← add_div, div_lt_one hw]
  exact secW_gt hp

namespace IsStarData

/-- `ψ(s) = s² (1 - |y|²) + f((1, 0) + s y) - b` increases strictly up to radius `r`. -/
theorem strictMonoOn_psiRay (h : IsMeridianLabel D f) (hs : IsStarData D f r b)
    {y : ℝ × ℝ} (hy : y ∈ unitDisk) (h0 : 0 < y.1 ^ 2 + y.2 ^ 2) {S : ℝ}
    (hS : S ^ 2 * (y.1 ^ 2 + y.2 ^ 2) ≤ r ^ 2) :
    StrictMonoOn (fun s => s ^ 2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) + f (1 + s * y.1, s * y.2) - b)
      (Set.Icc 0 S) := by
  have hy' : y.1 ^ 2 + y.2 ^ 2 < 1 := hy
  have hm := hs.strictMonoOn_ray h h0 hS
  intro s hs1 s' hs' hss'
  have h1 := hm hs1 hs' hss'
  have h2 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs1.1 hss'.le 2
  simp only at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 1 - (y.1 ^ 2 + y.2 ^ 2))]

theorem injOn_secF (h : IsMeridianLabel D f) (hs : IsStarData D f r b) :
    Set.InjOn (secF f b) (mSection f r b) := by
  intro p hp p' hp' hpp
  obtain ⟨e, he⟩ := secF_root hp
  obtain ⟨e', he'⟩ := secF_root hp'
  set y := secF f b p with hy
  rw [← hpp] at e' he'
  set s := √(secW f b p)
  set s' := √(secW f b p')
  by_cases h0 : y.1 ^ 2 + y.2 ^ 2 = 0
  · have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    rw [e, e', h1, h2]; simp
  · have h0' : 0 < y.1 ^ 2 + y.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs0' : 0 ≤ s' := Real.sqrt_nonneg _
    have hd : (s * y.1) ^ 2 + (s * y.2) ^ 2 < r ^ 2 := by
      have := hp.2.1; rw [e] at this; simpa using this
    have hd' : (s' * y.1) ^ 2 + (s' * y.2) ^ 2 < r ^ 2 := by
      have := hp'.2.1; rw [e'] at this; simpa using this
    have hS : max s s' ^ 2 * (y.1 ^ 2 + y.2 ^ 2) ≤ r ^ 2 := by
      rcases le_total s s' with hle | hle
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hle]; nlinarith
    have hm := hs.strictMonoOn_psiRay h (secF_mem hp) h0' hS
    have hg : f p = f (1 + s * y.1, s * y.2) := by
      conv_lhs => rw [e]
    have hg' : f p' = f (1 + s' * y.1, s' * y.2) := by
      conv_lhs => rw [e']
    rw [hg] at he
    rw [hg'] at he'
    have hss : s = s' := hm.injOn ⟨hs0, le_max_left _ _⟩ ⟨hs0', le_max_right _ _⟩
      (he.trans he'.symm)
    rw [e, e', hss]

theorem surjOn_secF (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {y : ℝ × ℝ}
    (hy : y ∈ unitDisk) : ∃ p ∈ mSection f r b, secF f b p = y := by
  have hr0 := hs.r_pos
  have hr := hs.r_lt
  have hb := hs.b_pos
  have hy' : y.1 ^ 2 + y.2 ^ 2 < 1 := hy
  by_cases h0 : y.1 ^ 2 + y.2 ^ 2 = 0
  · have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    refine ⟨(1, 0), ⟨one_pos, by simpa using pow_pos hr0 2, by rw [h.value]; exact hb⟩, ?_⟩
    simp [secF, secW, h1, h2, Prod.ext_iff]
  have h0' : 0 < y.1 ^ 2 + y.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  set n := y.1 ^ 2 + y.2 ^ 2 with hn
  set S := r / √n with hSdef
  have hsn := Real.sqrt_pos.2 h0'
  have hS0 : 0 < S := div_pos hr0 hsn
  have hSn : S ^ 2 * n = r ^ 2 := by
    rw [hSdef, div_pow, Real.sq_sqrt h0'.le]; field_simp
  set ψ := fun s => s ^ 2 * (1 - n) + f (1 + s * y.1, s * y.2) - b with hψ
  have hle : ∀ s ∈ Set.Icc 0 S, (s * y.1) ^ 2 + (s * y.2) ^ 2 ≤ r ^ 2 := fun s hs' => by
    have hs2 : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs'.1 hs'.2 2
    nlinarith [mul_le_mul_of_nonneg_right hs2 h0'.le]
  have hcont : ContinuousOn ψ (Set.Icc 0 S) := by
    have h1 : ContinuousOn (fun s : ℝ => s ^ 2 * (1 - n)) (Set.Icc 0 S) := by fun_prop
    exact (h1.add (hs.continuousOn_ray h hle)).sub continuousOn_const
  have hψ0 : ψ 0 < 0 := by
    simp only [hψ]; rw [show (1 : ℝ) + 0 * y.1 = 1 by ring, show (0 : ℝ) * y.2 = 0 by ring,
      h.value]; linarith
  have hψS : 0 < ψ S := by
    have hb' := hs.boundary (S * y.1) (S * y.2) (by rw [← hSn]; ring)
    simp only [hψ]
    nlinarith [pow_pos hS0 2]
  obtain ⟨s, hsI', hψs⟩ := intermediate_value_Ioo hS0.le hcont ⟨hψ0, hψS⟩
  have hψs' : f (1 + s * y.1, s * y.2) = b - s ^ 2 * (1 - n) := by
    simp only [hψ] at hψs; linarith
  have hs2 : s ^ 2 < S ^ 2 := pow_lt_pow_left₀ hsI'.2 hsI'.1.le two_ne_zero
  have hsq : (s * y.1) ^ 2 + (s * y.2) ^ 2 < r ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hs2 h0']
  refine ⟨(1 + s * y.1, s * y.2), ⟨?_, ?_, ?_⟩, ?_⟩
  · show 0 < 1 + s * y.1
    nlinarith [sq_nonneg (s * y.2)]
  · show (1 + s * y.1 - 1) ^ 2 + (s * y.2) ^ 2 < r ^ 2
    rw [show 1 + s * y.1 - 1 = s * y.1 by ring]; exact hsq
  · show f (1 + s * y.1, s * y.2) < b
    rw [hψs']; nlinarith [pow_pos hsI'.1 2]
  · have hw : secW f b (1 + s * y.1, s * y.2) = s ^ 2 := by
      simp only [secW]; rw [hψs']; ring
    have hsne : s ≠ 0 := hsI'.1.ne'
    refine Prod.ext ?_ ?_
    · show (1 + s * y.1 - 1) / √(secW f b (1 + s * y.1, s * y.2)) = y.1
      rw [hw, Real.sqrt_sq hsI'.1.le, show 1 + s * y.1 - 1 = s * y.1 by ring,
        mul_div_cancel_left₀ _ hsne]
    · show s * y.2 / √(secW f b (1 + s * y.1, s * y.2)) = y.2
      rw [hw, Real.sqrt_sq hsI'.1.le, mul_div_cancel_left₀ _ hsne]

theorem image_secF (h : IsMeridianLabel D f) (hs : IsStarData D f r b) :
    secF f b '' mSection f r b = unitDisk := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩; exact secF_mem hp
  · intro hy
    obtain ⟨p, hp, hpy⟩ := hs.surjOn_secF h hy
    exact ⟨p, hp, hpy⟩

/-! ### The derivative -/

theorem fderiv_secF (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {p : ℝ × ℝ}
    (hp : p ∈ mSection f r b) (k : ℝ × ℝ) :
    fderiv ℝ (secF f b) p k =
      ((k.1 * √(secW f b p) - (p.1 - 1) * ((2 * (p.1 - 1) * k.1 + 2 * p.2 * k.2 -
          (k.1 * pt f p + k.2 * pz f p)) / (2 * √(secW f b p)))) /
          √(secW f b p) ^ 2,
        (k.2 * √(secW f b p) - p.2 * ((2 * (p.1 - 1) * k.1 + 2 * p.2 * k.2 -
          (k.1 * pt f p + k.2 * pz f p)) / (2 * √(secW f b p)))) /
          √(secW f b p) ^ 2) := by
  have hw := secW_pos hp
  have hdiff : DifferentiableAt ℝ (secF f b) p :=
    ((hs.contDiffOn_secF h).contDiffAt ((hs.isOpen_mSection h).mem_nhds hp)).differentiableAt
      (by simp)
  have hl : HasDerivAt (fun τ : ℝ => p + τ • k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add p
  have h1 : HasFDerivAt (secF f b) (fderiv ℝ (secF f b) p) ((fun τ : ℝ => p + τ • k) 0) := by
    simpa using hdiff.hasFDerivAt
  refine (h1.comp_hasDerivAt (0 : ℝ) hl).unique ?_
  have hp0 : ((p.1 + 0 * k.1, p.2 + 0 * k.2) : ℝ × ℝ) = p := by simp
  have hfd : DifferentiableAt ℝ f (p.1 + 0 * k.1, p.2 + 0 * k.2) := by
    rw [hp0]; exact differentiableAt_of_smooth h.isOpen h.smooth (hs.section_sub hp.2.1.le)
  have hG := hasDerivAt_line hfd
  simp only [zero_mul, add_zero, Prod.mk.eta] at hG
  have hX : HasDerivAt (fun τ : ℝ => p.1 + τ * k.1 - 1) k.1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const k.1).const_add p.1).sub_const 1
  have hY : HasDerivAt (fun τ : ℝ => p.2 + τ * k.2) k.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k.2).const_add p.2
  have hW : HasDerivAt (fun τ : ℝ => secW f b (p.1 + τ * k.1, p.2 + τ * k.2))
      (2 * (p.1 - 1) * k.1 + 2 * p.2 * k.2 - (k.1 * pt f p + k.2 * pz f p)) 0 := by
    have := (((hX.pow 2).add (hY.pow 2)).add_const b).sub hG
    simp only [secW]
    refine this.congr_deriv ?_
    norm_num
  have hS := hW.sqrt (by rw [hp0]; exact hw.ne')
  have hsne : √(secW f b (p.1 + 0 * k.1, p.2 + 0 * k.2)) ≠ 0 := by
    rw [hp0]; exact (Real.sqrt_pos.2 hw).ne'
  have hd1 := hX.div hS hsne
  have hd2 := hY.div hS hsne
  have hfun : (fun τ : ℝ => secF f b (p + τ • k)) = fun τ =>
      ((p.1 + τ * k.1 - 1) / √(secW f b (p.1 + τ * k.1, p.2 + τ * k.2)),
      (p.2 + τ * k.2) / √(secW f b (p.1 + τ * k.1, p.2 + τ * k.2))) := by
    funext τ
    rw [show p + τ • k = (p.1 + τ * k.1, p.2 + τ * k.2) by ext <;> simp]
    rfl
  show HasDerivAt ((secF f b) ∘ fun τ : ℝ => p + τ • k) _ 0
  rw [Function.comp_def, hfun]
  refine (hd1.prodMk hd2).congr_deriv ?_
  rw [hp0]
  simp

theorem bijective_fderiv_secF (h : IsMeridianLabel D f) (hs : IsStarData D f r b) {p : ℝ × ℝ}
    (hp : p ∈ mSection f r b) : Function.Bijective (fderiv ℝ (secF f b) p) := by
  have hw := secW_pos hp
  have hsw := Real.sqrt_pos.2 hw
  have hs2 := Real.sq_sqrt hw.le
  have hQ : 0 ≤ (p.1 - 1) * pt f p + p.2 * pz f p := by
    by_cases h0 : (p.1 - 1) ^ 2 + p.2 ^ 2 = 0
    · have h1 : p.1 - 1 = 0 := by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]
      rw [h1, h2]; simp
    · have := hs.star (p.1 - 1) p.2 (lt_of_le_of_ne (by positivity) (Ne.symm h0)) hp.2.1.le
      rw [add_sub_cancel] at this
      exact this.le
  have hbg : 0 < b - f p := by linarith [hp.2.2]
  have hinj : Function.Injective (fderiv ℝ (secF f b) p) := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    rw [hs.fderiv_secF h hp k, Prod.ext_iff] at hk
    simp only [Prod.fst_zero, Prod.snd_zero] at hk
    obtain ⟨e1, e2⟩ := hk
    set W' := 2 * (p.1 - 1) * k.1 + 2 * p.2 * k.2 - (k.1 * pt f p + k.2 * pz f p) with hW'
    rw [div_eq_zero_iff] at e1 e2
    have e1' : 2 * secW f b p * k.1 = (p.1 - 1) * W' := by
      rcases e1 with e1 | e1
      · field_simp at e1; rw [← hs2]; linear_combination e1
      · exact absurd e1 (by positivity)
    have e2' : 2 * secW f b p * k.2 = p.2 * W' := by
      rcases e2 with e2 | e2
      · field_simp at e2; rw [← hs2]; linear_combination e2
      · exact absurd e2 (by positivity)
    have hWdef : secW f b p = (p.1 - 1) ^ 2 + p.2 ^ 2 + b - f p := rfl
    have key : W' * (2 * (b - f p) + ((p.1 - 1) * pt f p + p.2 * pz f p)) = 0 := by
      have : 2 * secW f b p * W' = W' * (2 * (p.1 - 1) ^ 2 + 2 * p.2 ^ 2 -
          ((p.1 - 1) * pt f p + p.2 * pz f p)) := by
        rw [hW']
        linear_combination (2 * (p.1 - 1) - pt f p) * e1' + (2 * p.2 - pz f p) * e2'
      rw [hWdef] at this
      linear_combination this
    have hW0 : W' = 0 := (mul_eq_zero.1 key).resolve_right (by positivity)
    rw [hW0, mul_zero] at e1' e2'
    have z1 : k.1 = 0 := by
      rcases mul_eq_zero.1 e1' with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
    have z2 : k.2 = 0 := by
      rcases mul_eq_zero.1 e2' with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
    exact Prod.ext z1 z2
  exact ⟨hinj, LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (secF f b) p).toLinearMap) |>.1 hinj⟩

end IsStarData

/-- **The meridian chart** of the signed witness: the meridian section of
the small solid is a smooth disk. -/
theorem exists_meridianChart_of_star (h : IsMeridianLabel D f) (hs : IsStarData D f r b) :
    ∃ C : ℝ × ℝ → ℝ × ℝ, IsMeridianChart C (mSection f r b) := by
  obtain ⟨G, hG, himg, hinj, hbij⟩ := exists_smooth_inverse (hs.isOpen_mSection h)
    (hs.contDiffOn_secF h) (hs.injOn_secF h) (hs.image_secF h)
    fun p hp => hs.bijective_fderiv_secF h hp
  exact ⟨G, hG, himg, hinj, hbij⟩

end QS.ZeroMomentExample
