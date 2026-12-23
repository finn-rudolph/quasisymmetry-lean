module

public import QS.Proofs.CoreExampleMeridian
import QS.Proofs.CoreControlInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The meridian section `S = {t > 0, (t - 1)² + z² < r², g < b}` of a star-shaped
axisymmetric primitive is a smooth disk (`Axi.exists_meridianChart`).

With `v = (t - 1, z)` and `w = |v|² + b - g > 0` on `S`, the map `F = v / √w` (`Axi.merF`)
preserves the rays from `(1, 0)`. A point `y` of the unit disk is `F p` exactly for
`p = (1, 0) + s y` with `s > 0` a root of `ψ(s) = s² (1 - |y|²) + g((1, 0) + s y) - b`, which is
strictly increasing along the ray (`IsStar`) and changes sign before the circle of radius `r`
(`IsBoundary`). So `F` maps `S` bijectively onto the unit disk. Its derivative
`h ↦ h/√w - (w'(h)/(2 w √w)) v` is injective, since `w'(v) = 2|v|² - ∇g·v` and
`2 w - w'(v) = 2 (b - g) + ∇g·v > 0`. The meridian chart is the inverse of `F`
(`CoreControl.exists_smooth_inverse`). -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample
open scoped ContDiff

noncomputable section

namespace Axi

variable {A : Axi}

/-! ### Calculus of `g` in the meridian variables -/

theorem hasDerivAt_line (hA : A.Good) {a c u z s : ℝ} (hs : 0 < a + s * u) :
    HasDerivAt (fun s => A.g (a + s * u) (c + s * z))
      (u * A.Pv (a + s * u) (c + s * z) + z * A.Zv (a + s * u) (c + s * z)) s := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.c_deriv _ hs
  have hT : HasDerivAt (fun s : ℝ => a + s * u) u s := by
    simpa using ((hasDerivAt_id s).mul_const u).const_add a
  have hZ : HasDerivAt (fun s : ℝ => c + s * z) z s := by
    simpa using ((hasDerivAt_id s).mul_const z).const_add c
  have e0 := h0.comp s hT
  have e1 := (h1.comp s hT).mul (hZ.pow 2)
  have e2 := (h2.comp s hT).mul (hZ.pow 4)
  have e3 := (h3.comp s hT).mul (hZ.pow 6)
  refine (((e0.add e1).add e2).add e3).congr_deriv ?_
  simp only [Pv, Zv, Function.comp_def]
  norm_num
  ring

theorem contDiffOn_g (hA : A.Good) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => A.g p.1 p.2) {p | 0 < p.1} := by
  obtain ⟨h0, h1, h2, h3⟩ := hA.c_smooth
  have k : ∀ {c : ℝ → ℝ}, ContDiffOn ℝ ∞ c (Set.Ioi 0) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c p.1) {p | 0 < p.1} := fun hc =>
    hc.comp contDiff_fst.contDiffOn fun _ hp => hp
  have hz : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2) {p : ℝ × ℝ | 0 < p.1} :=
    contDiff_snd.contDiffOn
  exact (((k h0).add ((k h1).mul (hz.pow 2))).add ((k h2).mul (hz.pow 4))).add
    ((k h3).mul (hz.pow 6))

theorem continuousOn_ray (hA : A.Good) {u z : ℝ} {S : Set ℝ} (hS : ∀ s ∈ S, 0 < 1 + s * u) :
    ContinuousOn (fun s => A.g (1 + s * u) (s * z)) S := fun s hs =>
  (hasDerivAt_ray hA (hS s hs)).continuousAt.continuousWithinAt

theorem one_add_pos_of_sq_le {r u : ℝ} (hr : r ^ 2 < 1) (h : u ^ 2 ≤ r ^ 2) : 0 < 1 + u := by
  nlinarith

/-- `g` increases strictly along the ray through `(u, z)` up to radius `r`. -/
theorem strictMonoOn_ray (hA : A.Good) {r : ℝ} (hr : r ^ 2 < 1) (hstar : A.IsStar r)
    {u z S : ℝ} (h0 : 0 < u ^ 2 + z ^ 2) (hS : S ^ 2 * (u ^ 2 + z ^ 2) ≤ r ^ 2) :
    StrictMonoOn (fun s => A.g (1 + s * u) (s * z)) (Set.Icc 0 S) := by
  have hsq : ∀ s ∈ Set.Icc 0 S, (s * u) ^ 2 + (s * z) ^ 2 ≤ r ^ 2 := fun s hs => by
    have hs2 : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    nlinarith [mul_le_mul_of_nonneg_right hs2 h0.le]
  have hpos : ∀ s ∈ Set.Icc 0 S, 0 < 1 + s * u := fun s hs =>
    one_add_pos_of_sq_le hr (by nlinarith [hsq s hs, sq_nonneg (s * z)])
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 S) (continuousOn_ray hA hpos) fun s hs => ?_
  rw [interior_Icc] at hs
  have hsI : s ∈ Set.Icc 0 S := ⟨hs.1.le, hs.2.le⟩
  rw [(hasDerivAt_ray hA (hpos s hsI)).deriv]
  have h := hstar (s * u) (s * z) (by nlinarith [mul_pos (pow_pos hs.1 2) h0]) (hsq s hsI)
  have : 0 < s * (u * A.Pv (1 + s * u) (s * z) + z * A.Zv (1 + s * u) (s * z)) := by linarith
  exact pos_of_mul_pos_right this hs.1.le

/-! ### The map onto the unit disk -/

/-- `w = |v|² + b - g`, with `v = p - (1, 0)`. -/
def merW (A : Axi) (b : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 - 1) ^ 2 + p.2 ^ 2 + b - A.g p.1 p.2

/-- The map of the meridian section onto the unit disk. -/
def merF (A : Axi) (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - 1) / √(A.merW b p), p.2 / √(A.merW b p))

variable {r b : ℝ}

theorem merW_gt {p : ℝ × ℝ} (hp : p ∈ A.meridianSection r b) :
    (p.1 - 1) ^ 2 + p.2 ^ 2 < A.merW b p := by
  have := hp.2.2; unfold merW; linarith

theorem merW_pos {p : ℝ × ℝ} (hp : p ∈ A.meridianSection r b) : 0 < A.merW b p :=
  lt_of_le_of_lt (by positivity) (merW_gt hp)

theorem isOpen_meridianSection (hA : A.Good) : IsOpen (A.meridianSection r b) := by
  set O := {p : ℝ × ℝ | 0 < p.1} ∩ {p | (p.1 - 1) ^ 2 + p.2 ^ 2 < r ^ 2} with hOdef
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (f := fun p : ℝ × ℝ => (p.1 - 1) ^ 2 + p.2 ^ 2) (by fun_prop) continuous_const)
  have h := ((contDiffOn_g hA).continuousOn.mono fun p (hp : p ∈ O) => hp.1).isOpen_inter_preimage
    hO (isOpen_Iio (a := b))
  convert h using 1
  ext p
  simp only [meridianSection, hOdef, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_Iio]
  tauto

theorem contDiffOn_merF (hA : A.Good) : ContDiffOn ℝ ∞ (A.merF b) (A.meridianSection r b) := by
  have hg := (contDiffOn_g hA).mono fun p (hp : p ∈ A.meridianSection r b) => hp.1
  have hw : ContDiffOn ℝ ∞ (A.merW b) (A.meridianSection r b) := by
    unfold merW
    exact ((((contDiff_fst.sub contDiff_const).pow 2).add (contDiff_snd.pow 2)).add
      contDiff_const).contDiffOn.sub hg
  have hs : ContDiffOn ℝ ∞ (fun p => √(A.merW b p)) (A.meridianSection r b) :=
    hw.sqrt fun p hp => (merW_pos hp).ne'
  have hne : ∀ p ∈ A.meridianSection r b, √(A.merW b p) ≠ 0 := fun p hp =>
    (Real.sqrt_pos.2 (merW_pos hp)).ne'
  exact ((contDiff_fst.sub contDiff_const).contDiffOn.div hs hne).prodMk
    (contDiff_snd.contDiffOn.div hs hne)

/-- A point of `S` is `(1, 0) + s F(p)` with `s = √w` a root of `ψ`. -/
theorem merF_root {p : ℝ × ℝ} (hp : p ∈ A.meridianSection r b) :
    p = (1 + √(A.merW b p) * (A.merF b p).1, √(A.merW b p) * (A.merF b p).2) ∧
      √(A.merW b p) ^ 2 * (1 - ((A.merF b p).1 ^ 2 + (A.merF b p).2 ^ 2)) +
        A.g p.1 p.2 - b = 0 := by
  have hw := merW_pos hp
  have hs := Real.sqrt_pos.2 hw
  have hs2 := Real.sq_sqrt hw.le
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · simp only [merF]; field_simp; ring
  · simp only [merF]; field_simp
  · simp only [merF]
    rw [div_pow, div_pow, hs2]
    field_simp
    unfold merW
    ring

theorem merF_mem {p : ℝ × ℝ} (hp : p ∈ A.meridianSection r b) : A.merF b p ∈ unitDisk := by
  have hw := merW_pos hp
  show ((p.1 - 1) / √(A.merW b p)) ^ 2 + (p.2 / √(A.merW b p)) ^ 2 < 1
  rw [div_pow, div_pow, Real.sq_sqrt hw.le, ← add_div, div_lt_one hw]
  exact merW_gt hp

/-- `ψ(s) = s² (1 - |y|²) + g((1, 0) + s y) - b` increases strictly up to radius `r`. -/
theorem strictMonoOn_psiRay (hA : A.Good) (hr : r ^ 2 < 1) (hstar : A.IsStar r)
    {y : ℝ × ℝ} (hy : y ∈ unitDisk) (h0 : 0 < y.1 ^ 2 + y.2 ^ 2) {S : ℝ}
    (hS : S ^ 2 * (y.1 ^ 2 + y.2 ^ 2) ≤ r ^ 2) :
    StrictMonoOn (fun s => s ^ 2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) + A.g (1 + s * y.1) (s * y.2) - b)
      (Set.Icc 0 S) := by
  have hy' : y.1 ^ 2 + y.2 ^ 2 < 1 := hy
  have hm := strictMonoOn_ray hA hr hstar h0 hS
  intro s hs s' hs' hss'
  have h1 := hm hs hs' hss'
  have h2 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.1 hss'.le 2
  simp only at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 1 - (y.1 ^ 2 + y.2 ^ 2))]

theorem injOn_merF (hA : A.Good) (hr : r ^ 2 < 1) (hstar : A.IsStar r) :
    Set.InjOn (A.merF b) (A.meridianSection r b) := by
  intro p hp p' hp' h
  obtain ⟨e, he⟩ := merF_root hp
  obtain ⟨e', he'⟩ := merF_root hp'
  set y := A.merF b p with hy
  rw [← h] at e' he'
  set s := √(A.merW b p)
  set s' := √(A.merW b p')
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
    have hm := strictMonoOn_psiRay (b := b) hA hr hstar (merF_mem hp) h0' hS
    have hg : A.g p.1 p.2 = A.g (1 + s * y.1) (s * y.2) := by
      conv_lhs => rw [e]
    have hg' : A.g p'.1 p'.2 = A.g (1 + s' * y.1) (s' * y.2) := by
      conv_lhs => rw [e']
    rw [hg] at he
    rw [hg'] at he'
    have hss : s = s' := hm.injOn ⟨hs0, le_max_left _ _⟩ ⟨hs0', le_max_right _ _⟩
      (he.trans he'.symm)
    rw [e, e', hss]

theorem surjOn_merF (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hb : 0 < b) (hbd : A.IsBoundary r b) {y : ℝ × ℝ} (hy : y ∈ unitDisk) :
    ∃ p ∈ A.meridianSection r b, A.merF b p = y := by
  have hy' : y.1 ^ 2 + y.2 ^ 2 < 1 := hy
  by_cases h0 : y.1 ^ 2 + y.2 ^ 2 = 0
  · have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have hg : A.g 1 0 = 0 := g_one_zero hc0
    refine ⟨(1, 0), ⟨one_pos, by simpa using pow_pos hr0 2, by simpa [hg] using hb⟩, ?_⟩
    simp [merF, merW, h1, h2, Prod.ext_iff]
  have h0' : 0 < y.1 ^ 2 + y.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  set n := y.1 ^ 2 + y.2 ^ 2 with hn
  set S := r / √n with hSdef
  have hsn := Real.sqrt_pos.2 h0'
  have hS0 : 0 < S := div_pos hr0 hsn
  have hSn : S ^ 2 * n = r ^ 2 := by
    rw [hSdef, div_pow, Real.sq_sqrt h0'.le]; field_simp
  set ψ := fun s => s ^ 2 * (1 - n) + A.g (1 + s * y.1) (s * y.2) - b with hψ
  have hpos : ∀ s ∈ Set.Icc 0 S, 0 < 1 + s * y.1 := fun s hs => by
    have hs2 : s ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    have hle : (s * y.1) ^ 2 ≤ r ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hs2 h0'.le, sq_nonneg (s * y.2)]
    exact one_add_pos_of_sq_le hr hle
  have hcont : ContinuousOn ψ (Set.Icc 0 S) := by
    have h1 : ContinuousOn (fun s : ℝ => s ^ 2 * (1 - n)) (Set.Icc 0 S) := by fun_prop
    exact (h1.add (continuousOn_ray hA hpos)).sub continuousOn_const
  have hψ0 : ψ 0 < 0 := by
    simp only [hψ]; rw [show (1 : ℝ) + 0 * y.1 = 1 by ring, show (0 : ℝ) * y.2 = 0 by ring,
      g_one_zero hc0]; linarith
  have hψS : 0 < ψ S := by
    have hb' := hbd (S * y.1) (S * y.2) (by rw [← hSn]; ring)
    simp only [hψ]
    nlinarith [pow_pos hS0 2]
  obtain ⟨s, hs, hψs⟩ := intermediate_value_Ioo hS0.le hcont ⟨hψ0, hψS⟩
  have hsI : s ∈ Set.Icc 0 S := ⟨hs.1.le, hs.2.le⟩
  have hψs' : A.g (1 + s * y.1) (s * y.2) = b - s ^ 2 * (1 - n) := by
    simp only [hψ] at hψs; linarith
  have hs2 : s ^ 2 < S ^ 2 := pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
  refine ⟨(1 + s * y.1, s * y.2), ⟨hpos s hsI, ?_, ?_⟩, ?_⟩
  · simp only; nlinarith [mul_lt_mul_of_pos_right hs2 h0']
  · simp only; rw [hψs']; nlinarith [pow_pos hs.1 2]
  · have hw : A.merW b (1 + s * y.1, s * y.2) = s ^ 2 := by
      simp only [merW]; rw [hψs']; ring
    have hsne : s ≠ 0 := hs.1.ne'
    refine Prod.ext ?_ ?_
    · show (1 + s * y.1 - 1) / √(A.merW b (1 + s * y.1, s * y.2)) = y.1
      rw [hw, Real.sqrt_sq hs.1.le, show 1 + s * y.1 - 1 = s * y.1 by ring,
        mul_div_cancel_left₀ _ hsne]
    · show s * y.2 / √(A.merW b (1 + s * y.1, s * y.2)) = y.2
      rw [hw, Real.sqrt_sq hs.1.le, mul_div_cancel_left₀ _ hsne]

theorem image_merF (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hb : 0 < b) (hbd : A.IsBoundary r b) :
    A.merF b '' A.meridianSection r b = unitDisk := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩; exact merF_mem hp
  · intro hy
    obtain ⟨p, hp, hpy⟩ := surjOn_merF hA hc0 hr0 hr hb hbd hy
    exact ⟨p, hp, hpy⟩

/-! ### The derivative -/

theorem fderiv_merF (hA : A.Good) {p : ℝ × ℝ} (hp : p ∈ A.meridianSection r b) (h : ℝ × ℝ) :
    fderiv ℝ (A.merF b) p h =
      ((h.1 * √(A.merW b p) - (p.1 - 1) * ((2 * (p.1 - 1) * h.1 + 2 * p.2 * h.2 -
          (h.1 * A.Pv p.1 p.2 + h.2 * A.Zv p.1 p.2)) / (2 * √(A.merW b p)))) /
          √(A.merW b p) ^ 2,
        (h.2 * √(A.merW b p) - p.2 * ((2 * (p.1 - 1) * h.1 + 2 * p.2 * h.2 -
          (h.1 * A.Pv p.1 p.2 + h.2 * A.Zv p.1 p.2)) / (2 * √(A.merW b p)))) /
          √(A.merW b p) ^ 2) := by
  have hw := merW_pos hp
  have hdiff : DifferentiableAt ℝ (A.merF b) p :=
    ((contDiffOn_merF hA).contDiffAt ((isOpen_meridianSection hA).mem_nhds hp)).differentiableAt
      (by simp)
  have hl : HasDerivAt (fun τ : ℝ => p + τ • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add p
  have h1 : HasFDerivAt (A.merF b) (fderiv ℝ (A.merF b) p) ((fun τ : ℝ => p + τ • h) 0) := by
    simpa using hdiff.hasFDerivAt
  refine (h1.comp_hasDerivAt (0 : ℝ) hl).unique ?_
  -- the line derivative
  have hp1 : 0 < p.1 + 0 * h.1 := by simpa using hp.1
  have hG := hasDerivAt_line (c := p.2) (z := h.2) hA hp1
  simp only [zero_mul, add_zero] at hG
  have hX : HasDerivAt (fun τ : ℝ => p.1 + τ * h.1 - 1) h.1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const h.1).const_add p.1).sub_const 1
  have hY : HasDerivAt (fun τ : ℝ => p.2 + τ * h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.2).const_add p.2
  have hW : HasDerivAt (fun τ : ℝ => A.merW b (p.1 + τ * h.1, p.2 + τ * h.2))
      (2 * (p.1 - 1) * h.1 + 2 * p.2 * h.2 - (h.1 * A.Pv p.1 p.2 + h.2 * A.Zv p.1 p.2)) 0 := by
    have := (((hX.pow 2).add (hY.pow 2)).add_const b).sub hG
    simp only [merW]
    refine this.congr_deriv ?_
    norm_num
  have hp0 : ((p.1 + 0 * h.1, p.2 + 0 * h.2) : ℝ × ℝ) = p := by simp
  have hS := hW.sqrt (by rw [hp0]; exact hw.ne')
  have hsne : √(A.merW b (p.1 + 0 * h.1, p.2 + 0 * h.2)) ≠ 0 := by
    rw [hp0]; exact (Real.sqrt_pos.2 hw).ne'
  have hd1 := hX.div hS hsne
  have hd2 := hY.div hS hsne
  have hfun : (fun τ : ℝ => A.merF b (p + τ • h)) = fun τ =>
      ((p.1 + τ * h.1 - 1) / √(A.merW b (p.1 + τ * h.1, p.2 + τ * h.2)),
      (p.2 + τ * h.2) / √(A.merW b (p.1 + τ * h.1, p.2 + τ * h.2))) := by
    funext τ
    rw [show p + τ • h = (p.1 + τ * h.1, p.2 + τ * h.2) by ext <;> simp]
    rfl
  show HasDerivAt ((A.merF b) ∘ fun τ : ℝ => p + τ • h) _ 0
  rw [Function.comp_def, hfun]
  refine (hd1.prodMk hd2).congr_deriv ?_
  rw [hp0]
  simp

theorem bijective_fderiv_merF (hA : A.Good) (hstar : A.IsStar r) {p : ℝ × ℝ}
    (hp : p ∈ A.meridianSection r b) : Function.Bijective (fderiv ℝ (A.merF b) p) := by
  have hw := merW_pos hp
  have hs := Real.sqrt_pos.2 hw
  have hs2 := Real.sq_sqrt hw.le
  have hQ : 0 ≤ (p.1 - 1) * A.Pv p.1 p.2 + p.2 * A.Zv p.1 p.2 := by
    by_cases h0 : (p.1 - 1) ^ 2 + p.2 ^ 2 = 0
    · have h1 : p.1 - 1 = 0 := by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]
      rw [h1, h2]; simp
    · have := hstar (p.1 - 1) p.2 (lt_of_le_of_ne (by positivity) (Ne.symm h0)) hp.2.1.le
      rw [add_sub_cancel] at this
      exact this.le
  have hbg : 0 < b - A.g p.1 p.2 := by linarith [hp.2.2]
  have hinj : Function.Injective (fderiv ℝ (A.merF b) p) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    rw [fderiv_merF hA hp h, Prod.ext_iff] at hh
    simp only [Prod.fst_zero, Prod.snd_zero] at hh
    obtain ⟨e1, e2⟩ := hh
    set W' := 2 * (p.1 - 1) * h.1 + 2 * p.2 * h.2 - (h.1 * A.Pv p.1 p.2 + h.2 * A.Zv p.1 p.2)
      with hW'
    rw [div_eq_zero_iff] at e1 e2
    have e1' : 2 * A.merW b p * h.1 = (p.1 - 1) * W' := by
      rcases e1 with e1 | e1
      · field_simp at e1; rw [← hs2]; linear_combination e1
      · exact absurd e1 (by positivity)
    have e2' : 2 * A.merW b p * h.2 = p.2 * W' := by
      rcases e2 with e2 | e2
      · field_simp at e2; rw [← hs2]; linear_combination e2
      · exact absurd e2 (by positivity)
    have hWdef : A.merW b p = (p.1 - 1) ^ 2 + p.2 ^ 2 + b - A.g p.1 p.2 := rfl
    have key : W' * (2 * (b - A.g p.1 p.2) + ((p.1 - 1) * A.Pv p.1 p.2 +
        p.2 * A.Zv p.1 p.2)) = 0 := by
      have : 2 * A.merW b p * W' = W' * (2 * (p.1 - 1) ^ 2 + 2 * p.2 ^ 2 -
          ((p.1 - 1) * A.Pv p.1 p.2 + p.2 * A.Zv p.1 p.2)) := by
        rw [hW']
        linear_combination (2 * (p.1 - 1) - A.Pv p.1 p.2) * e1' + (2 * p.2 - A.Zv p.1 p.2) * e2'
      rw [hWdef] at this
      linear_combination this
    have hW0 : W' = 0 := (mul_eq_zero.1 key).resolve_right (by positivity)
    rw [hW0, mul_zero] at e1' e2'
    have z1 : h.1 = 0 := by
      rcases mul_eq_zero.1 e1' with h | h
      · exact absurd h (by positivity)
      · exact h
    have z2 : h.2 = 0 := by
      rcases mul_eq_zero.1 e2' with h | h
      · exact absurd h (by positivity)
      · exact h
    exact Prod.ext z1 z2
  exact ⟨hinj, LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (A.merF b) p).toLinearMap) |>.1 hinj⟩

/-- **The meridian chart.** The meridian section of a star-shaped primitive is a smooth disk. -/
theorem exists_meridianChart (hA : A.Good) (hc0 : A.c0 1 = 0) (hr0 : 0 < r) (hr : r ^ 2 < 1)
    (hb : 0 < b) (hstar : A.IsStar r) (hbd : A.IsBoundary r b) :
    ∃ D : ℝ × ℝ → ℝ × ℝ, IsMeridianChart D (A.meridianSection r b) := by
  obtain ⟨G, hG, himg, hinj, hbij⟩ := CoreControl.exists_smooth_inverse
    (isOpen_meridianSection hA) (contDiffOn_merF hA) (injOn_merF hA hr hstar)
    (image_merF hA hc0 hr0 hr hb hbd) fun p hp => bijective_fderiv_merF hA hstar hp
  exact ⟨G, hG, himg, hinj, hbij⟩

end Axi

end

end QS.CoreExample
