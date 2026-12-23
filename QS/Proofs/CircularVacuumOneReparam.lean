module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-! The leafwise reparametrization of the Boozer charts.

For a weight `w`, smooth and positive on the strip `|t| < ε` and `2π`-periodic in the angle,
the normalized primitive `nprim w (t, θ) = 2π ∫₀^θ w(t, ·) / ∫₀^{2π} w(t, ·)` is, on each
leaf, a lift of a circle diffeomorphism. Its leafwise inverse `inv w` is smooth in `(t, ϑ)`
(inverse function theorem for `(t, θ) ↦ (t, nprim w (t, θ))`) and satisfies
`∂_ϑ inv = λ(t) / w (t, inv)` with `λ = ∫₀^{2π} w(t, ·) / 2π`. -/

@[expose] public section

namespace QS.CircularVacuumOne.Reparam

open Real Filter Topology
open scoped ContDiff

noncomputable section

variable {ε : ℝ} {w : ℝ × ℝ → ℝ}

/-- The strip. -/
abbrev U (ε : ℝ) : Set (ℝ × ℝ) := Set.Ioo (-ε) ε ×ˢ Set.univ

/-- The primitive `∫₀^θ w (t, ·)`. -/
def prim (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in (0 : ℝ)..p.2, w (p.1, x)

/-- The normalized primitive. -/
def nprim (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * π * prim w p / prim w (p.1, 2 * π)

/-- The leafwise inverse of `nprim`. -/
def inv (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Function.invFun (fun θ => nprim w (p.1, θ)) p.2

/-- The lift `(t, θ) ↦ (t, nprim w (t, θ))`. -/
def lift (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, nprim w q)

theorem isOpen_U : IsOpen (U ε) := isOpen_Ioo.prod isOpen_univ

theorem prim_eq (p : ℝ × ℝ) : prim w p = p.2 * ∫ s in (0 : ℝ)..1, w (p.1, p.2 * s) := by
  have := intervalIntegral.mul_integral_comp_mul_left (f := fun x => w (p.1, x)) (a := 0)
    (b := 1) p.2
  simp only [mul_zero, mul_one] at this
  exact this.symm

section Smooth

variable (hw : ContDiffOn ℝ ∞ w (U ε))
include hw

theorem continuous_slice {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) : Continuous fun x => w (t, x) :=
  hw.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht, trivial⟩

theorem contDiffOn_prim : ContDiffOn ℝ ∞ (prim w) (U ε) := by
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) => w (p.1, p.2 * s))
      (U ε ×ˢ Set.uIcc 0 1) := by
    have hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2 * q.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)
    exact hw.comp hg.contDiffOn fun q hq => ⟨hq.1.1, trivial⟩
  have hI := hf.parametric_intervalIntegral (μ := MeasureTheory.volume) isOpen_U
  exact (contDiffOn_snd.mul hI).congr fun p _ => prim_eq p

theorem hasDerivAt_prim {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) (θ : ℝ) :
    HasDerivAt (fun θ => prim w (t, θ)) (w (t, θ)) θ :=
  ((continuous_slice hw ht).integral_hasStrictDerivAt 0 θ).hasDerivAt

theorem prim_add_two_pi {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε)
    (hper : ∀ θ, w (t, θ + 2 * π) = w (t, θ)) (θ : ℝ) :
    prim w (t, θ + 2 * π) = prim w (t, θ) + prim w (t, 2 * π) := by
  have hp : Function.Periodic (fun x => w (t, x)) (2 * π) := hper
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => w (t, x)) MeasureTheory.volume a b :=
    fun a b => (continuous_slice hw ht).intervalIntegrable a b
  show ∫ x in (0 : ℝ)..θ + 2 * π, w (t, x) =
    (∫ x in (0 : ℝ)..θ, w (t, x)) + ∫ x in (0 : ℝ)..2 * π, w (t, x)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 θ) (hi θ (θ + 2 * π)),
    hp.intervalIntegral_add_eq θ 0, zero_add]

theorem hasDerivAt_nprim {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) (θ : ℝ) :
    HasDerivAt (fun θ => nprim w (t, θ)) (2 * π * w (t, θ) / prim w (t, 2 * π)) θ :=
  ((hasDerivAt_prim hw ht θ).const_mul (2 * π)).div_const (prim w (t, 2 * π))

variable (hpos : ∀ p, 0 < w p)
include hpos

theorem prim_two_pi_pos {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) : 0 < prim w (t, 2 * π) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_slice hw ht).intervalIntegrable _ _) (fun _ _ => hpos _) two_pi_pos

theorem contDiffOn_nprim : ContDiffOn ℝ ∞ (nprim w) (U ε) := by
  have h1 := contDiffOn_prim hw
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => prim w (p.1, 2 * π)) (U ε) :=
    h1.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun p hp => ⟨hp.1, trivial⟩
  exact ((contDiffOn_const.mul h1).div h2 fun p hp =>
    (prim_two_pi_pos hw hpos hp.1).ne').congr fun p _ => rfl

theorem deriv_nprim_pos {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) (θ : ℝ) :
    0 < 2 * π * w (t, θ) / prim w (t, 2 * π) :=
  div_pos (mul_pos two_pi_pos (hpos _)) (prim_two_pi_pos hw hpos ht)

theorem strictMono_nprim {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) :
    StrictMono fun θ => nprim w (t, θ) :=
  strictMono_of_hasDerivAt_pos (f' := fun θ => 2 * π * w (t, θ) / prim w (t, 2 * π))
    (fun θ => hasDerivAt_nprim hw ht θ) fun θ => deriv_nprim_pos hw hpos ht θ

theorem continuous_nprim {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) :
    Continuous fun θ => nprim w (t, θ) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_nprim hw ht θ).continuousAt

variable {t : ℝ} (ht : t ∈ Set.Ioo (-ε) ε) (hper : ∀ θ, w (t, θ + 2 * π) = w (t, θ))
include ht hper

theorem nprim_add_two_pi (θ : ℝ) : nprim w (t, θ + 2 * π) = nprim w (t, θ) + 2 * π := by
  have hL := (prim_two_pi_pos hw hpos ht).ne'
  simp only [nprim]
  rw [prim_add_two_pi hw ht hper, mul_add, add_div, mul_div_assoc (2 * π) (prim w (t, 2 * π)), div_self hL,
    mul_one]

theorem nprim_int_mul (k : ℤ) : nprim w (t, k * (2 * π)) = k * (2 * π) := by
  have hp : Function.Periodic (fun θ => nprim w (t, θ) - θ) (2 * π) := fun θ => by
    show nprim w (t, θ + 2 * π) - (θ + 2 * π) = nprim w (t, θ) - θ
    rw [nprim_add_two_pi hw hpos ht hper]; ring
  have := hp.int_mul k 0
  simp only [zero_add] at this
  have h0 : nprim w (t, 0) = 0 := by simp [nprim, prim]
  rw [h0] at this
  linarith

theorem surjective_nprim : Function.Surjective fun θ => nprim w (t, θ) := by
  intro y
  have h1 := Int.floor_le (y / (2 * π))
  have h2 := Int.lt_floor_add_one (y / (2 * π))
  rw [le_div_iff₀ two_pi_pos] at h1
  rw [div_lt_iff₀ two_pi_pos] at h2
  have hab : (⌊y / (2 * π)⌋ : ℝ) * (2 * π) ≤ ((⌊y / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  have hmem : y ∈ Set.Icc ((fun θ => nprim w (t, θ)) ((⌊y / (2 * π)⌋ : ℝ) * (2 * π)))
      ((fun θ => nprim w (t, θ)) (((⌊y / (2 * π)⌋ + 1 : ℤ) : ℝ) * (2 * π))) := by
    simp only [nprim_int_mul hw hpos ht hper]
    push_cast
    exact ⟨h1, h2.le⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hab (continuous_nprim hw hpos ht).continuousOn hmem
  exact ⟨θ, hθ⟩

theorem nprim_inv (ϑ : ℝ) : nprim w (t, inv w (t, ϑ)) = ϑ :=
  Function.invFun_eq (surjective_nprim hw hpos ht hper ϑ)

omit hper in
theorem inv_nprim (θ : ℝ) : inv w (t, nprim w (t, θ)) = θ :=
  Function.leftInverse_invFun (strictMono_nprim hw hpos ht).injective θ

end Smooth

theorem contDiffAt_inv (hw : ContDiffOn ℝ ∞ w (U ε)) (hpos : ∀ p, 0 < w p)
    (hper : ∀ t ∈ Set.Ioo (-ε) ε, ∀ θ, w (t, θ + 2 * π) = w (t, θ))
    {p : ℝ × ℝ} (hp : p ∈ U ε) : ContDiffAt ℝ ∞ (inv w) p := by
  obtain ⟨t0, ϑ0⟩ := p
  have ht0 : t0 ∈ Set.Ioo (-ε) ε := hp.1
  have ha : (t0, inv w (t0, ϑ0)) ∈ U ε := ⟨ht0, trivial⟩
  have hN : ContDiffAt ℝ ∞ (nprim w) (t0, inv w (t0, ϑ0)) :=
    (contDiffOn_nprim hw hpos).contDiffAt (isOpen_U.mem_nhds ha)
  have hΦ : ContDiffAt ℝ ∞ (lift w) (t0, inv w (t0, ϑ0)) := contDiffAt_fst.prodMk hN
  obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt (nprim w) D (t0, inv w (t0, ϑ0)) :=
    ⟨_, (hN.differentiableAt (by simp)).hasFDerivAt⟩
  have hD01 : D (0, 1) = 2 * π * w (t0, inv w (t0, ϑ0)) / prim w (t0, 2 * π) := by
    have h1' := hD.comp_hasDerivAt (inv w (t0, ϑ0))
      ((hasDerivAt_const (inv w (t0, ϑ0)) t0).prodMk (hasDerivAt_id (inv w (t0, ϑ0))))
    have h1 : HasDerivAt (fun θ => nprim w (t0, θ)) (D (0, 1)) (inv w (t0, ϑ0)) := h1'
    exact h1.unique (hasDerivAt_nprim hw ht0 _)
  have hpos' : 0 < D (0, 1) := by rw [hD01]; exact deriv_nprim_pos hw hpos ht0 _
  have hLinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have e1 : v.1 = 0 := by have := congrArg Prod.fst hv; simpa using this
    have e2 : D v = 0 := by have := congrArg Prod.snd hv; simpa using this
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [e1]
    rw [hv', map_smul, smul_eq_mul] at e2
    have e3 : v.2 = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact h
      · exact absurd h hpos'.ne'
    exact Prod.ext e1 e3
  let Le : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hLinj⟩
      ).toContinuousLinearEquiv
  have hΦd : HasFDerivAt (lift w) (Le : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t0, inv w (t0, ϑ0)) := by
    have e : (Le : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D := by
      ext <;> rfl
    rw [e]
    exact hasFDerivAt_fst.prodMk hD
  let Ψ := hΦ.toOpenPartialHomeomorph (lift w) hΦd (by simp)
  have hsrc : (t0, inv w (t0, ϑ0)) ∈ Ψ.source :=
    hΦ.mem_toOpenPartialHomeomorph_source hΦd (by simp)
  have htgt : lift w (t0, inv w (t0, ϑ0)) ∈ Ψ.target :=
    hΦ.image_mem_toOpenPartialHomeomorph_target hΦd (by simp)
  have hΦa : lift w (t0, inv w (t0, ϑ0)) = (t0, ϑ0) := by
    show (t0, nprim w (t0, inv w (t0, ϑ0))) = (t0, ϑ0)
    rw [nprim_inv hw hpos ht0 (hper t0 ht0)]
  have hsymm : Ψ.symm (t0, ϑ0) = (t0, inv w (t0, ϑ0)) := by
    have := Ψ.left_inv hsrc
    rw [show (Ψ : ℝ × ℝ → ℝ × ℝ) (t0, inv w (t0, ϑ0)) = (t0, ϑ0) from hΦa] at this
    exact this
  rw [hΦa] at htgt
  have hsm : ContDiffAt ℝ ∞ Ψ.symm (t0, ϑ0) := by
    refine Ψ.contDiffAt_symm (f₀' := Le) htgt ?_ ?_
    · rw [hsymm]; exact hΦd
    · rw [hsymm]; exact hΦ
  have hev : inv w =ᶠ[𝓝 (t0, ϑ0)] fun y => (Ψ.symm y).2 := by
    filter_upwards [Ψ.open_target.mem_nhds htgt, isOpen_U.mem_nhds hp] with y hy hyU
    have hr : lift w (Ψ.symm y) = y := Ψ.right_inv hy
    have e1 : (Ψ.symm y).1 = y.1 := by have := congrArg Prod.fst hr; exact this
    have e2 : nprim w (Ψ.symm y) = y.2 := by have := congrArg Prod.snd hr; exact this
    have hy1 : y.1 ∈ Set.Ioo (-ε) ε := hyU.1
    have e3 : nprim w (y.1, (Ψ.symm y).2) = y.2 := by rw [← e1]; exact e2
    calc inv w y = inv w (y.1, nprim w (y.1, (Ψ.symm y).2)) := by rw [e3]
      _ = (Ψ.symm y).2 := inv_nprim hw hpos hy1 _
  exact (contDiffAt_snd.comp _ hsm).congr_of_eventuallyEq hev

/-- **The reparametrization lemma.** -/
theorem exists_inverse (hw : ContDiffOn ℝ ∞ w (U ε)) (hpos : ∀ p, 0 < w p)
    (hper : ∀ t ∈ Set.Ioo (-ε) ε, ∀ θ, w (t, θ + 2 * π) = w (t, θ)) :
    ∃ S : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ S (Set.Ioo (-ε) ε ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, (∀ ϑ, S (t, ϑ + 2 * π) = S (t, ϑ) + 2 * π) ∧
        StrictMono (fun ϑ => S (t, ϑ)) ∧ Function.Surjective (fun ϑ => S (t, ϑ)) ∧
        ∃ lam > 0, ∀ ϑ, HasDerivAt (fun ϑ => S (t, ϑ)) (lam / w (t, S (t, ϑ))) ϑ := by
  have hS : ContDiffOn ℝ ∞ (inv w) (U ε) := fun p hp =>
    (contDiffAt_inv hw hpos hper hp).contDiffWithinAt
  refine ⟨inv w, hS, fun t ht => ⟨fun ϑ => ?_, ?_,
    fun θ => ⟨nprim w (t, θ), inv_nprim hw hpos ht θ⟩, ?_⟩⟩
  · have := inv_nprim hw hpos ht (inv w (t, ϑ) + 2 * π)
    rw [nprim_add_two_pi hw hpos ht (hper t ht), nprim_inv hw hpos ht (hper t ht)] at this
    exact this
  · intro a b hab
    by_contra hle
    have hle' := (strictMono_nprim hw hpos ht).monotone (not_lt.1 hle)
    simp only [nprim_inv hw hpos ht (hper t ht)] at hle'
    linarith
  · refine ⟨prim w (t, 2 * π) / (2 * π), div_pos (prim_two_pi_pos hw hpos ht) two_pi_pos,
      fun ϑ => ?_⟩
    have hc : ContinuousAt (fun ϑ => inv w (t, ϑ)) ϑ :=
      (hS.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨ht, trivial⟩).continuousAt
    have hd := hasDerivAt_nprim hw ht (inv w (t, ϑ))
    have hne := (deriv_nprim_pos hw hpos ht (inv w (t, ϑ))).ne'
    have := HasDerivAt.of_local_left_inverse hc hd hne
      (Eventually.of_forall fun y => nprim_inv hw hpos ht (hper t ht) y)
    convert this using 1
    rw [inv_div, div_div]

end

end QS.CircularVacuumOne.Reparam
