module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialReturn
import QS.Proofs.DiskRadialCircle
import QS.Proofs.DiskRadialAverage
import QS.Proofs.DiskRadialHarmonics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Choose

/-! The jet theorem for transported functions on the tube, in the
abstract form used by `RadialTransport`. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set
open scoped ContDiff

variable {g n : ℝ} {A B : ℕ → ℕ → ℝ}

/-- Translate the initial angular argument by `-n l`. The real pair rotates
through the signed angle `m n l`, including when `n` is negative. -/
private noncomputable def rotated (n : ℝ) (A B : ℕ → ℕ → ℝ) : TransportPairs where
  a j m l := wave m (A j m) (-B j m) (n * l)
  b j m l := wave m (B j m) (A j m) (n * l)

private theorem rotated_expansion (n : ℝ) (A B : ℕ → ℕ → ℝ) (j m : ℕ) (l θ : ℝ) :
    wave m (A j m) (B j m) (θ - n * l) =
      (rotated n A B).a j m l * cos (m * θ) + (rotated n A B).b j m l * sin (m * θ) := by
  simp only [rotated, wave, mul_sub, cos_sub, sin_sub]
  ring

private theorem rotated_absent (n : ℝ) {j m : ℕ} (h : A j m = 0 ∧ B j m = 0) :
    (rotated n A B).AbsentOn univ j m := by
  intro l _
  simp [rotated, wave, h]

private theorem wave_deriv (m : ℕ) (a b n l : ℝ) :
    deriv (fun x => wave m a b (n * x)) l = m * n * wave m b (-a) (n * l) := by
  have hd := ((hasDerivAt_id' l).const_mul n).const_mul (m : ℝ)
  have he := ((hd.cos.const_mul a).fun_add (hd.sin.const_mul b)).deriv
  unfold wave
  rw [he]
  ring

private theorem rotated_oscillates (n : ℝ) (A B : ℕ → ℕ → ℝ) (j m : ℕ) :
    (rotated n A B).OscillatesOn n univ j m := by
  refine ⟨?_, ?_, fun l _ => ?_⟩
  · simp only [rotated, wave]; fun_prop
  · simp only [rotated, wave]; fun_prop
  · constructor <;> simp only [rotated, wave_deriv]
    simp only [wave]
    ring

private theorem rotated_periodic {j m : ℕ}
    (hr : A j m = 0 ∧ B j m = 0 ∨ ∃ k : ℤ, (m : ℝ) * (2 * π * (g * n)) = k * (2 * π)) :
    Function.Periodic ((rotated n A B).a j m) (2 * π * g) ∧
    Function.Periodic ((rotated n A B).b j m) (2 * π * g) := by
  rcases hr with hz | ⟨k, hk⟩
  · simp [Function.Periodic, rotated, wave, hz]
  have he (l : ℝ) : (m : ℝ) * (n * (l + 2 * π * g)) = m * (n * l) + k * (2 * π) := by
    rw [← hk]; ring
  constructor <;> intro l <;>
    simp only [rotated, wave, he, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

private theorem rotated_amplitude (n : ℝ) (A B : ℕ → ℕ → ℝ) (j m : ℕ) :
    (rotated n A B).AbsentOn univ j m ∨ ∃ R : ℝ, 0 < R ∧ ∀ l : ℝ,
      (rotated n A B).a j m l ^ 2 + (rotated n A B).b j m l ^ 2 = R := by
  by_cases hz : A j m = 0 ∧ B j m = 0
  · exact Or.inl (rotated_absent n hz)
  refine Or.inr ⟨A j m ^ 2 + B j m ^ 2, ?_, fun l => ?_⟩
  · rcases not_and_or.mp hz with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  · simp only [rotated, wave]
    linear_combination (A j m ^ 2 + B j m ^ 2) * sin_sq_add_cos_sq (m * (n * l))

private theorem rotated_family
    (hs : ∀ j m, ¬TransportPairs.slot j m → A j m = 0 ∧ B j m = 0)
    (hr : ∀ j m, A j m = 0 ∧ B j m = 0 ∨
      ∃ k : ℤ, (m : ℝ) * (2 * π * (g * n)) = k * (2 * π)) :
    (rotated n A B).IsPeriodicFamily n (2 * π * g) where
  support j m hm := rotated_absent n (hs j m hm)
  transport := rotated_oscillates n A B
  periodic j m := rotated_periodic (hr j m)
  amplitude := rotated_amplitude n A B

private theorem initial_expansions {δ g : ℝ} {sp : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hg : 0 < g) (hf : IsTransported δ g sp f)
    {p : ℤ} {h : ℕ} {b : ℝ} (hr : IsReducedSpeed (g * sp 0) p h) (hb : 0 < b)
    (hle : b ≤ δ) (he : ∀ t ∈ Ico 0 b, g * sp t = g * sp 0) (j : ℕ) :
    Expanded j h (radialJet f j 0) := by
  have hδ := hb.trans_le hle
  refine expand_diagonal hr (jet_multilinear hδ hf j 0) ?_ (jet_centered hδ hf j 0)
  intro θ
  have hjet := jet_characteristic hg hf hb hle he j (0 + 2 * π * g) (θ + 2 * π * (g * sp 0))
  rwa [jet_period hδ hf, show θ + 2 * π * (g * sp 0) - sp 0 * (0 + 2 * π * g) = θ by ring]
    at hjet

/-- A smooth function on the tube `ψ < δ`, `2πg`-periodic in `l`,
transported by `∂_l + ω(ψ) R`, with zero angular and zero longitudinal mean, has radial jets
that are real trigonometric polynomials with one global family of oscillating pairs at rate
`m ω(0)`. Either it is flat and every pair vanishes, or `g ω` is a fixed nonzero rational `p/h`
on an initial interval `[0, δ₀)` and only multiples of `h` occur as frequencies. -/
public theorem transported_pairs {δ g : ℝ} {sp : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hg : 0 < g) (hsp : ContDiffOn ℝ ∞ sp (Ico 0 δ))
    (hw : ∀ h ∈ Ico 0 δ, g * sp h ≠ 0) (hf : IsTransported δ g sp f) :
    ∃ c : TransportPairs, c.IsPeriodicFamily (sp 0) (2 * π * g) ∧
      (∀ (j : ℕ) (l θ : ℝ), radialJet f j l θ =
        ∑ m ∈ Finset.Icc 1 j, (c.a j m l * cos (m * θ) + c.b j m l * sin (m * θ))) ∧
      ((Flat f ∧ ∀ j m : ℕ, c.AbsentOn univ j m) ∨
       (¬Flat f ∧ ∃ (p : ℤ) (h : ℕ) (δ₀ : ℝ), IsReducedSpeed (g * sp 0) p h ∧ 0 < δ₀ ∧
          δ₀ ≤ δ ∧ (∀ t ∈ Ico 0 δ₀, g * sp t = g * sp 0) ∧
          ∀ j m : ℕ, ¬h ∣ m → c.AbsentOn univ j m)) := by
  by_cases hflat : Flat f
  · refine ⟨rotated (sp 0) 0 0, rotated_family (by simp) (by simp), ?_,
      Or.inl ⟨hflat, fun j m => rotated_absent _ ⟨rfl, rfl⟩⟩⟩
    intro j l θ
    simp [hflat j l θ, rotated, wave]
  obtain ⟨p, h, b, hr, hb, hle, he⟩ :=
    initial_plateau hδ hsp.continuousOn (hw 0 ⟨le_rfl, hδ⟩) hf hflat
  have hex := initial_expansions hg hf hr hb hle he
  unfold Expanded at hex
  choose A B hs hexp using hex
  refine ⟨rotated (sp 0) A B, rotated_family ?_ ?_, ?_,
    Or.inr ⟨hflat, p, h, b, hr, hb, hle, he, ?_⟩⟩
  · intro j m hm
    exact hs j m (fun h' => hm h'.1)
  · intro j m
    by_cases hm : h ∣ m
    · exact Or.inr ((resonant_iff hr m).1 hm)
    · exact Or.inl (hs j m (fun h' => hm h'.2))
  · intro j l θ
    rw [jet_characteristic hg hf hb hle he, hexp]
    exact Finset.sum_congr rfl (fun m _ => rotated_expansion _ _ _ j m l θ)
  · exact fun j m hm => rotated_absent _ (hs j m (fun h' => hm h'.2))

end DiskRadial
end QS
