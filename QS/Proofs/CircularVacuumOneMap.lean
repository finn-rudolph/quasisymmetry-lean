module

public import QS.Defs.CircularVacuumOne
public import QS.Proofs.CircularVacuumOneCoef
public import QS.Proofs.FillingExampleChart
import QS.Proofs.FillingExampleSolid
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The flux-coordinate map of the pairing-one collar, with the coefficient `a = pairingOneCoef`
in the hodograph equation `T = (a/ρ) (Pz, -Pρ)`.

`G (t, θ, φ) = frame φ ρ 0 z` with `(ρ, z) = Y (t, θ)`. The covectors `H = P/(a|P|²)` (the
poloidal field, `⟪H, dG w⟫ = w_θ/a`), `E = ρ (Pz, -Pρ)/(a|P|²)` (the label gradient,
`⟪E, dG w⟫ = w_t`) and `A = e_φ/ρ` (`⟪A, dG w⟫ = w_φ`). The pairing-one field is
`H1 = -H + A`. -/

@[expose] public section

namespace QS.CircularVacuumOne

open Real FillingExample
open scoped ContDiff

noncomputable section

variable (Y : ℝ × ℝ → ℝ × ℝ)

/-- Label and angles `(t, (θ, φ))`. -/
abbrev Q := ℝ × (ℝ × ℝ)

/-- The open slab of labels `|t| < ε`. -/
def slab (ε : ℝ) : Set Q := Set.Ioo (-ε) ε ×ˢ Set.univ

/-- The flux-coordinate map. -/
def G (q : Q) : E3 := frame q.2.2 (Y (q.1, q.2.1)).1 0 (Y (q.1, q.2.1)).2

/-- Cylindrical radius. -/
def rad (q : Q) : ℝ := (Y (q.1, q.2.1)).1

/-- `∂ₜY`. -/
def T (q : Q) : ℝ × ℝ := fderiv ℝ Y (q.1, q.2.1) (1, 0)

/-- `∂_θY`. -/
def P (q : Q) : ℝ × ℝ := fderiv ℝ Y (q.1, q.2.1) (0, 1)

/-- `|∂_θY|²`. -/
def n2 (q : Q) : ℝ := (P Y q).1 ^ 2 + (P Y q).2 ^ 2

/-- The coefficient at a chart point. -/
def ca (q : Q) : ℝ := pairingOneCoef q.2.1

/-- The poloidal field at a chart point. -/
def H (q : Q) : E3 :=
  frame q.2.2 ((P Y q).1 / (ca q * n2 Y q)) 0 ((P Y q).2 / (ca q * n2 Y q))

/-- The label gradient at a chart point. -/
def E (q : Q) : E3 :=
  frame q.2.2 (rad Y q * (P Y q).2 / (ca q * n2 Y q)) 0 (-(rad Y q * (P Y q).1) / (ca q * n2 Y q))

/-- The azimuth covector at a chart point. -/
def A (q : Q) : E3 := frame q.2.2 0 (rad Y q)⁻¹ 0

/-- The pairing-one field at a chart point, `-H + A`. -/
def H1 (q : Q) : E3 :=
  frame q.2.2 (-((P Y q).1 / (ca q * n2 Y q))) (rad Y q)⁻¹ (-((P Y q).2 / (ca q * n2 Y q)))

/-- The differential of `G`. -/
def dG (q : Q) (w : Q) : E3 :=
  frame q.2.2 (w.1 * (T Y q).1 + w.2.1 * (P Y q).1) (w.2.2 * rad Y q)
    (w.1 * (T Y q).2 + w.2.1 * (P Y q).2)

variable {Y}

theorem mem_slab {ε : ℝ} {q : Q} : q ∈ slab ε ↔ q.1 ∈ Set.Ioo (-ε) ε := by
  simp [slab]

theorem isOpen_slab (ε : ℝ) : IsOpen (slab ε) := isOpen_Ioo.prod isOpen_univ

theorem slab_mono {ε δ : ℝ} (h : ε ≤ δ) : slab ε ⊆ slab δ := fun q hq => by
  rw [mem_slab] at hq ⊢; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-! ### The differential -/

theorem fderiv_Y_apply (Y : ℝ × ℝ → ℝ × ℝ) (q : Q) (a b : ℝ) :
    fderiv ℝ Y (q.1, q.2.1) (a, b) = a • T Y q + b • P Y q := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul]; rfl

/-- The differential of `G` at a point where `Y` and `G` are differentiable. -/
theorem fderiv_G {q : Q} (hG : DifferentiableAt ℝ (G Y) q) (hY : DifferentiableAt ℝ Y (q.1, q.2.1))
    (v : Q) : fderiv ℝ (G Y) q v = dG Y q v := by
  have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h1 := hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hψ : HasDerivAt (fun r : ℝ => (q + r • v).2.2) v.2.2 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add q.2.2
    simpa using this
  have hm : HasDerivAt (fun r : ℝ => ((q + r • v).1, (q + r • v).2.1)) (v.1, v.2.1) 0 := by
    have a := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
    have b := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add q.2.1
    simpa using a.prodMk b
  have hc := hY.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hm (by simp)
  have hP : HasDerivAt (fun r : ℝ => (Y ((q + r • v).1, (q + r • v).2.1)).1)
      (fderiv ℝ Y (q.1, q.2.1) (v.1, v.2.1)).1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := Y (q.1, q.2.1))).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have hZ : HasDerivAt (fun r : ℝ => (Y ((q + r • v).1, (q + r • v).2.1)).2)
      (fderiv ℝ Y (q.1, q.2.1) (v.1, v.2.1)).2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := Y (q.1, q.2.1))).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have h2 := hasDerivAt_frame hψ hP hZ
  have e := h1.unique h2
  simp only [zero_smul, add_zero] at e
  rw [e, fderiv_Y_apply]
  simp only [dG, rad, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  congr 1 <;> ring

/-! ### Smoothness -/

/-- The frame map `(φ, (a, c)) ↦ frame φ a 0 c`. -/
theorem contDiff_frame0 :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => frame p.1 p.2.1 0 p.2.2 := by
  rw [contDiff_piLp]
  intro i
  have hc : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => cos p.1 := contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => sin p.1 := contDiff_sin.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.2.2 := contDiff_snd.comp contDiff_snd
  fin_cases i
  · simpa [frame] using ha.mul hc
  · simpa [frame] using ha.mul hs
  · simpa [frame] using hz

theorem contDiffOn_G {δ : ℝ} (h : IsPairingOneSolution δ Y) :
    ContDiffOn ℝ ∞ (G Y) (slab δ) := by
  have hm : ContDiffOn ℝ ∞ (fun q : Q => Y (q.1, q.2.1)) (slab δ) :=
    h.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun q hq => ⟨(mem_slab.1 hq), trivial⟩)
  have hK : ContDiffOn ℝ ∞ (fun q : Q => (q.2.2, Y (q.1, q.2.1))) (slab δ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.prodMk hm
  exact contDiff_frame0.comp_contDiffOn hK

theorem contDiffAt_G {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ) :
    ContDiffAt ℝ ∞ (G Y) q :=
  (contDiffOn_G h).contDiffAt ((isOpen_slab δ).mem_nhds hq)

theorem contDiffAt_Y {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ) :
    ContDiffAt ℝ ∞ Y (q.1, q.2.1) :=
  h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨mem_slab.1 hq, trivial⟩)

theorem fderiv_G_eq {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ)
    (v : Q) : fderiv ℝ (G Y) q v = dG Y q v :=
  fderiv_G ((contDiffAt_G h hq).differentiableAt (by simp))
    ((contDiffAt_Y h hq).differentiableAt (by simp)) v

/-! ### The dual covectors -/

theorem T_eq {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ) :
    T Y q = (ca q / rad Y q) • ((P Y q).2, -(P Y q).1) :=
  h.equation q.1 (mem_slab.1 hq) q.2.1

theorem ca_pos (q : Q) : 0 < ca q := coef_pos q.2.1

theorem rad_pos {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ) :
    0 < rad Y q :=
  h.radius_pos q.1 (mem_slab.1 hq) q.2.1

theorem inner_H_dG {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ)
    (hn : 0 < n2 Y q) (w : Q) : inner ℝ (H Y q) (dG Y q w) = w.2.1 / ca q := by
  rw [H, dG, inner_frame, T_eq h hq]
  have hr := (rad_pos h hq).ne'
  have ha := (ca_pos q).ne'
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [n2] at hn ⊢
  field_simp
  ring

theorem inner_E_dG {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ)
    (hn : 0 < n2 Y q) (w : Q) : inner ℝ (E Y q) (dG Y q w) = w.1 := by
  rw [E, dG, inner_frame, T_eq h hq]
  have hr := (rad_pos h hq).ne'
  have ha := (ca_pos q).ne'
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [n2] at hn ⊢
  field_simp
  ring

theorem inner_A_dG {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ)
    (w : Q) : inner ℝ (A Y q) (dG Y q w) = w.2.2 := by
  rw [A, dG, inner_frame]
  have hr := (rad_pos h hq).ne'
  field_simp
  ring

theorem dG_injective {δ : ℝ} (h : IsPairingOneSolution δ Y) {q : Q} (hq : q ∈ slab δ)
    (hn : 0 < n2 Y q) : Function.Injective (fderiv ℝ (G Y) q) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [fderiv_G_eq h hq] at hw
  have e1 := inner_E_dG h hq hn w
  have e2 := inner_H_dG h hq hn w
  have e3 := inner_A_dG h hq w
  rw [hw, inner_zero_right] at e1 e2 e3
  have e2' : w.2.1 = 0 := by
    have := (ca_pos q).ne'
    field_simp at e2
    linarith
  ext <;> simp [← e1, e2', ← e3]

theorem frame_neg1 (ψ a b c : ℝ) : -frame ψ a b c = frame ψ (-a) (-b) (-c) := by
  rw [← neg_one_smul ℝ (frame ψ a b c), frame_smul]; simp

theorem H1_eq (q : Q) : H1 Y q = -H Y q + A Y q := by
  simp only [H1, H, A, frame_neg1, frame_add]
  congr 1 <;> ring

end

end QS.CircularVacuumOne
