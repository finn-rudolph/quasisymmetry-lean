module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Label jets at fixed angles for smooth functions of `(t, u) ∈ ℝ × ℝ²` on an open
set containing the line `t = t₀`, and the triangular induction. General
calculus, not about this project (kept in `QS/Proofs/` because `QS/Lib/` is reserved).

`jet t₀ g m u` is the `m`-th derivative in `t` at `t₀` of `t ↦ g (t, u)`. If the jets of `g` of
order at most `k` do not depend on `u`, the angle derivatives of `g` have vanishing jets of order
at most `k` (`jet_du_eq_zero`, by symmetry of second derivatives). For an operator
`𝒳 = α ∂ₜ + β₁ ∂₁ + β₂ ∂₂` whose coefficient `α` has `u`-independent jets with value `a₀` on the
line, `leading` gives the iterates `gᵢ` with `gᵢ₊₁ = 𝒳 gᵢ`: if the jets of `g₀` of order
`< n` are independent of `u`, then for `i ≤ n` and `m ≤ n - i`, `jet gᵢ m - a₀ⁱ jet g₀ (m+i)`
is independent of `u`. -/

public section

namespace QS.LabelJet

open Set Filter Topology
open scoped ContDiff

/-- The `m`-th label derivative at `t₀` at fixed angles `u`. -/
@[expose] noncomputable def jet (t₀ : ℝ) (g : ℝ × (ℝ × ℝ) → ℝ) (m : ℕ) (u : ℝ × ℝ) : ℝ :=
  iteratedDeriv m (fun t => g (t, u)) t₀

/-- The label derivative. -/
@[expose] noncomputable def dt (g : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ := fderiv ℝ g q (1, 0)

/-- The angle derivative in the direction `v`. -/
@[expose] noncomputable def du (v : ℝ × ℝ) (g : ℝ × (ℝ × ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ g q (0, v)

variable {t₀ : ℝ} {O : Set (ℝ × (ℝ × ℝ))}

theorem smooth_dt (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (dt g) O :=
  (hg.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem smooth_du (hO : IsOpen O) (v : ℝ × ℝ) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (du v g) O :=
  (hg.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem smooth_dt_iterate (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (m : ℕ) : ContDiffOn ℝ ∞ (dt^[m] g) O := by
  induction m with
  | zero => exact hg
  | succ m ih => rw [Function.iterate_succ_apply']; exact smooth_dt hO ih

theorem line_mem (hO : IsOpen O) {u : ℝ × ℝ} (hu : (t₀, u) ∈ O) :
    ∀ᶠ t in 𝓝 t₀, ((t, u) : ℝ × (ℝ × ℝ)) ∈ O :=
  (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hu)

theorem line_contDiffAt (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {t : ℝ} {u : ℝ × ℝ} (hu : (t, u) ∈ O) : ContDiffAt ℝ ∞ (fun t => g (t, u)) t :=
  (hg.contDiffAt (hO.mem_nhds hu)).comp t
    ((contDiff_id.prodMk contDiff_const).contDiffAt)

theorem line_hasDerivAt {g : ℝ × (ℝ × ℝ) → ℝ} {t : ℝ} {u : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (t, u)) :
    HasDerivAt (fun t => g (t, u)) (dt g (t, u)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, u) : ℝ × (ℝ × ℝ))) ((1, 0) : ℝ × (ℝ × ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  exact hg.hasFDerivAt.comp_hasDerivAt t h1

/-- Values on the line are determined on `O`. -/
theorem jet_congr (hO : IsOpen O) {g g' : ℝ × (ℝ × ℝ) → ℝ} (h : EqOn g g' O) {u : ℝ × ℝ}
    (hu : (t₀, u) ∈ O) (m : ℕ) : jet t₀ g m u = jet t₀ g' m u := by
  unfold jet
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [line_mem hO hu] with t ht
  exact h ht

theorem jet_dt (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O) {u : ℝ × ℝ}
    (hu : (t₀, u) ∈ O) (m : ℕ) : jet t₀ (dt g) m u = jet t₀ g (m + 1) u := by
  unfold jet
  rw [iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [line_mem hO hu] with t ht
  exact ((line_hasDerivAt ((hg.contDiffAt (hO.mem_nhds ht)).differentiableAt
    (by simp))).deriv).symm

theorem jet_eq_iterate (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {u : ℝ × ℝ} (hu : (t₀, u) ∈ O) (m : ℕ) : jet t₀ g m u = (dt^[m] g) (t₀, u) := by
  induction m generalizing g with
  | zero => simp [jet]
  | succ m ih =>
    rw [← jet_dt hO hg hu, ih (smooth_dt hO hg), Function.iterate_succ_apply]

theorem jet_add (hO : IsOpen O) {g h : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (hh : ContDiffOn ℝ ∞ h O) {u : ℝ × ℝ} (hu : (t₀, u) ∈ O) (m : ℕ) :
    jet t₀ (g + h) m u = jet t₀ g m u + jet t₀ h m u := by
  unfold jet
  exact iteratedDeriv_add ((line_contDiffAt hO hg hu).of_le (by simp))
    ((line_contDiffAt hO hh hu).of_le (by simp))

theorem jet_mul (hO : IsOpen O) {g h : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (hh : ContDiffOn ℝ ∞ h O) {u : ℝ × ℝ} (hu : (t₀, u) ∈ O) (m : ℕ) :
    jet t₀ (g * h) m u = ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * jet t₀ g i u * jet t₀ h (m - i) u := by
  unfold jet
  exact iteratedDeriv_mul ((line_contDiffAt hO hg hu).of_le (by simp))
    ((line_contDiffAt hO hh hu).of_le (by simp))

/-- The derivative of `q ↦ Dg(q) w`. -/
theorem fderiv_apply_const {g : ℝ × (ℝ × ℝ) → ℝ} {q : ℝ × (ℝ × ℝ)}
    (hg : DifferentiableAt ℝ (fderiv ℝ g) q) (w z : ℝ × (ℝ × ℝ)) :
    fderiv ℝ (fun q' => fderiv ℝ g q' w) q z = fderiv ℝ (fderiv ℝ g) q z w := by
  rw [fderiv_clm_apply hg (differentiableAt_const w)]
  simp

/-- Symmetry of the mixed second derivative. -/
theorem dt_du (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O) (v : ℝ × ℝ) :
    EqOn (dt (du v g)) (du v (dt g)) O := by
  intro q hq
  have hc := hg.contDiffAt (hO.mem_nhds hq)
  have hd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hs := hc.isSymmSndFDerivAt (by simp)
  show fderiv ℝ (fun q' => fderiv ℝ g q' (0, v)) q (1, 0) =
    fderiv ℝ (fun q' => fderiv ℝ g q' (1, 0)) q (0, v)
  rw [fderiv_apply_const hd, fderiv_apply_const hd]
  exact hs _ _

theorem dt_congr (hO : IsOpen O) {g g' : ℝ × (ℝ × ℝ) → ℝ} (h : EqOn g g' O) :
    EqOn (dt g) (dt g') O := by
  intro q hq
  simp only [dt]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hq) h)]

theorem dt_iterate_du (hO : IsOpen O) {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (v : ℝ × ℝ) (m : ℕ) : EqOn (dt^[m] (du v g)) (du v (dt^[m] g)) O := by
  induction m with
  | zero => intro q _; rfl
  | succ m ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      dt_congr hO ih hq]
    exact dt_du hO (smooth_dt_iterate hO hg m) v hq

/-- Angle derivatives of a function with angle-independent jets have zero jets. -/
theorem jet_du_eq_zero (hO : IsOpen O) (hline : ∀ u, (t₀, u) ∈ O) {g : ℝ × (ℝ × ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g O) {k : ℕ} (hc : ∀ m ≤ k, ∀ u u', jet t₀ g m u = jet t₀ g m u')
    (v : ℝ × ℝ) : ∀ m ≤ k, ∀ u, jet t₀ (du v g) m u = 0 := by
  intro m hm u
  rw [jet_eq_iterate hO (smooth_du hO v hg) (hline u), dt_iterate_du hO hg v m (hline u)]
  have hhs : ContDiffOn ℝ ∞ (dt^[m] g) O := smooth_dt_iterate hO hg m
  have hconst : ∀ u', (dt^[m] g) (t₀, u') = (dt^[m] g) (t₀, u) := fun u' => by
    rw [← jet_eq_iterate hO hg (hline u'), ← jet_eq_iterate hO hg (hline u)]
    exact hc m hm u' u
  have hd : DifferentiableAt ℝ (dt^[m] g) (t₀, u) :=
    (hhs.contDiffAt (hO.mem_nhds (hline u))).differentiableAt (by simp)
  have hpath : HasDerivAt (fun s : ℝ => ((t₀, u + s • v) : ℝ × (ℝ × ℝ)))
      ((0, v) : ℝ × (ℝ × ℝ)) 0 := by
    refine (hasDerivAt_const (0 : ℝ) t₀).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hd' : HasFDerivAt (dt^[m] g) (fderiv ℝ (dt^[m] g) (t₀, u))
      ((t₀, u + (0 : ℝ) • v) : ℝ × (ℝ × ℝ)) := by
    simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (dt^[m] g) (t₀, u + s • v))
      (fderiv ℝ (dt^[m] g) (t₀, u) (0, v)) 0 :=
    hd'.comp_hasDerivAt (0 : ℝ) hpath
  have h2 : HasDerivAt (fun s : ℝ => (dt^[m] g) (t₀, u + s • v)) 0 0 := by
    have : (fun s : ℝ => (dt^[m] g) (t₀, u + s • v)) = fun _ => (dt^[m] g) (t₀, u) := by
      funext s; exact hconst _
    rw [this]
    exact hasDerivAt_const _ _
  simp only [du]
  exact h1.unique h2

/-- **The triangular induction.** -/
theorem leading (hO : IsOpen O) (hline : ∀ u, (t₀, u) ∈ O)
    {α β₁ β₂ : ℝ × (ℝ × ℝ) → ℝ} (hα : ContDiffOn ℝ ∞ α O) (hβ₁ : ContDiffOn ℝ ∞ β₁ O)
    (hβ₂ : ContDiffOn ℝ ∞ β₂ O) (hαc : ∀ m u u', jet t₀ α m u = jet t₀ α m u')
    {a₀ : ℝ} (ha₀ : ∀ u, α (t₀, u) = a₀)
    {g : ℕ → ℝ × (ℝ × ℝ) → ℝ} (hg : ∀ i, ContDiffOn ℝ ∞ (g i) O)
    (hstep : ∀ i, EqOn (g (i + 1))
      (α * dt (g i) + β₁ * du (1, 0) (g i) + β₂ * du (0, 1) (g i)) O)
    {n : ℕ} (hG : ∀ m < n, ∀ u u', jet t₀ (g 0) m u = jet t₀ (g 0) m u') :
    ∀ i ≤ n, ∀ m ≤ n - i, ∀ u u',
      jet t₀ (g i) m u - a₀ ^ i * jet t₀ (g 0) (m + i) u =
        jet t₀ (g i) m u' - a₀ ^ i * jet t₀ (g 0) (m + i) u' := by
  intro i
  induction i with
  | zero => intro _ m _ u u'; simp
  | succ i ih =>
    intro hi m hm u u'
    have IH := ih (by omega)
    -- jets of `g i` of order `< n - i` are independent of the angles
    have hconst : ∀ k ≤ n - i - 1, ∀ u u', jet t₀ (g i) k u = jet t₀ (g i) k u' := by
      intro k hk u u'
      have h1 := IH k (by omega) u u'
      have h2 := hG (k + i) (by omega) u u'
      rw [h2] at h1
      linarith
    have hz₁ := jet_du_eq_zero hO hline (hg i) hconst (1, 0)
    have hz₂ := jet_du_eq_zero hO hline (hg i) hconst (0, 1)
    -- expand one step of the operator at an arbitrary angle
    have expand : ∀ w, jet t₀ (g (i + 1)) m w = ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * jet t₀ α l w * jet t₀ (g i) (m - l + 1) w := by
      intro w
      have hw := hline w
      have sdt := smooth_dt hO (hg i)
      have s₁ := smooth_du hO (1, 0) (hg i)
      have s₂ := smooth_du hO (0, 1) (hg i)
      have sA : ContDiffOn ℝ ∞ (α * dt (g i)) O := hα.mul sdt
      have sB : ContDiffOn ℝ ∞ (β₁ * du (1, 0) (g i)) O := hβ₁.mul s₁
      have sC : ContDiffOn ℝ ∞ (β₂ * du (0, 1) (g i)) O := hβ₂.mul s₂
      have sAB : ContDiffOn ℝ ∞ (α * dt (g i) + β₁ * du (1, 0) (g i)) O := sA.add sB
      rw [jet_congr hO (hstep i) hw, jet_add hO sAB sC hw, jet_add hO sA sB hw,
        jet_mul hO hα sdt hw, jet_mul hO hβ₁ s₁ hw, jet_mul hO hβ₂ s₂ hw]
      have e₁ : ∑ l ∈ Finset.range (m + 1),
          (m.choose l : ℝ) * jet t₀ β₁ l w * jet t₀ (du (1, 0) (g i)) (m - l) w = 0 :=
        Finset.sum_eq_zero fun l hl => by rw [hz₁ (m - l) (by omega) w, mul_zero]
      have e₂ : ∑ l ∈ Finset.range (m + 1),
          (m.choose l : ℝ) * jet t₀ β₂ l w * jet t₀ (du (0, 1) (g i)) (m - l) w = 0 :=
        Finset.sum_eq_zero fun l hl => by rw [hz₂ (m - l) (by omega) w, mul_zero]
      rw [e₁, e₂, add_zero, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [jet_dt hO (hg i) hw]
    rw [expand u, expand u', Finset.sum_range_succ', Finset.sum_range_succ']
    -- the terms with `l ≥ 1` do not depend on the angles
    have hrest : ∀ l ∈ Finset.range m,
        (m.choose (l + 1) : ℝ) * jet t₀ α (l + 1) u * jet t₀ (g i) (m - (l + 1) + 1) u =
        (m.choose (l + 1) : ℝ) * jet t₀ α (l + 1) u' * jet t₀ (g i) (m - (l + 1) + 1) u' := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [hαc (l + 1) u u', hconst (m - (l + 1) + 1) (by omega) u u']
    rw [Finset.sum_congr rfl hrest]
    -- the term with `l = 0`
    have h0 := IH (m + 1) (by omega) u u'
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, jet,
      iteratedDeriv_zero] at h0 ⊢
    rw [ha₀ u, ha₀ u']
    rw [show m + 1 + i = m + (i + 1) by omega] at h0
    linear_combination a₀ * h0

end QS.LabelJet
