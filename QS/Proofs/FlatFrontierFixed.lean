module

public import QS.Statements.IsodynamicJoinGeometry
public import QS.Statements.IsodynamicJoinShear
public import QS.Statements.FlatFrontierEstimates
public import QS.Proofs.FlatFrontierSum
public import QS.Proofs.ZeroJoinMeridianModes
public import QS.Proofs.FlatFrontierFixedRegular
import QS.Proofs.FlatFrontierFixedAzimuth
import QS.Proofs.FlatFrontierFixedIntegrate
import QS.Proofs.FlatFrontierFixedFlat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Each fixed nonzero mode of the departure is `O(τ^M F_τ^{3/2})` on the slab `D_τ`, for every
`M`.

**Objects.** The frame and coefficients of the reference field are those of `Meridian`
(ZeroJoinMeridian) with flux `ψ̄ = d.mean` and pairing profile `A` (`merid`). The fields of one
mode, as functions on `E3`:
* `ampField d 0 = y`, `1 = d`, `2 = e = P d`, `3 = P e`, `4 = σ_a` (the five of `Y₀`);
* `uField d = u`, so that `v = a T + d N_⊥ + u R` and `a = y - L u`.
`chartMode d g n (ψ, m, φ)` is the `n`-th azimuthal mode of `g` at the chart point
`χ(ψ, m, φ)`. The transverse derivative `X` is `∂_ψ` at fixed `(m, φ)` (`Valid.flow`).

We can work with `σ_a` itself because displaced evaluation gives `σ_a ∘ G - σ_a ∈ 𝔔`, so the
two differ, with their `X`-derivatives, by `O(F_ξ^{2-γ})` on the slab `D_ξ`, which is the size
of `E_ξ`. The estimate `BodyEstimate` holds for one exactly when it holds for the other, with
another constant.

**Argument**
1. `body` gives the estimate at every level by periodic transport at fixed frequency and a
   three-point inverse for large slope.
2. The six fields belong to 𝔏. Thus the amplitudes are flat at the join and differentiable in `ψ`
   (`FlatFixedFlat.amp_flat`, `amp_diff`).
3. The final integration (`FlatFixed.flat_integration`) gives `Y₀(ξ) ≤ D ξ^{M₁}` with
   `D = C F_τ^{3/2}`. Then `BodyEstimate` gives `|u| ≤ C ξ^{M₁ - 1} F_τ^{3/2}`;
4. The Cartesian modes are bounded combinations of the `y, d, u` modes
   (`Meridian.Regular.mode_bound`, ZeroJoinMeridianModes, on the regular collar of
   `FlatFrontierFixedRegular`).

`fixedMode_of` is steps 3 and 4. `fixedModes` applies this to `body`.

**Proof of the estimate.** The following short module names have prefix
`FlatFrontierFixed`. Write M for the meridian parameter derivative.
* `Derive` builds `System` and `Sharp` from the projected rows and the pressure
  equation. `Circuit` and `Advance` give a periodic inverse losing at most one
  power of ψ, even for resonant frequencies. `System.xs` then estimates Xσ by
  differentiating the tangential y equation on active levels. These bounds
  work for every fixed n ≠ 0 regardless of the component slope.
* It remains to estimate Mσ and M²σ for `System.finish`. With K the original
  budget divided by ψ and b the slope norm, this is immediate on b²ψ ≤ 1.
  On b²ψ ≥ 1 use the allowance b²(K + b|σ|) of `Size`. `Constraint` commutes
  M with X² on y. `Differentiate` bounds two more angular derivatives, and
  `Principal` gives the same allowance for t (X²σ + c² M²σ), where M²σ = t σ
  and c = −ℓ/scaleT. This fixed row is independent of the system for the high modes.
* `Profile` divides by μ⁴. `Matrix` transfers to one point by the phase estimate and identifies
  the two limiting matrices as diagonal multiples of the three samples of
  `Rank`. The inverse stays bounded near the ends by `Stable`. Thus b⁴ |σ|
  is bounded by the allowance times a constant. `Large` absorbs the b³ |σ|
  term and `Level` combines all slopes with the inactive case. -/

@[expose] public section

namespace QS.FlatFixed

open Set

/-- Estimate for one mode `n ≠ 0`: for `γ ∈ (0, 1/2)` there are `C` and
`ε'` such that at every level `ξ ∈ (0, ε']`, if all five amplitudes `y, d, e, Pe, σ` of the level
are bounded by `A` (the role of `Y₀(ξ)`), then `u` and the transverse derivatives
`Xy, Xd, Xe, X(Pe), Xσ` are bounded by `C ξ⁻¹ (A + F_ξ^{2-γ})` (the role of
`C_n ξ⁻¹ (Y₀(ξ) + E_ξ)`). -/
def BodyEstimate (d : FlatCollar) (n : ℤ) : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧ ∃ ε' ∈ Ioc 0 d.ε, ∀ ξ ∈ Ioc 0 ε', ∀ A : ℝ,
    (∀ m φ : ℝ, ∀ k : Fin 5, ‖chartMode d (ampField d k) n (ξ, m, φ)‖ ≤ A) →
    ∀ m φ : ℝ,
      ‖chartMode d (uField d) n (ξ, m, φ)‖ ≤ C * ξ⁻¹ * (A + d.F ξ ^ (2 - γ)) ∧
      ∀ k : Fin 5, ‖deriv (fun r => chartMode d (ampField d k) n (r, m, φ)) ξ‖ ≤
        C * ξ⁻¹ * (A + d.F ξ ^ (2 - γ))

/-- **Estimate at a single level.** `IsodynamicJoinShear` controls the periodic inverses for Pu
and Ph at every level. At large slope use the three-point inverse on the twice differentiated
fixed constraint (FixedPrincipal and FixedLarge). -/
theorem body (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (d : FlatCollar) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (n : ℤ) (hn : n ≠ 0) :
    BodyEstimate d n := by
  intro δ hδ
  obtain ⟨C,hC,H⟩ := common_bound (datum_estimates hJ1 hJ2 hC hv hjet hn hδ)
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp H
  refine ⟨C,hC,min b (d.ε/2),⟨lt_min hb (half_pos hv.width),
    (min_le_right _ _).trans (half_le_self hv.width.le)⟩,?_⟩
  intro ψ hψ A ha m φ
  have he : ψ < d.ε :=
    (hψ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hv.width)
  have hi : ψ ∈ Ioo (-d.ε) d.ε := ⟨(neg_neg_of_pos hv.width).trans hψ.1,he⟩
  have hd := budget_of_chart (δ := δ) hv ⟨hψ.1,he.le⟩ ha
  have ht := h (show ψ ∈ Ioc 0 b from ⟨hψ.1,hψ.2.trans (min_le_left _ _)⟩) _ hd m
  rw [chart_norm hv _ _ (Ioo_subset_Icc_self hi)]
  refine ⟨ht none,fun i => ?_⟩
  rw [chart_X_norm hv _ _ hi]
  exact ht (some i)

section Assembly

variable {d : FlatCollar}

private theorem F_nonneg (hv : d.Valid) {τ : ℝ} (hτ : τ ∈ Ioc 0 d.ε) : 0 ≤ d.F τ := by
  obtain ⟨y, -, hy⟩ := (hv.maximum τ hτ).1
  rw [← hy]; exact norm_nonneg _

private theorem F_mono (hv : d.Valid) {τ τ' : ℝ} (hτ : τ ∈ Ioc 0 d.ε) (hτ' : τ' ∈ Ioc 0 d.ε)
    (h : τ ≤ τ') : d.F τ ≤ d.F τ' := by
  obtain ⟨y, hy, hyF⟩ := (hv.maximum τ hτ).1
  rw [← hyF]
  refine (hv.maximum τ' hτ').2 ⟨y, ?_, rfl⟩
  obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hy
  exact ⟨u, ⟨⟨hu.1, hu.2.trans h⟩, Set.mem_univ _⟩, rfl⟩

/-- `F_t^{7/4} ≤ C^{1/4} F_τ^{3/2} t^M` from `F_t ≤ C t^{4M}` and `F_t ≤ F_τ`. -/
private theorem error_le {Ft Fτ C t : ℝ} {M : ℕ} (hF : 0 ≤ Ft) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (h1 : Ft ≤ C * t ^ (4 * M)) (h2 : Ft ≤ Fτ) :
    Ft ^ (2 - (1 / 4 : ℝ)) ≤ C ^ (1 / 4 : ℝ) * Fτ ^ ((3 : ℝ) / 2) * t ^ M := by
  have hsplit : Ft ^ (2 - (1 / 4 : ℝ)) = Ft ^ ((3 : ℝ) / 2) * Ft ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add' hF (by norm_num)]; norm_num
  have ha : Ft ^ ((3 : ℝ) / 2) ≤ Fτ ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hF h2 (by norm_num)
  have hb : Ft ^ (1 / 4 : ℝ) ≤ C ^ (1 / 4 : ℝ) * t ^ M := by
    have := Real.rpow_le_rpow hF h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine this.trans (le_of_eq ?_)
    rw [Real.mul_rpow hC (pow_nonneg ht _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    push_cast
    rw [show (4 * (M : ℝ)) * (1 / 4) = M by ring, Real.rpow_natCast]
  rw [hsplit]
  calc Ft ^ ((3 : ℝ) / 2) * Ft ^ (1 / 4 : ℝ)
      ≤ Fτ ^ ((3 : ℝ) / 2) * (C ^ (1 / 4 : ℝ) * t ^ M) :=
        mul_le_mul ha hb (Real.rpow_nonneg hF _) (Real.rpow_nonneg (hF.trans h2) _)
    _ = _ := by ring

/-- **Final integration and the Cartesian modes.** `BodyEstimate`, flatness and differentiability of
the amplitudes, rapid decay of the slab maxima, and the frame bound give the
bound `C τ^M F_τ^{3/2}` of `FixedModes` for one mode. -/
theorem fixedMode_of (hv : d.Valid)
    (hC1 : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    (hlink : ∃ τ₀ ∈ Ioc 0 d.ε, ∃ L : ℝ, ∀ x ∈ d.slab τ₀, ∀ (i : Fin 3) (n : ℤ) (a : ℝ),
      ‖(merid d).mode ((merid d).y d.departure) x n‖ ≤ a →
      ‖(merid d).mode ((merid d).d d.departure) x n‖ ≤ a →
      ‖(merid d).mode ((merid d).u d.departure) x n‖ ≤ a →
        ‖azimuthalMode d.o d.e d.departure x i n‖ ≤ L * a)
    {n : ℤ} (hbody : BodyEstimate d n) (hflat : AmpFlat d n) (hdiff : AmpDiff d n) (M : ℕ) :
    ∃ C : ℝ, ∃ τₙ ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 τₙ, ∀ x ∈ d.slab τ,
      ∀ i : Fin 3, ‖azimuthalMode d.o d.e d.departure x i n‖ ≤
        C * τ ^ M * d.F τ ^ ((3 : ℝ) / 2) := by
  obtain ⟨Cb, hCb, εb, hεb, hB⟩ := hbody (1 / 4) ⟨by norm_num, by norm_num⟩
  set M₁ : ℕ := M + 1 + ⌈2 * Cb⌉₊ with hM₁
  obtain ⟨K, εf, hεf, hF⟩ := hflat M₁
  obtain ⟨εd, hεd, hD⟩ := hdiff
  obtain ⟨C₁, hC₁, hC1'⟩ := hC1 (4 * M₁)
  obtain ⟨τ₀, hτ₀, L, hL⟩ := hlink
  set D₀ : ℝ := C₁ ^ (1 / 4 : ℝ) with hD₀
  have hD₀0 : 0 ≤ D₀ := Real.rpow_nonneg hC₁.le _
  set τₙ : ℝ := min (min (min εb εf) (min εd τ₀)) 1 with hτₙ
  have hτₙ0 : 0 < τₙ :=
    lt_min (lt_min (lt_min hεb.1 hεf.1) (lt_min hεd.1 hτ₀.1)) one_pos
  have hτb : τₙ ≤ εb := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτf : τₙ ≤ εf := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτd : τₙ ≤ εd := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ0 : τₙ ≤ τ₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ1 : τₙ ≤ 1 := min_le_right _ _
  have hτε : τₙ ≤ d.ε := hτ0.trans hτ₀.2
  refine ⟨|L| * D₀ * (1 + 2 * Cb), τₙ, ⟨hτₙ0, hτε⟩, ?_⟩
  intro τ hτ x hx i
  have hτε' : τ ∈ Ioc 0 d.ε := ⟨hτ.1, hτ.2.trans hτε⟩
  set D : ℝ := D₀ * d.F τ ^ ((3 : ℝ) / 2) with hDdef
  have hFτ : 0 ≤ d.F τ := F_nonneg hv hτε'
  have hD0 : 0 ≤ D := mul_nonneg hD₀0 (Real.rpow_nonneg hFτ _)
  -- the error term at a level `t ≤ τ`
  have herr : ∀ t ∈ Ioc 0 τ, d.F t ^ (2 - (1 / 4 : ℝ)) ≤ D * t ^ M₁ := by
    intro t ht
    have htε : t ∈ Ioc 0 d.ε := ⟨ht.1, ht.2.trans hτε'.2⟩
    have := error_le (M := M₁) (F_nonneg hv htε) hC₁.le ht.1.le (hC1' t htε)
      (F_mono hv htε hτε' ht.2)
    simpa only [hDdef, mul_assoc, mul_comm, mul_left_comm] using this
  -- the family of amplitudes
  let f : Fin 5 × ℝ × ℝ → ℝ → ℂ := fun j r => chartMode d (ampField d j.1) n (r, j.2.1, j.2.2)
  have hM1 : 1 ≤ M₁ := by omega
  have hCM : 2 * Cb ≤ M₁ := by
    have := Nat.le_ceil (2 * Cb)
    have h' : ((⌈2 * Cb⌉₊ : ℕ) : ℝ) ≤ M₁ := by exact_mod_cast (by omega : ⌈2 * Cb⌉₊ ≤ M₁)
    linarith
  have hfl : ∀ j, ∀ t ∈ Icc 0 τ, ‖f j t‖ ≤ K * t ^ M₁ := fun j t ht =>
    (hF t ⟨ht.1, ht.2.trans (hτ.2.trans hτf)⟩ j.2.1 j.2.2).2 j.1
  have hdf : ∀ j, ∀ t ∈ Ioc 0 τ, DifferentiableAt ℝ (f j) t := fun j t ht =>
    hD j.1 j.2.1 j.2.2 t ⟨ht.1, ht.2.trans (hτ.2.trans hτd)⟩
  have hbd : ∀ t ∈ Ioc 0 τ, ∀ A : ℝ, (∀ j, ‖f j t‖ ≤ A) →
      ∀ j, ‖deriv (f j) t‖ ≤ Cb * t⁻¹ * (A + D * t ^ M₁) := by
    intro t ht A hA j
    have htb : t ∈ Ioc 0 εb := ⟨ht.1, ht.2.trans (hτ.2.trans hτb)⟩
    have h := (hB t htb A (fun m φ k => hA (k, m, φ)) j.2.1 j.2.2).2 j.1
    refine h.trans ?_
    have hinv : 0 ≤ Cb * t⁻¹ := mul_nonneg hCb.le (inv_nonneg.2 ht.1.le)
    exact mul_le_mul_of_nonneg_left (by linarith [herr t ht]) hinv
  have hY := flat_integration hM1 hCM hCb.le hD0 hfl hdf hbd
  -- the bound on `u`
  have hu : ∀ t ∈ Icc 0 τ, ∀ m φ : ℝ,
      ‖chartMode d (uField d) n (t, m, φ)‖ ≤ 2 * Cb * D * t ^ (M₁ - 1) := by
    intro t ht m φ
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0
      have := (hF 0 ⟨le_rfl, hεf.1.le⟩ m φ).1
      rw [zero_pow (by omega : M₁ ≠ 0), mul_zero] at this
      exact this.trans (by positivity)
    · have htI : t ∈ Ioc 0 τ := ⟨hpos, ht.2⟩
      have htb : t ∈ Ioc 0 εb := ⟨hpos, ht.2.trans (hτ.2.trans hτb)⟩
      have h := (hB t htb (D * t ^ M₁) (fun m' φ' k => hY (k, m', φ') t ht) m φ).1
      refine h.trans ?_
      have hpow : t⁻¹ * t ^ M₁ = t ^ (M₁ - 1) := by
        have : t ^ M₁ = t * t ^ (M₁ - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      calc Cb * t⁻¹ * (D * t ^ M₁ + d.F t ^ (2 - 1 / 4 : ℝ))
          ≤ Cb * t⁻¹ * (D * t ^ M₁ + D * t ^ M₁) :=
            mul_le_mul_of_nonneg_left (by linarith [herr t htI])
              (mul_nonneg hCb.le (inv_nonneg.2 hpos.le))
        _ = 2 * Cb * D * (t⁻¹ * t ^ M₁) := by ring
        _ = 2 * Cb * D * t ^ (M₁ - 1) := by rw [hpow]
  -- the Cartesian mode at `x = χ(t, m, φ)`
  obtain ⟨⟨t, m, φ⟩, ⟨ht, -⟩, rfl⟩ := hx
  have ht1 : t ≤ 1 := ht.2.trans (hτ.2.trans hτ1)
  have hpowM : t ^ (M₁ - 1) ≤ τ ^ M := by
    calc t ^ (M₁ - 1) ≤ t ^ M := pow_le_pow_of_le_one ht.1 ht1 (by omega)
      _ ≤ τ ^ M := pow_le_pow_left₀ ht.1 ht.2 M
  have hpow1 : t ^ M₁ ≤ t ^ (M₁ - 1) := pow_le_pow_of_le_one ht.1 ht1 (by omega)
  set a : ℝ := D * (1 + 2 * Cb) * t ^ (M₁ - 1) with ha
  have hextra : 0 ≤ 2 * Cb * D * t ^ (M₁ - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCb.le) hD0) (pow_nonneg ht.1 _)
  have ha' : a = D * t ^ (M₁ - 1) + 2 * Cb * D * t ^ (M₁ - 1) := by rw [ha]; ring
  have hy : ‖(merid d).mode ((merid d).y d.departure) (d.χ (t, m, φ)) n‖ ≤ a := by
    have := hY (0, m, φ) t ht
    refine this.trans ?_
    have : D * t ^ M₁ ≤ D * t ^ (M₁ - 1) := mul_le_mul_of_nonneg_left hpow1 hD0
    rw [ha']; linarith
  have hd' : ‖(merid d).mode ((merid d).d d.departure) (d.χ (t, m, φ)) n‖ ≤ a := by
    have := hY (1, m, φ) t ht
    refine this.trans ?_
    have : D * t ^ M₁ ≤ D * t ^ (M₁ - 1) := mul_le_mul_of_nonneg_left hpow1 hD0
    rw [ha']; linarith
  have hu' : ‖(merid d).mode ((merid d).u d.departure) (d.χ (t, m, φ)) n‖ ≤ a := by
    have := hu t ht m φ
    refine this.trans ?_
    have : 0 ≤ D * t ^ (M₁ - 1) := mul_nonneg hD0 (pow_nonneg ht.1 _)
    rw [ha']; linarith
  have hx0 : d.χ (t, m, φ) ∈ d.slab τ₀ :=
    ⟨(t, m, φ), ⟨⟨ht.1, ht.2.trans (hτ.2.trans hτ0)⟩, Set.mem_univ _⟩, rfl⟩
  have hmain := hL _ hx0 i n a hy hd' hu'
  have ha0 : 0 ≤ a := by
    have : 0 ≤ D * t ^ (M₁ - 1) := mul_nonneg hD0 (pow_nonneg ht.1 _)
    rw [ha']; linarith
  calc ‖azimuthalMode d.o d.e d.departure (d.χ (t, m, φ)) i n‖ ≤ L * a := hmain
    _ ≤ |L| * a := mul_le_mul_of_nonneg_right (le_abs_self L) ha0
    _ = |L| * D₀ * (1 + 2 * Cb) * t ^ (M₁ - 1) * d.F τ ^ ((3 : ℝ) / 2) := by
        simp only [ha, hDdef]; ring
    _ ≤ |L| * D₀ * (1 + 2 * Cb) * τ ^ M * d.F τ ^ ((3 : ℝ) / 2) := by
        have : 0 ≤ |L| * D₀ * (1 + 2 * Cb) :=
          mul_nonneg (mul_nonneg (abs_nonneg L) hD₀0) (by linarith)
        gcongr

end Assembly

/-- The fixed mode estimate from `body`, the flat and differentiable amplitudes
(`FlatFixedFlat.amp_flat`, `amp_diff`), rapid decay of the slab maxima and the Cartesian frame
bound (`FlatFixedRegular.mode_link`). -/
theorem fixedModes (hJ1 : IsodynamicJoinGeometry) (hJ2 : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (d : FlatCollar) (hv : d.Valid)
    (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) : d.FixedModes := by
  intro n hn M
  obtain ⟨hC1, -⟩ := hC d hv hjet
  exact fixedMode_of hv hC1 (FlatFixedRegular.mode_link hv)
    (body hJ1 hJ2 hC d hv hjet n hn) (FlatFixedFlat.amp_flat hC hv hjet n)
    (FlatFixedFlat.amp_diff hC hv hjet hn) M

end QS.FlatFixed

end
