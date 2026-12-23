module

public import QS.Lib.RankDiskReconstructJet
public import QS.Lib.RankDiskAxis
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskSources
import QS.Lib.RankDiskFrameJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Jet calculus for the physical links of `RankOneDisk`: the Leibniz rule for `BoozerDisk.jet`.

For `g, h` smooth on an open set containing the center, the Taylor coefficients of `g h` are
the Cauchy products of those of `g` and `h` (`jet_mul`), as for polynomials (`cf_mul`). Hence
the jet polynomial of a product agrees with the product of the jet polynomials through the
truncation degree (`jetPoly_mul`). The `z`-derivative shifts the coefficients (`jet_dv`).
These are the first rules of the jet calculus that turns the pointwise physical equations of a
strength disk into the polynomial pivots of `RankDiskReconstructLinks`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

variable {W : Set (ℝ × ℝ)} {g h : ℝ × ℝ → ℝ}

theorem contDiffAt_slice (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) {u v : ℝ}
    (huv : (u, v) ∈ W) : ContDiffAt ℝ ∞ (fun v => g (u, v)) v :=
  (hg.contDiffAt (hW.mem_nhds huv)).comp v
    (by fun_prop : ContDiffAt ℝ ∞ (fun v : ℝ => ((u, v) : ℝ × ℝ)) v)

theorem slice_isOpen (hW : IsOpen W) : IsOpen {u : ℝ | (u, (0 : ℝ)) ∈ W} :=
  hW.preimage (by fun_prop)

/-- The partial jet `u ↦ ∂ᵥᵇ g (u, 0)` is smooth near the center. -/
theorem contDiffAt_partial (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (b : ℕ) : ContDiffAt ℝ ∞ (fun u => iteratedDeriv b (fun v => g (u, v)) 0) 0 := by
  have hS := slice_isOpen hW
  have hev : (fun u => iteratedDeriv b (fun v => g (u, v)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u => partialIter g b (u, 0) := by
    filter_upwards [hS.mem_nhds h0] with u hu
    exact iteratedDeriv_eq_partialIter hW hg u b 0 hu
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have h1 : ContDiffAt ℝ ∞ (partialIter g b) ((0 : ℝ), (0 : ℝ)) :=
    (partialIter_contDiffOn hW hg b).contDiffAt (hW.mem_nhds h0)
  exact h1.comp (f := fun u : ℝ => ((u, 0) : ℝ × ℝ)) (0 : ℝ) (by fun_prop)

/-- The Leibniz rule in the second variable, at every point of the slice. -/
theorem iteratedDeriv_slice_mul (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hh : ContDiffOn ℝ ∞ h W) {u : ℝ} (hu : (u, (0 : ℝ)) ∈ W) (j : ℕ) :
    iteratedDeriv j (fun v => g (u, v) * h (u, v)) 0 = ∑ b ∈ Finset.range (j + 1),
      (j.choose b : ℝ) * (iteratedDeriv b (fun v => g (u, v)) 0 *
        iteratedDeriv (j - b) (fun v => h (u, v)) 0) := by
  rw [iteratedDeriv_fun_mul ((contDiffAt_slice hW hg hu).of_le (by exact_mod_cast le_top))
    ((contDiffAt_slice hW hh hu).of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The Leibniz rule for the Taylor coefficients at the center. -/
theorem jet_mul (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W) (hg : ContDiffOn ℝ ∞ g W)
    (hh : ContDiffOn ℝ ∞ h W) (i j : ℕ) :
    BoozerDisk.jet (fun z => g z * h z) i j = ∑ a ∈ Finset.range (i + 1),
      ∑ b ∈ Finset.range (j + 1), BoozerDisk.jet g a b * BoozerDisk.jet h (i - a) (j - b) := by
  have hS := slice_isOpen hW
  set φ : ℕ → ℝ → ℝ := fun b u => iteratedDeriv b (fun v => g (u, v)) 0 with hφ
  set ψ : ℕ → ℝ → ℝ := fun b u => iteratedDeriv b (fun v => h (u, v)) 0 with hψ
  have hφs : ∀ b, ContDiffAt ℝ ∞ (φ b) 0 := fun b => contDiffAt_partial hW hg h0 b
  have hψs : ∀ b, ContDiffAt ℝ ∞ (ψ b) 0 := fun b => contDiffAt_partial hW hh h0 b
  have hev : (fun u => iteratedDeriv j (fun v => g (u, v) * h (u, v)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u => ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) * (φ b u * ψ (j - b) u) := by
    filter_upwards [hS.mem_nhds h0] with u hu
    exact iteratedDeriv_slice_mul hW hg hh hu j
  have hmul : ∀ b, iteratedDeriv i (fun u => φ b u * ψ (j - b) u) 0 =
      ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) *
        (iteratedDeriv a (φ b) 0 * iteratedDeriv (i - a) (ψ (j - b)) 0) := by
    intro b
    rw [iteratedDeriv_fun_mul ((hφs b).of_le (by exact_mod_cast le_top))
      ((hψs (j - b)).of_le (by exact_mod_cast le_top))]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hsum : iteratedDeriv i (fun u => ∑ b ∈ Finset.range (j + 1),
      (j.choose b : ℝ) * (φ b u * ψ (j - b) u)) 0 = ∑ b ∈ Finset.range (j + 1),
        (j.choose b : ℝ) * iteratedDeriv i (fun u => φ b u * ψ (j - b) u) 0 := by
    rw [iteratedDeriv_fun_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [iteratedDeriv_const_mul_field]
    · intro b _
      exact (contDiffAt_const.mul ((hφs b).mul (hψs (j - b)))).of_le
        (by exact_mod_cast le_top)
  unfold BoozerDisk.jet
  simp only
  rw [hev.iteratedDeriv_eq, hsum]
  simp_rw [hmul]
  rw [Finset.sum_div]
  simp_rw [Finset.mul_sum, Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [hφ, hψ]
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hi := Nat.choose_mul_factorial_mul_factorial ha'
  have hj := Nat.choose_mul_factorial_mul_factorial hb'
  have hi' : ((i.choose a : ℕ) : ℝ) * (a.factorial : ℝ) * ((i - a).factorial : ℝ) =
      (i.factorial : ℝ) := by exact_mod_cast hi
  have hj' : ((j.choose b : ℕ) : ℝ) * (b.factorial : ℝ) * ((j - b).factorial : ℝ) =
      (j.factorial : ℝ) := by exact_mod_cast hj
  have f1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have f2 : (b.factorial : ℝ) ≠ 0 := by positivity
  have f3 : ((i - a).factorial : ℝ) ≠ 0 := by positivity
  have f4 : ((j - b).factorial : ℝ) ≠ 0 := by positivity
  have c1 : ((i.choose a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha').ne'
  have c2 : ((j.choose b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hb').ne'
  rw [← hi', ← hj']
  field_simp

/-- The `z`-derivative shifts the Taylor coefficients. -/
theorem jet_dv (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W) (hg : ContDiffOn ℝ ∞ g W)
    (i j : ℕ) :
    BoozerDisk.jet (fun z => fderiv ℝ g z (0, 1)) i j =
      ((j : ℝ) + 1) * BoozerDisk.jet g i (j + 1) := by
  have hS := slice_isOpen hW
  have hev : (fun u => iteratedDeriv j (fun v => fderiv ℝ g (u, v) (0, 1)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u => iteratedDeriv (j + 1) (fun v => g (u, v)) 0 := by
    filter_upwards [hS.mem_nhds h0] with u hu
    have hV : IsOpen {v : ℝ | (u, v) ∈ W} := hW.preimage (by fun_prop)
    have hin : (fun v => fderiv ℝ g (u, v) (0, 1)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun v => g (u, v)) := by
      filter_upwards [hV.mem_nhds hu] with v hv
      have hd : HasFDerivAt g (fderiv ℝ g (u, v)) (u, v) :=
        ((hg.differentiableOn (by simp) _ hv).differentiableAt (hW.mem_nhds hv)).hasFDerivAt
      exact (Frame.hasDerivAt_line_snd hd).deriv.symm
    rw [hin.iteratedDeriv_eq, iteratedDeriv_succ']
  unfold BoozerDisk.jet
  simp only
  rw [hev.iteratedDeriv_eq, Nat.factorial_succ]
  have f1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have f2 : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The `x`-derivative commutes with the iterated `z`-derivatives (symmetry of second
derivatives). -/
theorem partialIter_du (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) :
    ∀ k : ℕ, ∀ z ∈ W,
      partialIter (fun q => fderiv ℝ g q (1, 0)) k z = fderiv ℝ (partialIter g k) z (1, 0)
  | 0, _, _ => rfl
  | k + 1, z, hz => by
    show fderiv ℝ (partialIter (fun q => fderiv ℝ g q (1, 0)) k) z (0, 1) =
      fderiv ℝ (fun q => fderiv ℝ (partialIter g k) q (0, 1)) z (1, 0)
    have hev : partialIter (fun q => fderiv ℝ g q (1, 0)) k =ᶠ[𝓝 z]
        fun q => fderiv ℝ (partialIter g k) q (1, 0) := by
      filter_upwards [hW.mem_nhds hz] with q hq
      exact partialIter_du hW hg k q hq
    rw [hev.fderiv_eq]
    have hP := partialIter_contDiffOn hW hg k
    have hPa : ContDiffAt ℝ ∞ (partialIter g k) z := hP.contDiffAt (hW.mem_nhds hz)
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ (partialIter g k)) W := hP.fderiv_of_isOpen hW (by simp)
    have hDa : DifferentiableAt ℝ (fderiv ℝ (partialIter g k)) z :=
      (hD.differentiableOn (by simp) z hz).differentiableAt (hW.mem_nhds hz)
    rw [fderiv_clm_apply hDa (differentiableAt_const _),
      fderiv_clm_apply hDa (differentiableAt_const _)]
    simp
    exact (hPa.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) _ _

/-- The `x`-derivative shifts the Taylor coefficients. -/
theorem jet_du (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W) (hg : ContDiffOn ℝ ∞ g W)
    (i j : ℕ) :
    BoozerDisk.jet (fun z => fderiv ℝ g z (1, 0)) i j =
      ((i : ℝ) + 1) * BoozerDisk.jet g (i + 1) j := by
  have hS := slice_isOpen hW
  have hgu : ContDiffOn ℝ ∞ (fun q => fderiv ℝ g q (1, 0)) W :=
    (hg.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hev : (fun u => iteratedDeriv j (fun v => fderiv ℝ g (u, v) (1, 0)) 0) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun u => iteratedDeriv j (fun v => g (u, v)) 0) := by
    filter_upwards [hS.mem_nhds h0] with u hu
    have e1 := iteratedDeriv_eq_partialIter hW hgu u j 0 hu
    rw [e1, partialIter_du hW hg j _ hu]
    have hev2 : (fun u => iteratedDeriv j (fun v => g (u, v)) 0) =ᶠ[𝓝 u]
        fun u => partialIter g j (u, 0) := by
      filter_upwards [hS.mem_nhds hu] with w hw
      exact iteratedDeriv_eq_partialIter hW hg w j 0 hw
    rw [hev2.deriv_eq]
    have hd : HasFDerivAt (partialIter g j) (fderiv ℝ (partialIter g j) (u, 0)) (u, 0) :=
      (((partialIter_contDiffOn hW hg j).differentiableOn (by simp) _ hu).differentiableAt
        (hW.mem_nhds hu)).hasFDerivAt
    exact (Frame.hasDerivAt_line_fst hd).deriv.symm
  unfold BoozerDisk.jet
  simp only
  rw [hev.iteratedDeriv_eq, ← iteratedDeriv_succ', Nat.factorial_succ]
  have f1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have f2 : (j.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The coefficients of a product of binary polynomials (Cauchy product). -/
theorem cf_mul (P Q : Poly) (i j : ℕ) : coeff (P * Q) i j = ∑ a ∈ Finset.range (i + 1),
    ∑ b ∈ Finset.range (j + 1), coeff P a b * coeff Q (i - a) (j - b) := by
  classical
  rw [coeff, MvPolynomial.coeff_mul, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x.1 0, x.1 1))
    (fun p => (Finsupp.single 0 p.1 + Finsupp.single 1 p.2,
      Finsupp.single 0 (i - p.1) + Finsupp.single 1 (j - p.2))) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hx
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hx
    simp at h0 h1
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_antidiagonal]
    ext a
    fin_cases a <;> simp <;> omega
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hx
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hx
    simp at h0 h1
    ext a <;> fin_cases a <;> simp <;> omega
  · intro p _
    simp
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hx
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hx
    simp at h0 h1
    simp only [coeff]
    congr 2
    · exact finsupp_fin2 x.1
    · ext a
      fin_cases a <;> simp <;> omega

/-- The jet polynomial of a product is the product of the jet polynomials through the truncation
degree. -/
theorem jetPoly_mul {F G : ℝ × ℝ × ℝ → ℝ} {Wl : ℝ → Set (ℝ × ℝ)} (hW : ∀ l, IsOpen (Wl l))
    (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l) (hF : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l))
    (hG : ∀ l, ContDiffOn ℝ ∞ (fun z => G (l, z)) (Wl l)) (N : ℕ) :
    HighOrder (N + 1) (jetPoly (fun x => F x * G x) N - jetPoly F N * jetPoly G N) :=
  highOrder_of_cf fun i j hij => by
    rw [cf_sub, cf_mul, cf_jetPoly_of_le _ (by omega)]
    funext l
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply]
    rw [jet_mul (hW l) (h0 l) (hF l) (hG l) i j, sub_eq_zero]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb' : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [cf_jetPoly_of_le _ (by omega), cf_jetPoly_of_le _ (by omega)]

end

end QS.RankDisk
