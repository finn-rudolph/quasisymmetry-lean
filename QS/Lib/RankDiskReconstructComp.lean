module

public import QS.Lib.RankDiskReconstructCalculus
public import QS.Lib.RankDiskReconstructShear
public import QS.Lib.RankDiskReconstructInduction
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskSources
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Jets of a composition `f ∘ h` with `f` smooth on `[0, δ)` (one-sided at `0`).

If `h` is smooth on open sets `W l` containing the center, maps them into `[0, δ)` and
vanishes at the center, then through every degree `N` the jets of `f ∘ h` are those of
`Σ_{k ≤ N} f⁽ᵏ⁾(0)/k! hᵏ` with the one-sided derivatives `f⁽ᵏ⁾ = slopeᵏ f` (`jetPoly_comp`).

The proof is an induction on `N` over all such `f` at once: the constant terms agree, and the two
partial derivatives of both sides agree through degree `N` (`highOrder_succ_of_d`). For `f ∘ h`
these are `slope f (h) · ∂h` (chain rule within `[0, δ)`, `fderiv_comp_slope`) and the induction
hypothesis for `slope f`; for the polynomial side, the Leibniz rule (`du_compSum`). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

/-! ### One-sided slopes -/

theorem slope_eq_derivWithin {f : ℝ → ℝ} {δ t : ℝ} (ht : t ∈ Set.Ico 0 δ) :
    BoozerDisk.slope f t = derivWithin f (Set.Ico 0 δ) t := by
  show derivWithin f (Set.Ici 0) t = derivWithin f (Set.Ico 0 δ) t
  rw [← Set.Ici_inter_Iio, derivWithin_inter (Iio_mem_nhds ht.2)]

theorem slope_smooth {f : ℝ → ℝ} {δ : ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 δ)) :
    ContDiffOn ℝ ∞ (BoozerDisk.slope f) (Set.Ico 0 δ) :=
  (hf.derivWithin (uniqueDiffOn_Ico 0 δ) (m := ∞) (by simp)).congr fun _ ht =>
    slope_eq_derivWithin ht

theorem slope_slope (f : ℝ → ℝ) :
    BoozerDisk.slope (BoozerDisk.slope f) 0 = iteratedDerivWithin 2 f (Set.Ici 0) 0 := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rfl

theorem hasDerivWithinAt_slope {f : ℝ → ℝ} {δ t : ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 δ))
    (ht : t ∈ Set.Ico 0 δ) : HasDerivWithinAt f (BoozerDisk.slope f t) (Set.Ico 0 δ) t := by
  rw [slope_eq_derivWithin ht]
  exact (hf.differentiableOn (by simp) t ht).hasDerivWithinAt

/-- The chain rule through a function smooth on `[0, δ)`. -/
theorem fderiv_comp_slope {f : ℝ → ℝ} {δ : ℝ} {W : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 δ)) (hW : IsOpen W) (hh : ContDiffOn ℝ ∞ h W)
    (hmap : ∀ z ∈ W, h z ∈ Set.Ico 0 δ) {z : ℝ × ℝ} (hz : z ∈ W) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => f (h z)) z v = BoozerDisk.slope f (h z) * fderiv ℝ h z v := by
  have hhd : HasFDerivWithinAt h (fderiv ℝ h z) W z :=
    ((hh.differentiableOn (by simp) z hz).differentiableAt (hW.mem_nhds hz)).hasFDerivAt
      |>.hasFDerivWithinAt
  have hfd := (hasDerivWithinAt_slope hf (hmap z hz)).hasFDerivWithinAt
  have hc := (hfd.comp z hhd fun w hw => hmap w hw).hasFDerivAt (hW.mem_nhds hz)
  rw [show (fun z => f (h z)) = f ∘ h from rfl, hc.fderiv]
  simp [mul_comm]

/-! ### Polynomial side -/

/-- The Taylor coefficient `f⁽ᵏ⁾(0)/k!` with one-sided derivatives. -/
def coefK (f : ℝ → ℝ) (k : ℕ) : ℝ := (BoozerDisk.slope)^[k] f 0 / (k.factorial : ℝ)

/-- `Σ_{k ≤ N} f⁽ᵏ⁾(0)/k! Pᵏ`. -/
def compSum (f : ℝ → ℝ) (N : ℕ) (P : Poly) : Poly :=
  ∑ k ∈ Finset.range (N + 1), scalar (coefK f k) * P ^ k

theorem coefK_zero (f : ℝ → ℝ) : coefK f 0 = f 0 := by simp [coefK]

theorem coefK_one (f : ℝ → ℝ) : coefK f 1 = BoozerDisk.slope f 0 := by simp [coefK]

theorem coefK_two (f : ℝ → ℝ) : coefK f 2 = iteratedDerivWithin 2 f (Set.Ici 0) 0 / 2 := by
  rw [← slope_slope]
  simp [coefK]

theorem coefK_succ (f : ℝ → ℝ) (k : ℕ) :
    coefK f (k + 1) * ((k : ℝ) + 1) = coefK (BoozerDisk.slope f) k := by
  rw [coefK, coefK, Function.iterate_succ_apply, Nat.factorial_succ]
  push_cast
  field_simp

theorem scalar_eq_ringHom (r : ℝ) :
    scalar r = ((C : (ℝ → ℝ) →+* Poly).comp (Pi.constRingHom ℝ ℝ)) r := rfl

theorem scalar_mul_natCast (r : ℝ) (k : ℕ) :
    scalar r * ((k : Poly) + 1) = scalar (r * ((k : ℝ) + 1)) := by
  rw [scalar_eq_ringHom, scalar_eq_ringHom, map_mul, map_add, map_natCast, map_one]

theorem pderiv_compSum (i : Fin 2) (f : ℝ → ℝ) (N : ℕ) (P : Poly) :
    pderiv i (compSum f (N + 1) P) = compSum (BoozerDisk.slope f) N P * pderiv i P := by
  rw [compSum, map_sum, Finset.sum_range_succ']
  simp only [scalar, axial, pderiv_C_mul, Derivation.leibniz_pow, pow_zero,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  rw [compSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  have h := scalar_mul_natCast (coefK f (k + 1)) k
  simp only [scalar, axial] at h
  rw [coefK_succ] at h
  push_cast
  rw [show scalar (coefK (BoozerDisk.slope f) k) = C (fun _ => coefK (BoozerDisk.slope f) k)
    from rfl, ← h]
  ring

theorem du_compSum (f : ℝ → ℝ) (N : ℕ) (P : Poly) :
    du (compSum f (N + 1) P) = compSum (BoozerDisk.slope f) N P * du P :=
  pderiv_compSum 0 f N P

theorem dv_compSum (f : ℝ → ℝ) (N : ℕ) (P : Poly) :
    dv (compSum f (N + 1) P) = compSum (BoozerDisk.slope f) N P * dv P :=
  pderiv_compSum 1 f N P

theorem coeff00_compSum (f : ℝ → ℝ) (N : ℕ) {P : Poly} (hP : coeff P 0 0 = 0) :
    coeff (compSum f N P) 0 0 = fun _ => f 0 := by
  rw [coeff00] at hP ⊢
  rw [compSum, map_sum, Finset.sum_range_succ']
  simp only [map_mul, map_pow, hP, scalar, axial, constantCoeff_C, pow_zero, mul_one,
    ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero,
    zero_add, coefK_zero]

theorem highOrder_pow_sub {k : ℕ} {A B : Poly} (h : HighOrder k (A - B)) (n : ℕ) :
    HighOrder k (A ^ n - B ^ n) := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow A B n
  rw [hc]
  exact h.mul_right c

theorem compSum_sub {k : ℕ} (f : ℝ → ℝ) (N : ℕ) {A B : Poly} (h : HighOrder k (A - B)) :
    HighOrder k (compSum f N A - compSum f N B) := by
  rw [compSum, compSum, ← Finset.sum_sub_distrib]
  exact HighOrder.sum _ fun n _ => by
    rw [← mul_sub]
    exact (highOrder_pow_sub h n).mul_left _

theorem cf_zero_of_highOrder {k : ℕ} {P : Poly} (h : HighOrder k P) {i j : ℕ} (hij : i + j < k) :
    coeff P i j = 0 :=
  h _ (by rw [degree_single_add_single]; exact hij)

/-- A polynomial without constant term whose two partial derivatives vanish below degree `N + 1`
vanishes below degree `N + 2`. -/
theorem highOrder_succ_of_d {N : ℕ} {X : Poly} (h00 : coeff X 0 0 = 0)
    (hu : HighOrder (N + 1) (du X)) (hv : HighOrder (N + 1) (dv X)) : HighOrder (N + 2) X :=
  highOrder_of_cf fun i j hij => by
    rcases i with _ | i
    · rcases j with _ | j
      · exact h00
      · have h := cf_zero_of_highOrder hv (i := 0) (j := j) (by omega)
        rw [cf_dv] at h
        funext l
        have hl := congrFun h l
        simp only [Pi.mul_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
          Pi.zero_apply] at hl
        exact (mul_eq_zero.mp hl).resolve_left (by positivity)
    · have h := cf_zero_of_highOrder hu (i := i) (j := j) (by omega)
      rw [cf_du] at h
      funext l
      have hl := congrFun h l
      simp only [Pi.mul_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
        Pi.zero_apply] at hl
      exact (mul_eq_zero.mp hl).resolve_left (by positivity)

/-! ### Jet side -/

variable {Wl : ℝ → Set (ℝ × ℝ)}

/-- The partial derivatives of a function of `(l, x, z)` in `x` and in `z`. -/
def partialAlong (v : ℝ × ℝ) (F : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun z => F (x.1, z)) x.2 v

theorem partialAlong_smooth (hW : ∀ l, IsOpen (Wl l)) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l)) (v : ℝ × ℝ) (l : ℝ) :
    ContDiffOn ℝ ∞ (fun z => partialAlong v F (l, z)) (Wl l) :=
  ((hF l).fderiv_of_isOpen (hW l) (by simp)).clm_apply contDiffOn_const

theorem jetPoly_du (hW : ∀ l, IsOpen (Wl l)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l)) (N : ℕ) :
    du (jetPoly F (N + 1)) = jetPoly (partialAlong (1, 0) F) N :=
  poly_ext fun i j => by
    rw [cf_du, cf_jetPoly, cf_jetPoly]
    by_cases h : i + j ≤ N
    · rw [if_pos (by omega), if_pos h]
      funext l
      simp only [Pi.mul_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
      exact (jet_du (hW l) (h0 l) (hF l) i j).symm
    · rw [if_neg (by omega), if_neg h, mul_zero]

theorem jetPoly_dv (hW : ∀ l, IsOpen (Wl l)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l)) (N : ℕ) :
    dv (jetPoly F (N + 1)) = jetPoly (partialAlong (0, 1) F) N :=
  poly_ext fun i j => by
    rw [cf_dv, cf_jetPoly, cf_jetPoly]
    by_cases h : i + j ≤ N
    · rw [if_pos (by omega), if_pos h]
      funext l
      simp only [Pi.mul_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
      exact (jet_dv (hW l) (h0 l) (hF l) i j).symm
    · rw [if_neg (by omega), if_neg h, mul_zero]

theorem jetPoly_congr' (hW : ∀ l, IsOpen (Wl l)) (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l)
    {F G : ℝ × ℝ × ℝ → ℝ} (h : ∀ l, Set.EqOn (fun z => F (l, z)) (fun z => G (l, z)) (Wl l))
    (N : ℕ) : jetPoly F N = jetPoly G N :=
  poly_ext fun i j => by
    rw [cf_jetPoly, cf_jetPoly]
    split_ifs
    · funext l
      exact jet_congr (hW l) (h0 l) (h l) i j
    · rfl

theorem jetPoly_trunc' (F : ℝ × ℝ × ℝ → ℝ) {M N : ℕ} (h : M ≤ N) :
    HighOrder (M + 1) (jetPoly F N - jetPoly F M) :=
  highOrder_of_cf fun i j hij => by
    rw [cf_sub, cf_jetPoly_of_le _ (by omega), cf_jetPoly_of_le _ (by omega), sub_self]

theorem pderiv_sub' (i : Fin 2) (P Q : Poly) : pderiv i (P - Q) = pderiv i P - pderiv i Q :=
  map_sub _ P Q

/-- One partial derivative of the composition step. -/
theorem comp_partial_step {δ : ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hW : ∀ l, IsOpen (Wl l))
    (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l) (hh : ∀ l, ContDiffOn ℝ ∞ (fun z => h (l, z)) (Wl l))
    (hmap : ∀ l, ∀ z ∈ Wl l, h (l, z) ∈ Set.Ico 0 δ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ico 0 δ)) {N : ℕ}
    (IH : HighOrder (N + 1) (jetPoly (fun x => BoozerDisk.slope f (h x)) N -
      compSum (BoozerDisk.slope f) N (jetPoly h N)))
    (v : ℝ × ℝ) {Dv : Poly → Poly}
    (hD : ∀ (F : ℝ × ℝ × ℝ → ℝ), (∀ l, ContDiffOn ℝ ∞ (fun z => F (l, z)) (Wl l)) →
      Dv (jetPoly F (N + 1)) = jetPoly (partialAlong v F) N)
    (hDsub : ∀ P Q, Dv (P - Q) = Dv P - Dv Q)
    (hDcomp : Dv (compSum f (N + 1) (jetPoly h (N + 1))) =
      compSum (BoozerDisk.slope f) N (jetPoly h (N + 1)) * Dv (jetPoly h (N + 1))) :
    HighOrder (N + 1) (Dv (jetPoly (fun x => f (h x)) (N + 1) -
      compSum f (N + 1) (jetPoly h (N + 1)))) := by
  have hfh : ∀ l, ContDiffOn ℝ ∞ (fun z => f (h (l, z))) (Wl l) := fun l =>
    hf.comp (hh l) fun z hz => hmap l z hz
  have hsh : ∀ l, ContDiffOn ℝ ∞ (fun z => BoozerDisk.slope f (h (l, z))) (Wl l) := fun l =>
    (slope_smooth hf).comp (hh l) fun z hz => hmap l z hz
  have hph := partialAlong_smooth hW hh v
  rw [hDsub, hD _ hfh, hDcomp, hD _ hh]
  have hchain : jetPoly (partialAlong v fun x => f (h x)) N =
      jetPoly (fun x => BoozerDisk.slope f (h x) * partialAlong v h x) N :=
    jetPoly_congr' hW h0 (fun l z hz =>
      fderiv_comp_slope hf (hW l) (hh l) (hmap l) hz v) N
  rw [hchain]
  have hm := jetPoly_mul (F := fun x => BoozerDisk.slope f (h x)) (G := partialAlong v h) hW h0
    hsh hph N
  have ht := compSum_sub (BoozerDisk.slope f) N (jetPoly_trunc' h (Nat.le_succ N))
  have key : jetPoly (fun x => BoozerDisk.slope f (h x) * partialAlong v h x) N -
      compSum (BoozerDisk.slope f) N (jetPoly h (N + 1)) * jetPoly (partialAlong v h) N =
      (jetPoly (fun x => BoozerDisk.slope f (h x) * partialAlong v h x) N -
          jetPoly (fun x => BoozerDisk.slope f (h x)) N * jetPoly (partialAlong v h) N) +
        (jetPoly (fun x => BoozerDisk.slope f (h x)) N -
          compSum (BoozerDisk.slope f) N (jetPoly h N)) * jetPoly (partialAlong v h) N -
        (compSum (BoozerDisk.slope f) N (jetPoly h (N + 1)) -
          compSum (BoozerDisk.slope f) N (jetPoly h N)) * jetPoly (partialAlong v h) N := by
    ring
  rw [key]
  exact (hm.add (IH.mul_right _)).sub (ht.mul_right _)

/-- **Jets of a composition.** Through every degree `N`, the jets of `f ∘ h` are those of
`Σ_{k ≤ N} f⁽ᵏ⁾(0)/k! hᵏ`. -/
theorem jetPoly_comp {δ : ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hW : ∀ l, IsOpen (Wl l))
    (h0 : ∀ l, ((0 : ℝ), (0 : ℝ)) ∈ Wl l) (hh : ∀ l, ContDiffOn ℝ ∞ (fun z => h (l, z)) (Wl l))
    (hmap : ∀ l, ∀ z ∈ Wl l, h (l, z) ∈ Set.Ico 0 δ)
    (hzero : ∀ l, h (l, ((0 : ℝ), (0 : ℝ))) = 0) :
    ∀ N : ℕ, ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Set.Ico 0 δ) →
      HighOrder (N + 1) (jetPoly (fun x => f (h x)) N - compSum f N (jetPoly h N))
  | 0, f, _ => highOrder_of_cf fun i j hij => by
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      have hP : coeff (jetPoly h 0) 0 0 = 0 := by
        rw [cf_jetPoly_of_le _ (by omega)]
        funext l
        simp [BoozerDisk.jet, hzero]
      rw [cf_sub, coeff00_compSum f 0 hP, cf_jetPoly_of_le _ (by omega)]
      funext l
      simp [BoozerDisk.jet, hzero]
  | N + 1, f, hf => by
      have IH := jetPoly_comp hW h0 hh hmap hzero N (BoozerDisk.slope f) (slope_smooth hf)
      have hP : coeff (jetPoly h (N + 1)) 0 0 = 0 := by
        rw [cf_jetPoly_of_le _ (by omega)]
        funext l
        simp [BoozerDisk.jet, hzero]
      refine highOrder_succ_of_d ?_ ?_ ?_
      · rw [cf_sub, coeff00_compSum f _ hP, cf_jetPoly_of_le _ (by omega)]
        funext l
        simp [BoozerDisk.jet, hzero]
      · exact comp_partial_step hW h0 hh hmap hf IH (1, 0) (fun F hF => jetPoly_du hW h0 hF N)
          (pderiv_sub' 0) (du_compSum f N _)
      · exact comp_partial_step hW h0 hh hmap hf IH (0, 1) (fun F hF => jetPoly_dv hW h0 hF N)
          (pderiv_sub' 1) (dv_compSum f N _)

end

end QS.RankDisk
