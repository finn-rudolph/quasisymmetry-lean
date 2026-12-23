module

public import QS.Lib.RankDiskReconstructCalculus
import QS.Lib.RankDiskJet
import QS.Lib.RankDiskFrameJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Jets under the shear `(x, z) ↦ (x, z - s x)`.

For `G` smooth on an open set containing the center, the Taylor coefficients of
`G (x, z - s x)` through degree `N` are those of the Taylor polynomial of `G` through degree
`N` with `y` replaced by `z - s x` (`jet_shear`). The proof is an induction on `N` over all
such `G` at once: the jets of degree `N + 1` are those of the two partial derivatives
(`jet_du`, `jet_dv`), the chain rule `∂ₓ(G ∘ L) = (∂ₓG - s ∂_y G) ∘ L`,
`∂_z (G ∘ L) = ∂_y G ∘ L`, and the same rule for the substituted polynomial
(`pderiv_shearHom`).

The linear rules `jet_congr`, `jet_sub`, `jet_const_mul` of the jet calculus are proved here. -/

@[expose] public section

namespace QS.RankDisk

open MvPolynomial Filter Topology
open scoped ContDiff

noncomputable section

/-! ### Linear rules of the jet calculus -/

variable {W : Set (ℝ × ℝ)}

/-- Taylor coefficients depend only on the function near the center. -/
theorem jet_congr {F G : ℝ × ℝ → ℝ} (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (h : Set.EqOn F G W) (i j : ℕ) : BoozerDisk.jet F i j = BoozerDisk.jet G i j := by
  have hS := slice_isOpen hW
  have hev : (fun u => iteratedDeriv j (fun v => F (u, v)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u => iteratedDeriv j (fun v => G (u, v)) 0 := by
    filter_upwards [hS.mem_nhds h0] with u hu
    have hV : IsOpen {v : ℝ | (u, v) ∈ W} := hW.preimage (by fun_prop)
    have hin : (fun v => F (u, v)) =ᶠ[𝓝 (0 : ℝ)] fun v => G (u, v) := by
      filter_upwards [hV.mem_nhds hu] with v hv
      exact h hv
    exact hin.iteratedDeriv_eq j
  unfold BoozerDisk.jet
  rw [hev.iteratedDeriv_eq]

theorem iteratedDeriv_partial_sub {F G : ℝ × ℝ → ℝ} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W) {u : ℝ} (hu : (u, (0 : ℝ)) ∈ W)
    (j : ℕ) : iteratedDeriv j (fun v => F (u, v) - G (u, v)) 0 =
      iteratedDeriv j (fun v => F (u, v)) 0 - iteratedDeriv j (fun v => G (u, v)) 0 :=
  iteratedDeriv_fun_sub ((contDiffAt_slice hW hF hu).of_le (by exact_mod_cast le_top))
    ((contDiffAt_slice hW hG hu).of_le (by exact_mod_cast le_top))

theorem jet_sub {F G : ℝ × ℝ → ℝ} (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hF : ContDiffOn ℝ ∞ F W) (hG : ContDiffOn ℝ ∞ G W) (i j : ℕ) :
    BoozerDisk.jet (fun z => F z - G z) i j = BoozerDisk.jet F i j - BoozerDisk.jet G i j := by
  have hS := slice_isOpen hW
  have hev : (fun u => iteratedDeriv j (fun v => F (u, v) - G (u, v)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun u => iteratedDeriv j (fun v => F (u, v)) 0 - iteratedDeriv j (fun v => G (u, v)) 0 := by
    filter_upwards [hS.mem_nhds h0] with u hu
    exact iteratedDeriv_partial_sub hW hF hG hu j
  unfold BoozerDisk.jet
  simp only
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sub
    ((contDiffAt_partial hW hF h0 j).of_le (by exact_mod_cast le_top))
    ((contDiffAt_partial hW hG h0 j).of_le (by exact_mod_cast le_top)), sub_div]

theorem jet_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (i j : ℕ) :
    BoozerDisk.jet (fun z => c * F z) i j = c * BoozerDisk.jet F i j := by
  unfold BoozerDisk.jet
  simp only [iteratedDeriv_const_mul_field]
  rw [mul_div_assoc]

/-! ### Real binary polynomials -/

/-- Binary polynomials with real coefficients (the jets at one longitude). -/
abbrev RPoly := MvPolynomial (Fin 2) ℝ

/-- The coefficient of `xⁱ yʲ`. -/
def rcf (P : RPoly) (i j : ℕ) : ℝ := P.coeff (Finsupp.single 0 i + Finsupp.single 1 j)

theorem rpoly_ext {P Q : RPoly} (h : ∀ i j : ℕ, rcf P i j = rcf Q i j) : P = Q := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [finsupp_fin2 e]
  exact h _ _

theorem rcf_pderiv_zero (P : RPoly) (i j : ℕ) :
    rcf (pderiv 0 P) i j = ((i : ℝ) + 1) * rcf P (i + 1) j := by
  rw [rcf, coeff_pderiv, rcf, mul_comm, add_right_comm, Finsupp.single_add]
  simp

theorem rcf_pderiv_one (P : RPoly) (i j : ℕ) :
    rcf (pderiv 1 P) i j = ((j : ℝ) + 1) * rcf P i (j + 1) := by
  rw [rcf, coeff_pderiv, rcf, mul_comm, add_assoc, Finsupp.single_add]
  simp

/-- The Taylor polynomial of `G` at the center through total degree `N`. -/
def taylor (G : ℝ × ℝ → ℝ) (N : ℕ) : RPoly :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    if i + j ≤ N then monomial (Finsupp.single 0 i + Finsupp.single 1 j) (BoozerDisk.jet G i j)
    else 0

theorem rcf_taylor (G : ℝ × ℝ → ℝ) (N a b : ℕ) :
    rcf (taylor G N) a b = if a + b ≤ N then BoozerDisk.jet G a b else 0 := by
  classical
  have key : ∀ i j : ℕ, (if i + j ≤ N then
      monomial (Finsupp.single 0 i + Finsupp.single 1 j) (BoozerDisk.jet G i j)
        else (0 : RPoly)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      if i = a ∧ j = b ∧ i + j ≤ N then BoozerDisk.jet G i j else 0 := by
    intro i j
    by_cases h1 : i + j ≤ N
    · rw [if_pos h1, coeff_monomial]
      by_cases h2 : i = a ∧ j = b
      · rw [if_pos (by rw [h2.1, h2.2]), if_pos ⟨h2.1, h2.2, h1⟩]
      · rw [if_neg, if_neg (fun h => h2 ⟨h.1, h.2.1⟩)]
        intro he
        rw [fin2_ext_iff] at he
        simp at he
        exact h2 he
    · rw [if_neg h1, if_neg (fun h => h1 h.2.2)]
      rfl
  rw [rcf, taylor, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, key]
  by_cases hab : a + b ≤ N
  · rw [if_pos hab, Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos ⟨rfl, rfl, hab⟩]
    · intro j _ hj
      rw [if_neg (fun h => hj h.2.1)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hi h.1)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
    rintro ⟨rfl, rfl, h⟩
    exact hab h

/-- `∂ₓ` of the Taylor polynomial is the Taylor polynomial of `∂ₓ`. -/
theorem pderiv_zero_taylor {G : ℝ × ℝ → ℝ} (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hG : ContDiffOn ℝ ∞ G W) (N : ℕ) :
    pderiv 0 (taylor G (N + 1)) = taylor (fun z => fderiv ℝ G z (1, 0)) N :=
  rpoly_ext fun i j => by
    rw [rcf_pderiv_zero, rcf_taylor, rcf_taylor, jet_du hW h0 hG]
    by_cases h : i + j ≤ N
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, mul_zero]

/-- `∂_y` of the Taylor polynomial is the Taylor polynomial of `∂_y`. -/
theorem pderiv_one_taylor {G : ℝ × ℝ → ℝ} (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W)
    (hG : ContDiffOn ℝ ∞ G W) (N : ℕ) :
    pderiv 1 (taylor G (N + 1)) = taylor (fun z => fderiv ℝ G z (0, 1)) N :=
  rpoly_ext fun i j => by
    rw [rcf_pderiv_one, rcf_taylor, rcf_taylor, jet_dv hW h0 hG]
    by_cases h : i + j ≤ N
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, mul_zero]

/-! ### The shear -/

/-- Substitute `y ↦ z - s x`. -/
def shearHom (s : ℝ) : RPoly →ₐ[ℝ] RPoly := aeval ![X 0, X 1 - C s * X 0]

theorem shearHom_X0 (s : ℝ) : shearHom s (X 0) = X 0 := by simp [shearHom]

theorem shearHom_X1 (s : ℝ) : shearHom s (X 1) = X 1 - C s * X 0 := by simp [shearHom]

/-- The chain rule for the substituted polynomial. -/
theorem pderiv_shearHom (s : ℝ) (P : RPoly) :
    pderiv 0 (shearHom s P) = shearHom s (pderiv 0 P) - C s * shearHom s (pderiv 1 P) ∧
      pderiv 1 (shearHom s P) = shearHom s (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shearHom]
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨by rw [hp.1, hq.1]; ring, by rw [hp.2, hq.2]⟩
  | mul_X p i hp =>
    obtain ⟨h1, h2⟩ := hp
    have e00 : pderiv 0 (X 0 : RPoly) = 1 := pderiv_X_self _
    have e01 : pderiv 1 (X 0 : RPoly) = 0 := pderiv_X_of_ne (by decide)
    have e10 : pderiv 0 (X 1 : RPoly) = 0 := pderiv_X_of_ne (by decide)
    have e11 : pderiv 1 (X 1 : RPoly) = 1 := pderiv_X_self _
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, map_mul, shearHom_X0, Derivation.leibniz, smul_eq_mul,
        e00, e01, h1, h2, map_add, map_zero, mul_zero, mul_one, add_zero, zero_add, map_one]
      exact ⟨by ring, trivial⟩
    · simp only [Fin.mk_one, Fin.isValue, map_mul, shearHom_X1, shearHom_X0, Derivation.leibniz,
        smul_eq_mul, e00, e01, e10, e11, h1, h2, map_add, map_sub, map_zero, mul_zero, mul_one,
        add_zero, zero_add, map_one, pderiv_C, zero_sub, sub_zero]
      exact ⟨by ring, trivial⟩

theorem constantCoeff_shearHom (s : ℝ) (P : RPoly) :
    constantCoeff (shearHom s P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shearHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [map_mul, shearHom_X0, shearHom_X1]

theorem rcf_zero_zero (P : RPoly) : rcf P 0 0 = constantCoeff P := by
  rw [rcf, constantCoeff_eq]
  simp

/-- The shear of the plane. -/
def shearMap (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 - s * z.1)

/-- The shear as a continuous linear map. -/
def shearCLM (s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - s • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem shearCLM_apply (s : ℝ) (z : ℝ × ℝ) : shearCLM s z = shearMap s z := by
  simp [shearCLM, shearMap]

theorem shearMap_zero (s : ℝ) : shearMap s ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by
  simp [shearMap]

theorem shear_isOpen (s : ℝ) (hW : IsOpen W) : IsOpen (shearMap s ⁻¹' W) :=
  hW.preimage (by unfold shearMap; fun_prop)

theorem shear_contDiffOn (s : ℝ) {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G W) :
    ContDiffOn ℝ ∞ (fun z => G (shearMap s z)) (shearMap s ⁻¹' W) :=
  hG.comp (by unfold shearMap; fun_prop) (fun _ hz => hz)

theorem fderiv_shear (s : ℝ) {G : ℝ × ℝ → ℝ} (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    {z : ℝ × ℝ} (hz : z ∈ shearMap s ⁻¹' W) (w : ℝ × ℝ) :
    fderiv ℝ (fun z => G (shearMap s z)) z w = fderiv ℝ G (shearMap s z) (shearMap s w) := by
  have hd : HasFDerivAt G (fderiv ℝ G (shearMap s z)) (shearMap s z) :=
    ((hG.differentiableOn (by simp) _ hz).differentiableAt (hW.mem_nhds hz)).hasFDerivAt
  have hfun : (⇑(shearCLM s)) = fun z => shearMap s z := funext (shearCLM_apply s)
  have hL : HasFDerivAt (fun z => shearMap s z) (shearCLM s) z :=
    hfun ▸ (shearCLM s).hasFDerivAt (x := z)
  rw [show (fun z => G (shearMap s z)) = G ∘ (fun z => shearMap s z) from rfl,
    (hd.comp z hL).fderiv, ContinuousLinearMap.comp_apply, shearCLM_apply]

theorem fderiv_shear_x (s : ℝ) {G : ℝ × ℝ → ℝ} (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    {z : ℝ × ℝ} (hz : z ∈ shearMap s ⁻¹' W) :
    fderiv ℝ (fun z => G (shearMap s z)) z (1, 0) =
      fderiv ℝ G (shearMap s z) (1, 0) - s * fderiv ℝ G (shearMap s z) (0, 1) := by
  rw [fderiv_shear s hW hG hz]
  have e : shearMap s ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ)) - s • ((0 : ℝ), (1 : ℝ)) := by
    simp [shearMap]
  rw [e, map_sub, map_smul, smul_eq_mul]

theorem fderiv_shear_z (s : ℝ) {G : ℝ × ℝ → ℝ} (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    {z : ℝ × ℝ} (hz : z ∈ shearMap s ⁻¹' W) :
    fderiv ℝ (fun z => G (shearMap s z)) z (0, 1) = fderiv ℝ G (shearMap s z) (0, 1) := by
  rw [fderiv_shear s hW hG hz]
  congr 1
  simp [shearMap]

/-- The jets of a sheared function are those of the substituted Taylor polynomial. -/
theorem jet_shear (s : ℝ) (hW : IsOpen W) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ W) :
    ∀ N : ℕ, ∀ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G W → ∀ i j : ℕ, i + j ≤ N →
      BoozerDisk.jet (fun z => G (shearMap s z)) i j = rcf (shearHom s (taylor G N)) i j := by
  have hW' := shear_isOpen s hW
  have h0' : ((0 : ℝ), (0 : ℝ)) ∈ shearMap s ⁻¹' W := by
    show shearMap s ((0 : ℝ), (0 : ℝ)) ∈ W
    rw [shearMap_zero]; exact h0
  intro N
  induction N with
  | zero =>
    intro G hG i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    rw [rcf_zero_zero, constantCoeff_shearHom, ← rcf_zero_zero, rcf_taylor, if_pos le_rfl]
    simp only [BoozerDisk.jet, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one]
    rw [shearMap_zero]
  | succ N ih =>
    intro G hG i j hij
    have hGs := shear_contDiffOn s hG
    have hGx : ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z (1, 0)) W :=
      (hG.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
    have hGy : ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z (0, 1)) W :=
      (hG.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
    rcases i with _ | i
    · rcases j with _ | j
      · rw [rcf_zero_zero, constantCoeff_shearHom, ← rcf_zero_zero, rcf_taylor, if_pos (by omega)]
        simp only [BoozerDisk.jet, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
          div_one]
        rw [shearMap_zero]
      · -- the `z`-derivative
        have hj := jet_dv hW' h0' hGs 0 j
        have hc : BoozerDisk.jet (fun z => fderiv ℝ (fun z => G (shearMap s z)) z (0, 1)) 0 j =
            BoozerDisk.jet (fun z => fderiv ℝ G (shearMap s z) (0, 1)) 0 j :=
          jet_congr hW' h0' (fun z hz => fderiv_shear_z s hW hG hz) 0 j
        rw [hc, ih _ hGy 0 j (by omega), ← pderiv_one_taylor hW h0 hG, ← (pderiv_shearHom s _).2,
          rcf_pderiv_one] at hj
        have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
        exact (mul_left_cancel₀ hj1 hj).symm
    · -- the `x`-derivative
      have hi := jet_du hW' h0' hGs i j
      have hc : BoozerDisk.jet (fun z => fderiv ℝ (fun z => G (shearMap s z)) z (1, 0)) i j =
          BoozerDisk.jet (fun z => fderiv ℝ G (shearMap s z) (1, 0) -
            s * fderiv ℝ G (shearMap s z) (0, 1)) i j :=
        jet_congr hW' h0' (fun z hz => fderiv_shear_x s hW hG hz) i j
      rw [hc, jet_sub hW' h0' (shear_contDiffOn s hGx)
          ((shear_contDiffOn s hGy).const_smul s |>.congr fun _ _ => by simp [smul_eq_mul]),
        jet_const_mul, ih _ hGx i j (by omega), ih _ hGy i j (by omega),
        ← pderiv_zero_taylor hW h0 hG, ← pderiv_one_taylor hW h0 hG] at hi
      have e : rcf (shearHom s (pderiv 0 (taylor G (N + 1)))) i j -
          s * rcf (shearHom s (pderiv 1 (taylor G (N + 1)))) i j =
          rcf (pderiv 0 (shearHom s (taylor G (N + 1)))) i j := by
        rw [(pderiv_shearHom s _).1]
        simp only [rcf, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
      rw [e, rcf_pderiv_zero] at hi
      have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      exact (mul_left_cancel₀ hi1 hi).symm

end

end QS.RankDisk
