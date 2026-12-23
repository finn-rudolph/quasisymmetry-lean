module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Field.Basic

/-! Formal double power series Σ f(j,k) tʲ sᵏ with coefficients in a normed space, as functions
`ℕ × ℕ → F`: Cauchy products through a bilinear map (`conv`), Cauchy powers through a multilinear
map (`mpow`), formal substitution into a formal multilinear series (`subst`), the formal
derivatives `ds`, `dt` and the formal integral `it` in t. Weighted ℓ¹ norms
`∑' m, w m * ‖f m‖ₑ` (in `ℝ≥0∞`, so no summability side conditions) are submultiplicative for a
submultiplicative weight. The weight `binomWeight a b (j,k) = aʲ bᵏ / C(j+k, j)` is
submultiplicative (Vandermonde) and makes f ↦ ∫₀ᵗ (g · ∂ₛf) bounded with norm a/b: this is the
estimate behind the Cauchy–Kovalevskaya kernel. -/

@[expose] public section

open scoped ENNReal NNReal

namespace QS

namespace DS

open Finset

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable section

/-- Cauchy product of two double series through a bilinear map. -/
def conv (β : F →L[ℝ] G →L[ℝ] H) (f : ℕ × ℕ → F) (g : ℕ × ℕ → G) (m : ℕ × ℕ) : H :=
  ∑ p ∈ antidiagonal m, β (f p.1) (g p.2)

/-- The n-th Cauchy power of a double series through an n-linear map. -/
def mpow : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G → (ℕ × ℕ → F) →
    ℕ × ℕ → G
  | 0, φ, _, m => if m = 0 then φ 0 else 0
  | n + 1, φ, x, m => ∑ p ∈ antidiagonal m, mpow n (φ.curryLeft (x p.1)) x p.2

/-- Formal substitution of a double series x into a formal multilinear series p. The sum is
truncated at the total degree of m, which loses nothing when x has no constant term
(`mpow_eq_zero_of_lt`). -/
def subst (p : FormalMultilinearSeries ℝ F G) (x : ℕ × ℕ → F) (m : ℕ × ℕ) : G :=
  ∑ n ∈ range (m.1 + m.2 + 1), mpow n (p n) x m

/-- Formal derivative in s (the second variable). -/
def ds (f : ℕ × ℕ → F) (m : ℕ × ℕ) : F := ((m.2 + 1 : ℕ) : ℝ) • f (m.1, m.2 + 1)

/-- Formal derivative in t (the first variable). -/
def dt (f : ℕ × ℕ → F) (m : ℕ × ℕ) : F := ((m.1 + 1 : ℕ) : ℝ) • f (m.1 + 1, m.2)

/-- Formal integral from 0 in t. -/
def it (f : ℕ × ℕ → F) : ℕ × ℕ → F
  | (0, _) => 0
  | (j + 1, k) => ((j + 1 : ℕ) : ℝ)⁻¹ • f (j, k)

/-- The sum Σ f(j,k) tʲ sᵏ at z = (t, s) (junk 0 where it does not converge). -/
def eval (f : ℕ × ℕ → F) (z : ℝ × ℝ) : F := ∑' m : ℕ × ℕ, (z.1 ^ m.1 * z.2 ^ m.2) • f m

/-- The weight aʲ bᵏ / C(j+k, j). -/
def binomWeight (a b : ℝ≥0) (m : ℕ × ℕ) : ℝ≥0∞ :=
  ((a ^ m.1 * b ^ m.2 * (((m.1 + m.2).choose m.1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)

/-- The weighted ℓ¹ norm. -/
def wnorm (w : ℕ × ℕ → ℝ≥0∞) (f : ℕ × ℕ → F) : ℝ≥0∞ := ∑' m, w m * ‖f m‖ₑ

end

theorem tsum_antidiagonal {A : Type*} [AddCommMonoid A] [HasAntidiagonal A]
    (Φ : A → A → ℝ≥0∞) :
    ∑' m, ∑ p ∈ antidiagonal m, Φ p.1 p.2 = ∑' m₁, ∑' m₂, Φ m₁ m₂ := by
  rw [← tsum_prod, ← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := A)).tsum_eq,
    tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [← Finset.tsum_subtype (antidiagonal m) (fun p => Φ p.1 p.2)]
  rfl

/-- The weighted norm of a Cauchy product. -/
theorem wnorm_conv_le {w : ℕ × ℕ → ℝ≥0∞} (hw : ∀ m₁ m₂, w (m₁ + m₂) ≤ w m₁ * w m₂)
    (β : F →L[ℝ] G →L[ℝ] H) (f : ℕ × ℕ → F) (g : ℕ × ℕ → G) :
    wnorm w (conv β f g) ≤ ‖β‖ₑ * wnorm w f * wnorm w g := by
  unfold wnorm
  calc ∑' m, w m * ‖conv β f g m‖ₑ
      ≤ ∑' m, ∑ p ∈ antidiagonal m, ‖β‖ₑ * (w p.1 * ‖f p.1‖ₑ) * (w p.2 * ‖g p.2‖ₑ) := by
        refine tsum_le_tsum fun m => ?_
        calc w m * ‖conv β f g m‖ₑ
            ≤ w m * ∑ p ∈ antidiagonal m, ‖β (f p.1) (g p.2)‖ₑ := by
              gcongr
              exact eNorm_sum_le _ _
          _ = ∑ p ∈ antidiagonal m, w m * ‖β (f p.1) (g p.2)‖ₑ := Finset.mul_sum _ _ _
          _ ≤ _ := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hm : m = p.1 + p.2 := (mem_antidiagonal.1 hp).symm
              calc w m * ‖β (f p.1) (g p.2)‖ₑ
                  ≤ (w p.1 * w p.2) * (‖β‖ₑ * ‖f p.1‖ₑ * ‖g p.2‖ₑ) := by
                    gcongr
                    · rw [hm]; exact hw _ _
                    · exact β.le_opENorm₂ _ _
                _ = _ := by ring
    _ = ∑' m₁, ∑' m₂, ‖β‖ₑ * (w m₁ * ‖f m₁‖ₑ) * (w m₂ * ‖g m₂‖ₑ) :=
        tsum_antidiagonal (fun m₁ m₂ => ‖β‖ₑ * (w m₁ * ‖f m₁‖ₑ) * (w m₂ * ‖g m₂‖ₑ))
    _ = _ := by
        rw [show (∑' m₁, ∑' m₂, ‖β‖ₑ * (w m₁ * ‖f m₁‖ₑ) * (w m₂ * ‖g m₂‖ₑ)) =
            ∑' m₁, (‖β‖ₑ * (w m₁ * ‖f m₁‖ₑ)) * ∑' m₂, (w m₂ * ‖g m₂‖ₑ) from
          tsum_congr fun m₁ => ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

/-- The weighted norm of a Cauchy power. -/
theorem wnorm_mpow_le {w : ℕ × ℕ → ℝ≥0∞} (hw : ∀ m₁ m₂, w (m₁ + m₂) ≤ w m₁ * w m₂)
    (hw0 : w 0 ≤ 1) (n : ℕ) (φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G)
    (x : ℕ × ℕ → F) : wnorm w (mpow n φ x) ≤ ‖φ‖ₑ * wnorm w x ^ n := by
  induction n with
  | zero =>
    unfold wnorm
    rw [tsum_eq_single 0 (fun m hm => by simp [mpow, hm])]
    simp only [mpow, ↓reduceIte, pow_zero, mul_one]
    have h1 : ‖φ 0‖ₑ ≤ ‖φ‖ₑ := by
      have := φ.le_opNNNorm 0
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
      exact ENNReal.coe_le_coe.2 this
    calc w 0 * ‖φ 0‖ₑ ≤ 1 * ‖φ‖ₑ := by gcongr
      _ = ‖φ‖ₑ := one_mul _
  | succ n ih =>
    unfold wnorm at ih ⊢
    calc ∑' m, w m * ‖mpow (n + 1) φ x m‖ₑ
        ≤ ∑' m, ∑ p ∈ antidiagonal m,
            w p.1 * (w p.2 * ‖mpow n (φ.curryLeft (x p.1)) x p.2‖ₑ) := by
          refine tsum_le_tsum fun m => ?_
          calc w m * ‖mpow (n + 1) φ x m‖ₑ
              ≤ w m * ∑ p ∈ antidiagonal m, ‖mpow n (φ.curryLeft (x p.1)) x p.2‖ₑ := by
                gcongr
                exact eNorm_sum_le _ _
            _ = ∑ p ∈ antidiagonal m, w m * ‖mpow n (φ.curryLeft (x p.1)) x p.2‖ₑ :=
                Finset.mul_sum _ _ _
            _ ≤ _ := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hm : m = p.1 + p.2 := (mem_antidiagonal.1 hp).symm
                calc w m * ‖mpow n (φ.curryLeft (x p.1)) x p.2‖ₑ
                    ≤ (w p.1 * w p.2) * ‖mpow n (φ.curryLeft (x p.1)) x p.2‖ₑ := by
                      gcongr
                      rw [hm]; exact hw _ _
                  _ = _ := by ring
      _ = ∑' m₁, ∑' m₂, w m₁ * (w m₂ * ‖mpow n (φ.curryLeft (x m₁)) x m₂‖ₑ) :=
          tsum_antidiagonal (fun m₁ m₂ => w m₁ * (w m₂ * ‖mpow n (φ.curryLeft (x m₁)) x m₂‖ₑ))
      _ = ∑' m₁, w m₁ * ∑' m₂, w m₂ * ‖mpow n (φ.curryLeft (x m₁)) x m₂‖ₑ := by
          simp_rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' m₁, w m₁ * (‖φ‖ₑ * ‖x m₁‖ₑ * (∑' m, w m * ‖x m‖ₑ) ^ n) := by
          refine tsum_le_tsum fun m₁ => ?_
          gcongr
          refine (ih _).trans ?_
          gcongr
          refine (φ.curryLeft.le_opENorm (x m₁)).trans ?_
          gcongr
          rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
            coe_nnNorm, coe_nnNorm, ContinuousMultilinearMap.curryLeft_norm]
      _ = ‖φ‖ₑ * (∑' m, w m * ‖x m‖ₑ) ^ (n + 1) := by
          simp_rw [show ∀ m₁, w m₁ * (‖φ‖ₑ * ‖x m₁‖ₑ * (∑' m, w m * ‖x m‖ₑ) ^ n) =
            (‖φ‖ₑ * (∑' m, w m * ‖x m‖ₑ) ^ n) * (w m₁ * ‖x m₁‖ₑ) from fun m₁ => by ring]
          rw [ENNReal.tsum_mul_left]
          ring

/-- The weighted norm of a formal substitution. -/
theorem wnorm_subst_le {w : ℕ × ℕ → ℝ≥0∞} (hw : ∀ m₁ m₂, w (m₁ + m₂) ≤ w m₁ * w m₂)
    (hw0 : w 0 ≤ 1) (p : FormalMultilinearSeries ℝ F G) (x : ℕ × ℕ → F) :
    wnorm w (subst p x) ≤ ∑' n, ‖p n‖ₑ * wnorm w x ^ n := by
  calc wnorm w (subst p x) ≤ ∑' m, ∑' n, w m * ‖mpow n (p n) x m‖ₑ := by
        refine tsum_le_tsum fun m => ?_
        calc w m * ‖subst p x m‖ₑ
            ≤ w m * ∑ n ∈ range (m.1 + m.2 + 1), ‖mpow n (p n) x m‖ₑ := by
              gcongr
              exact eNorm_sum_le _ _
          _ ≤ w m * ∑' n, ‖mpow n (p n) x m‖ₑ := by
              gcongr
              exact sum_le_tsum _
          _ = _ := ENNReal.tsum_mul_left.symm
    _ = ∑' n, wnorm w (mpow n (p n) x) := tsum_comm
    _ ≤ _ := tsum_le_tsum fun n => wnorm_mpow_le hw hw0 n (p n) x

/-- Two double series agree on the rows j < n. -/
def AgreeBelow (n : ℕ) (f g : ℕ × ℕ → F) : Prop := ∀ m : ℕ × ℕ, m.1 < n → f m = g m

private theorem fst_le_of_mem {m : ℕ × ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ antidiagonal m) :
    p.1.1 ≤ m.1 ∧ p.2.1 ≤ m.1 := by
  have h := congrArg Prod.fst (mem_antidiagonal.1 hp)
  simp only [Prod.fst_add] at h
  omega

theorem AgreeBelow.conv {n : ℕ} {β : F →L[ℝ] G →L[ℝ] H} {f f' : ℕ × ℕ → F} {g g' : ℕ × ℕ → G}
    (hf : AgreeBelow n f f') (hg : AgreeBelow n g g') :
    AgreeBelow n (conv β f g) (conv β f' g') := fun m hm => by
  unfold DS.conv
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := fst_le_of_mem hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem AgreeBelow.mpow {n : ℕ} {x x' : ℕ × ℕ → F} (hx : AgreeBelow n x x') (d : ℕ)
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin d => F) G) :
    AgreeBelow n (mpow d φ x) (mpow d φ x') := by
  induction d with
  | zero => intro m _; rfl
  | succ d ih =>
    intro m hm
    simp only [DS.mpow]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := fst_le_of_mem hp
    rw [hx p.1 (by omega), ih _ p.2 (by omega)]

theorem AgreeBelow.subst {n : ℕ} {x x' : ℕ × ℕ → F} (hx : AgreeBelow n x x')
    (p : FormalMultilinearSeries ℝ F G) : AgreeBelow n (subst p x) (subst p x') := fun m hm => by
  unfold DS.subst
  exact Finset.sum_congr rfl fun d _ => hx.mpow d (p d) m hm

theorem AgreeBelow.ds {n : ℕ} {f f' : ℕ × ℕ → F} (hf : AgreeBelow n f f') :
    AgreeBelow n (ds f) (ds f') := fun m hm => by
  unfold DS.ds
  rw [hf (m.1, m.2 + 1) hm]

theorem AgreeBelow.add {n : ℕ} {f f' g g' : ℕ × ℕ → F} (hf : AgreeBelow n f f')
    (hg : AgreeBelow n g g') : AgreeBelow n (f + g) (f' + g') := fun m hm => by
  simp only [Pi.add_apply, hf m hm, hg m hm]

theorem AgreeBelow.it {n : ℕ} {f f' : ℕ × ℕ → F} (hf : AgreeBelow n f f') :
    AgreeBelow (n + 1) (it f) (it f') := by
  rintro ⟨_ | j, k⟩ hm
  · rfl
  · simp only [DS.it]
    rw [hf (j, k) (by simp only at hm ⊢; omega)]

theorem dt_it (f : ℕ × ℕ → F) : dt (it f) = f := by
  funext m
  obtain ⟨j, k⟩ := m
  simp only [DS.dt, DS.it, smul_smul]
  rw [mul_inv_cancel₀ (by positivity), one_smul]

theorem it_zero (f : ℕ × ℕ → F) (k : ℕ) : it f (0, k) = 0 := rfl

theorem it_add (f g : ℕ × ℕ → F) : it (f + g) = it f + it g := by
  funext m
  obtain ⟨_ | j, k⟩ := m
  · simp [DS.it]
  · simp [DS.it, smul_add]

/-- A series agreeing below every row with members of a bounded family is bounded. -/
theorem wnorm_le_of_agreeBelow {w : ℕ × ℕ → ℝ≥0∞} {V : ℕ × ℕ → F} {U : ℕ → ℕ × ℕ → F}
    (hU : ∀ n, AgreeBelow n V (U n)) {c : ℝ≥0∞} (hc : ∀ n, wnorm w (U n) ≤ c) :
    wnorm w V ≤ c := by
  unfold wnorm
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  set N := S.sup (fun m => m.1) + 1
  calc ∑ m ∈ S, w m * ‖V m‖ₑ = ∑ m ∈ S, w m * ‖U N m‖ₑ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hU N m (Nat.lt_succ_of_le (Finset.le_sup (f := fun m : ℕ × ℕ => m.1) hm))]
    _ ≤ ∑' m, w m * ‖U N m‖ₑ := sum_le_tsum _
    _ ≤ c := hc N

theorem binomWeight_zero (a b : ℝ≥0) : binomWeight a b 0 = 1 := by
  simp [binomWeight]

theorem binomWeight_mul (a b : ℝ≥0) (m₁ m₂ : ℕ × ℕ) :
    binomWeight a b (m₁ + m₂) ≤ binomWeight a b m₁ * binomWeight a b m₂ := by
  unfold binomWeight
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
  obtain ⟨j₁, k₁⟩ := m₁
  obtain ⟨j₂, k₂⟩ := m₂
  simp only [Prod.mk_add_mk]
  have hc : (j₁ + k₁).choose j₁ * (j₂ + k₂).choose j₂ ≤
      (j₁ + j₂ + (k₁ + k₂)).choose (j₁ + j₂) := by
    rw [show j₁ + j₂ + (k₁ + k₂) = (j₁ + k₁) + (j₂ + k₂) by ring,
      Nat.add_choose_eq (j₁ + k₁) (j₂ + k₂) (j₁ + j₂)]
    exact Finset.single_le_sum
      (f := fun ij : ℕ × ℕ => (j₁ + k₁).choose ij.1 * (j₂ + k₂).choose ij.2)
      (s := antidiagonal (j₁ + j₂)) (fun _ _ => Nat.zero_le _) (a := (j₁, j₂))
      (mem_antidiagonal.2 rfl)
  have h1 : 0 < (j₁ + k₁).choose j₁ := Nat.choose_pos (by omega)
  have h2 : 0 < (j₂ + k₂).choose j₂ := Nat.choose_pos (by omega)
  have hinv : (((j₁ + j₂ + (k₁ + k₂)).choose (j₁ + j₂) : ℕ) : ℝ≥0)⁻¹ ≤
      (((j₁ + k₁).choose j₁ : ℕ) : ℝ≥0)⁻¹ * (((j₂ + k₂).choose j₂ : ℕ) : ℝ≥0)⁻¹ := by
    rw [← mul_inv]
    apply inv_anti₀
    · exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
    · exact_mod_cast hc
  calc a ^ (j₁ + j₂) * b ^ (k₁ + k₂) * (((j₁ + j₂ + (k₁ + k₂)).choose (j₁ + j₂) : ℕ) : ℝ≥0)⁻¹
      ≤ a ^ (j₁ + j₂) * b ^ (k₁ + k₂) * ((((j₁ + k₁).choose j₁ : ℕ) : ℝ≥0)⁻¹ *
          (((j₂ + k₂).choose j₂ : ℕ) : ℝ≥0)⁻¹) := by gcongr
    _ = _ := by ring

/-- The binomial weight dominates the isotropic weight of half the radius a ≤ b. -/
theorem pow_le_binomWeight {a b : ℝ≥0} (hab : a ≤ b) (m : ℕ × ℕ) :
    (((a / 2 : ℝ≥0) : ℝ≥0∞)) ^ (m.1 + m.2) ≤ binomWeight a b m := by
  unfold binomWeight
  rw [← ENNReal.coe_pow, ENNReal.coe_le_coe]
  obtain ⟨j, k⟩ := m
  simp only
  have hC : 0 < (j + k).choose j := Nat.choose_pos (by omega)
  have hC2 : (((j + k).choose j : ℕ) : ℝ≥0) ≤ 2 ^ (j + k) := by
    exact_mod_cast Nat.choose_le_two_pow (j + k) j
  rw [div_pow, div_eq_mul_inv, pow_add]
  calc a ^ j * a ^ k * (2 ^ (j + k))⁻¹ ≤ a ^ j * b ^ k * (((j + k).choose j : ℕ) : ℝ≥0)⁻¹ := by
        gcongr

private theorem kw_nat (j₁ k₁ j₂ k₂ : ℕ) :
    (k₂ + 1) * ((j₁ + k₁).choose j₁ * (j₂ + (k₂ + 1)).choose j₂) ≤
      (j₁ + j₂ + 1) * (j₁ + j₂ + 1 + (k₁ + k₂)).choose (j₁ + j₂ + 1) := by
  set J := j₁ + j₂
  set K := k₁ + k₂
  have hV : (j₁ + k₁).choose j₁ * (j₂ + (k₂ + 1)).choose j₂ ≤ (J + K + 1).choose J := by
    rw [show J + K + 1 = (j₁ + k₁) + (j₂ + (k₂ + 1)) by omega,
      Nat.add_choose_eq (j₁ + k₁) (j₂ + (k₂ + 1)) J]
    exact Finset.single_le_sum
      (f := fun ij : ℕ × ℕ => (j₁ + k₁).choose ij.1 * (j₂ + (k₂ + 1)).choose ij.2)
      (s := Finset.antidiagonal J) (fun _ _ => Nat.zero_le _) (a := (j₁, j₂))
      (Finset.mem_antidiagonal.2 rfl)
  have h1 := Nat.add_one_mul_choose_eq (J + K) J
  have h2 := Nat.choose_mul_succ_eq (J + K) J
  rw [show J + K + 1 - J = K + 1 by omega] at h2
  rw [show J + 1 + K = J + K + 1 by omega]
  have e : (J + 1) * (J + K + 1).choose (J + 1) = (K + 1) * (J + K + 1).choose J := by
    rw [mul_comm, ← h1, mul_comm, h2, mul_comm]
  rw [e]
  calc (k₂ + 1) * ((j₁ + k₁).choose j₁ * (j₂ + (k₂ + 1)).choose j₂)
      ≤ (K + 1) * (J + K + 1).choose J := Nat.mul_le_mul (by omega) hV

private theorem kw_nnreal (a b : ℝ≥0) (hb : 0 < b) (j₁ k₁ j₂ k₂ : ℕ) :
    a ^ (j₁ + j₂ + 1) * b ^ (k₁ + k₂) *
      (((j₁ + j₂ + 1 + (k₁ + k₂)).choose (j₁ + j₂ + 1) : ℕ) : ℝ≥0)⁻¹ *
      (((j₁ + j₂ + 1 : ℕ) : ℝ≥0)⁻¹ * ((k₂ + 1 : ℕ) : ℝ≥0)) ≤
    a / b * (a ^ j₁ * b ^ k₁ * (((j₁ + k₁).choose j₁ : ℕ) : ℝ≥0)⁻¹) *
      (a ^ j₂ * b ^ (k₂ + 1) * (((j₂ + (k₂ + 1)).choose j₂ : ℕ) : ℝ≥0)⁻¹) := by
  have hC : 0 < (j₁ + j₂ + 1 + (k₁ + k₂)).choose (j₁ + j₂ + 1) := Nat.choose_pos (by omega)
  have hC1 : 0 < (j₁ + k₁).choose j₁ := Nat.choose_pos (by omega)
  have hC2 : 0 < (j₂ + (k₂ + 1)).choose j₂ := Nat.choose_pos (by omega)
  have key := kw_nat j₁ k₁ j₂ k₂
  have pC : (0 : ℝ≥0) < (((j₁ + j₂ + 1 + (k₁ + k₂)).choose (j₁ + j₂ + 1) : ℕ) : ℝ≥0) := by
    exact_mod_cast hC
  have pC1 : (0 : ℝ≥0) < (((j₁ + k₁).choose j₁ : ℕ) : ℝ≥0) := by exact_mod_cast hC1
  have pC2 : (0 : ℝ≥0) < (((j₂ + (k₂ + 1)).choose j₂ : ℕ) : ℝ≥0) := by exact_mod_cast hC2
  have key' : ((k₂ + 1 : ℕ) : ℝ≥0) * ((((j₁ + k₁).choose j₁ : ℕ) : ℝ≥0) *
      (((j₂ + (k₂ + 1)).choose j₂ : ℕ) : ℝ≥0)) ≤
      ((j₁ + j₂ + 1 : ℕ) : ℝ≥0) * (((j₁ + j₂ + 1 + (k₁ + k₂)).choose (j₁ + j₂ + 1) : ℕ) : ℝ≥0) := by
    exact_mod_cast key
  have pn : (0 : ℝ≥0) < ((j₁ + j₂ + 1 : ℕ) : ℝ≥0) := by positivity
  set C : ℝ≥0 := (((j₁ + j₂ + 1 + (k₁ + k₂)).choose (j₁ + j₂ + 1) : ℕ) : ℝ≥0)
  set C1 : ℝ≥0 := (((j₁ + k₁).choose j₁ : ℕ) : ℝ≥0)
  set C2 : ℝ≥0 := (((j₂ + (k₂ + 1)).choose j₂ : ℕ) : ℝ≥0)
  have eR : a / b * (a ^ j₁ * b ^ k₁ * C1⁻¹) * (a ^ j₂ * b ^ (k₂ + 1) * C2⁻¹) =
      a ^ (j₁ + j₂ + 1) * b ^ (k₁ + k₂) * (C1 * C2)⁻¹ := by
    field_simp
    ring
  rw [eR, mul_assoc (a ^ (j₁ + j₂ + 1) * b ^ (k₁ + k₂))]
  gcongr
  set n₁ : ℝ≥0 := ((j₁ + j₂ + 1 : ℕ) : ℝ≥0)
  set n₂ : ℝ≥0 := ((k₂ + 1 : ℕ) : ℝ≥0)
  have hne : C1 * C2 ≠ 0 := (mul_pos pC1 pC2).ne'
  calc C⁻¹ * (n₁⁻¹ * n₂) = (n₂ * (C1 * C2)) / (n₁ * C) * (C1 * C2)⁻¹ := by
        field_simp
    _ ≤ 1 * (C1 * C2)⁻¹ := by
        gcongr
        exact (div_le_one (mul_pos pn pC)).2 key'
    _ = (C1 * C2)⁻¹ := one_mul _

private theorem enorm_natCast_inv (n : ℕ) :
    ‖((n : ℝ))⁻¹‖ₑ = (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm, nnNorm_inv, Real.nnNorm_natCast]

private theorem enorm_natCast' (n : ℕ) : ‖(n : ℝ)‖ₑ = ((n : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm, Real.nnNorm_natCast]

/-- The weight inequality behind `wnorm_it_conv_ds_le`:
w(j+1,k)(k₂+1)/(j+1) ≤ (a/b) w(j₁,k₁) w(j₂,k₂+1) for (j,k) = (j₁,k₁) + (j₂,k₂). -/
theorem binomWeight_it_ds (a b : ℝ≥0) (hb : 0 < b) (m₁ m₂ : ℕ × ℕ) :
    binomWeight a b ((m₁ + m₂).1 + 1, (m₁ + m₂).2) *
      ((((((m₁ + m₂).1 + 1 : ℕ) : ℝ≥0)⁻¹ * ((m₂.2 + 1 : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) ≤
    ((a / b : ℝ≥0) : ℝ≥0∞) * binomWeight a b m₁ * binomWeight a b (m₂.1, m₂.2 + 1) := by
  obtain ⟨j₁, k₁⟩ := m₁
  obtain ⟨j₂, k₂⟩ := m₂
  unfold binomWeight
  simp only [Prod.mk_add_mk]
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact kw_nnreal a b hb j₁ k₁ j₂ k₂

private theorem succ_fst_injective : Function.Injective (fun m : ℕ × ℕ => (m.1 + 1, m.2)) :=
  fun m m' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2

private theorem succ_snd_injective : Function.Injective (fun m : ℕ × ℕ => (m.1, m.2 + 1)) :=
  fun m m' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)

/-- The weighted norm of a formal integral, reindexed past its zero row. -/
theorem wnorm_it (w : ℕ × ℕ → ℝ≥0∞) (h : ℕ × ℕ → F) :
    wnorm w (it h) = ∑' m : ℕ × ℕ, w (m.1 + 1, m.2) * ‖((m.1 + 1 : ℕ) : ℝ)⁻¹ • h m‖ₑ := by
  have hsupp : Function.support (fun m => w m * ‖it h m‖ₑ) ⊆
      Set.range (fun m : ℕ × ℕ => (m.1 + 1, m.2)) := by
    rintro ⟨_ | j, k⟩ hm
    · simp [DS.it] at hm
    · exact ⟨(j, k), rfl⟩
  unfold wnorm
  rw [← succ_fst_injective.tsum_eq hsupp]
  rfl


private theorem it_conv_ds_pt (a b : ℝ≥0) (hb : 0 < b) (β : G →L[ℝ] F →L[ℝ] H)
    (g : ℕ × ℕ → G) (f : ℕ × ℕ → F) (m : ℕ × ℕ) :
    binomWeight a b (m.1 + 1, m.2) * ‖((m.1 + 1 : ℕ) : ℝ)⁻¹ • conv β g (ds f) m‖ₑ ≤
      ∑ p ∈ antidiagonal m, ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * (binomWeight a b p.1 * ‖g p.1‖ₑ) *
        (binomWeight a b (p.2.1, p.2.2 + 1) * ‖f (p.2.1, p.2.2 + 1)‖ₑ) := by
  rw [eNorm_smul, enorm_natCast_inv]
  have h1 : ‖conv β g (ds f) m‖ₑ ≤ ∑ p ∈ antidiagonal m, (((p.2.2 + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) *
      (‖β‖ₑ * ‖g p.1‖ₑ * ‖f (p.2.1, p.2.2 + 1)‖ₑ) := by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (β.le_opENorm₂ _ _).trans ?_
    rw [DS.ds, eNorm_smul, enorm_natCast']
    apply le_of_eq
    ring
  rw [← mul_assoc]
  calc binomWeight a b (m.1 + 1, m.2) * ((((m.1 + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
        ‖conv β g (ds f) m‖ₑ
      ≤ binomWeight a b (m.1 + 1, m.2) * ((((m.1 + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
        ∑ p ∈ antidiagonal m, (((p.2.2 + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) *
          (‖β‖ₑ * ‖g p.1‖ₑ * ‖f (p.2.1, p.2.2 + 1)‖ₑ) := mul_le_mul_right h1 _
    _ = ∑ p ∈ antidiagonal m, (binomWeight a b (m.1 + 1, m.2) *
          (((((m.1 + 1 : ℕ) : ℝ≥0)⁻¹ * ((p.2.2 + 1 : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ≥0∞)) *
          (‖β‖ₑ * ‖g p.1‖ₑ * ‖f (p.2.1, p.2.2 + 1)‖ₑ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [ENNReal.coe_mul]
        ring
    _ ≤ ∑ p ∈ antidiagonal m, ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * (binomWeight a b p.1 * ‖g p.1‖ₑ) *
        (binomWeight a b (p.2.1, p.2.2 + 1) * ‖f (p.2.1, p.2.2 + 1)‖ₑ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hm : p.1 + p.2 = m := mem_antidiagonal.1 hp
        have key := binomWeight_it_ds a b hb p.1 p.2
        rw [hm] at key
        calc (binomWeight a b (m.1 + 1, m.2) *
              (((((m.1 + 1 : ℕ) : ℝ≥0)⁻¹ * ((p.2.2 + 1 : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ≥0∞)) *
              (‖β‖ₑ * ‖g p.1‖ₑ * ‖f (p.2.1, p.2.2 + 1)‖ₑ)
            ≤ (((a / b : ℝ≥0) : ℝ≥0∞) * binomWeight a b p.1 * binomWeight a b (p.2.1, p.2.2 + 1)) *
              (‖β‖ₑ * ‖g p.1‖ₑ * ‖f (p.2.1, p.2.2 + 1)‖ₑ) := mul_le_mul_left key _
          _ = _ := by ring

/-- The Cauchy–Kovalevskaya estimate: f ↦ ∫₀ᵗ β(g, ∂ₛf) has norm at most (a/b)‖β‖‖g‖ in the
binomially weighted norm. -/
theorem wnorm_it_conv_ds_le (a b : ℝ≥0) (hb : 0 < b) (β : G →L[ℝ] F →L[ℝ] H)
    (g : ℕ × ℕ → G) (f : ℕ × ℕ → F) :
    wnorm (binomWeight a b) (it (conv β g (ds f))) ≤
      ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * wnorm (binomWeight a b) g *
        wnorm (binomWeight a b) f := by
  rw [wnorm_it]
  calc ∑' m : ℕ × ℕ, binomWeight a b (m.1 + 1, m.2) *
        ‖((m.1 + 1 : ℕ) : ℝ)⁻¹ • conv β g (ds f) m‖ₑ
      ≤ ∑' m : ℕ × ℕ, ∑ p ∈ antidiagonal m, ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ *
          (binomWeight a b p.1 * ‖g p.1‖ₑ) *
          (binomWeight a b (p.2.1, p.2.2 + 1) * ‖f (p.2.1, p.2.2 + 1)‖ₑ) :=
        tsum_le_tsum fun m => it_conv_ds_pt a b hb β g f m
    _ = ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * (binomWeight a b m₁ * ‖g m₁‖ₑ) *
          (binomWeight a b (m₂.1, m₂.2 + 1) * ‖f (m₂.1, m₂.2 + 1)‖ₑ) :=
        tsum_antidiagonal (fun m₁ m₂ : ℕ × ℕ => ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ *
          (binomWeight a b m₁ * ‖g m₁‖ₑ) *
          (binomWeight a b (m₂.1, m₂.2 + 1) * ‖f (m₂.1, m₂.2 + 1)‖ₑ))
    _ = ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * (∑' m₁ : ℕ × ℕ, binomWeight a b m₁ * ‖g m₁‖ₑ) *
          ∑' m₂ : ℕ × ℕ, binomWeight a b (m₂.1, m₂.2 + 1) * ‖f (m₂.1, m₂.2 + 1)‖ₑ := by
        rw [show (∑' m₁, ∑' m₂ : ℕ × ℕ, ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ *
            (binomWeight a b m₁ * ‖g m₁‖ₑ) *
            (binomWeight a b (m₂.1, m₂.2 + 1) * ‖f (m₂.1, m₂.2 + 1)‖ₑ)) =
            ∑' m₁ : ℕ × ℕ, (((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * (binomWeight a b m₁ * ‖g m₁‖ₑ)) *
              ∑' m₂ : ℕ × ℕ, (binomWeight a b (m₂.1, m₂.2 + 1) *
                ‖f (m₂.1, m₂.2 + 1)‖ₑ) from
          tsum_congr fun m₁ => ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ ((a / b : ℝ≥0) : ℝ≥0∞) * ‖β‖ₑ * wnorm (binomWeight a b) g *
          wnorm (binomWeight a b) f :=
        mul_le_mul_right (tsum_comp_le_tsum_of_injective succ_snd_injective
          (fun m => binomWeight a b m * ‖f m‖ₑ)) _

/-- The weight inequality behind `wnorm_it_le`. -/
theorem binomWeight_it (a b : ℝ≥0) (j k : ℕ) :
    binomWeight a b (j + 1, k) * ((((j + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (a : ℝ≥0∞) * binomWeight a b (j, k) := by
  unfold binomWeight
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  simp only
  have hC : 0 < (j + k).choose j := Nat.choose_pos (by omega)
  have hC' : 0 < (j + 1 + k).choose (j + 1) := Nat.choose_pos (by omega)
  have e := Nat.add_one_mul_choose_eq (j + k) j
  have key : (j + k).choose j ≤ (j + 1) * (j + 1 + k).choose (j + 1) := by
    rw [show j + 1 + k = j + k + 1 by omega, mul_comm, ← e]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have pC : (0 : ℝ≥0) < (((j + k).choose j : ℕ) : ℝ≥0) := by exact_mod_cast hC
  have pC' : (0 : ℝ≥0) < (((j + 1 + k).choose (j + 1) : ℕ) : ℝ≥0) := by exact_mod_cast hC'
  have pn : (0 : ℝ≥0) < ((j + 1 : ℕ) : ℝ≥0) := by positivity
  have key' : (((j + k).choose j : ℕ) : ℝ≥0) ≤
      ((j + 1 : ℕ) : ℝ≥0) * (((j + 1 + k).choose (j + 1) : ℕ) : ℝ≥0) := by exact_mod_cast key
  calc a ^ (j + 1) * b ^ k * (((j + 1 + k).choose (j + 1) : ℕ) : ℝ≥0)⁻¹ *
        (((j + 1 : ℕ) : ℝ≥0))⁻¹
      = a * (a ^ j * b ^ k) * (((j + 1 : ℕ) : ℝ≥0) *
          (((j + 1 + k).choose (j + 1) : ℕ) : ℝ≥0))⁻¹ := by
        rw [mul_inv, pow_succ]
        ring
    _ ≤ a * (a ^ j * b ^ k) * (((j + k).choose j : ℕ) : ℝ≥0)⁻¹ := by
        gcongr
    _ = a * (a ^ j * b ^ k * (((j + k).choose j : ℕ) : ℝ≥0)⁻¹) := by ring

/-- The formal integral gains the factor a in the binomially weighted norm. -/
theorem wnorm_it_le (a b : ℝ≥0) (h : ℕ × ℕ → F) :
    wnorm (binomWeight a b) (it h) ≤ (a : ℝ≥0∞) * wnorm (binomWeight a b) h := by
  rw [wnorm_it]
  unfold wnorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  rw [eNorm_smul, enorm_natCast_inv]
  calc binomWeight a b (m.1 + 1, m.2) * (((((m.1 + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * ‖h m‖ₑ)
      = (binomWeight a b (m.1 + 1, m.2) * (((((m.1 + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞))) *
          ‖h m‖ₑ := (mul_assoc _ _ _).symm
    _ ≤ ((a : ℝ≥0∞) * binomWeight a b (m.1, m.2)) * ‖h m‖ₑ :=
        mul_le_mul_left (binomWeight_it a b m.1 m.2) _
    _ = (a : ℝ≥0∞) * (binomWeight a b m * ‖h m‖ₑ) := mul_assoc _ _ _


end DS

end QS
