module

public import QS.Lib.DoubleSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-! Sums of double series (`QS.DS.eval`): absolute convergence under the weight |t|ʲ|s|ᵏ
(`zw`), evaluation of Cauchy products, Cauchy powers and formal substitutions, termwise
derivatives, and analyticity of the sum. -/

@[expose] public section

open scoped ENNReal NNReal

namespace QS

namespace DS

open Finset

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable section

/-- The weight |t|ʲ|s|ᵏ of evaluation at z = (t, s). -/
def zw (z : ℝ × ℝ) (m : ℕ × ℕ) : ℝ≥0∞ := ‖z.1‖ₑ ^ m.1 * ‖z.2‖ₑ ^ m.2

/-- The isotropic weight rʲ⁺ᵏ. -/
def rw' (r : ℝ≥0) (m : ℕ × ℕ) : ℝ≥0∞ := (r : ℝ≥0∞) ^ (m.1 + m.2)

end

theorem zw_mul (z : ℝ × ℝ) (m₁ m₂ : ℕ × ℕ) : zw z (m₁ + m₂) ≤ zw z m₁ * zw z m₂ :=
  le_of_eq (by simp only [zw, Prod.fst_add, Prod.snd_add, pow_add]; ring)

theorem zw_zero (z : ℝ × ℝ) : zw z 0 ≤ 1 := by simp [zw]

theorem enorm_term (z : ℝ × ℝ) (f : ℕ × ℕ → F) (m : ℕ × ℕ) :
    ‖(z.1 ^ m.1 * z.2 ^ m.2) • f m‖ₑ = zw z m * ‖f m‖ₑ := by
  rw [eNorm_smul, eNorm_mul, eNorm_pow, eNorm_pow]
  rfl

theorem summable_eval [CompleteSpace F] {z : ℝ × ℝ} {f : ℕ × ℕ → F} (h : wnorm (zw z) f < ∞) :
    Summable (fun m : ℕ × ℕ => (z.1 ^ m.1 * z.2 ^ m.2) • f m) :=
  Summable.of_eNorm (by simp_rw [enorm_term]; exact h.ne)

theorem enorm_eval_le [CompleteSpace F] {z : ℝ × ℝ} {f : ℕ × ℕ → F} (h : wnorm (zw z) f < ∞) :
    ‖eval f z‖ₑ ≤ wnorm (zw z) f := by
  unfold eval wnorm
  simp_rw [← enorm_term]
  exact eNorm_tsum_le_tsum_eNorm

theorem eval_add [CompleteSpace F] {z : ℝ × ℝ} {f g : ℕ × ℕ → F} (hf : wnorm (zw z) f < ∞)
    (hg : wnorm (zw z) g < ∞) : eval (f + g) z = eval f z + eval g z := by
  unfold eval
  simp_rw [Pi.add_apply, smul_add]
  exact (summable_eval hf).tsum_add (summable_eval hg)

/-- Absolutely convergent sums over ℕ × ℕ × ℕ × ℕ regroup along antidiagonals. -/
theorem tsum_antidiagonal_eq [CompleteSpace F] (Φ : ℕ × ℕ → ℕ × ℕ → F)
    (h : ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ‖Φ m₁ m₂‖ₑ < ∞) :
    ∑' m : ℕ × ℕ, ∑ p ∈ antidiagonal m, Φ p.1 p.2 = ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, Φ m₁ m₂ := by
  set ψ : (ℕ × ℕ) × (ℕ × ℕ) → F := fun q => Φ q.1 q.2 with hψdef
  have hψ : Summable ψ := Summable.of_eNorm (by rw [tsum_prod']; exact h.ne)
  set e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ × ℕ)
  have hσ : Summable (ψ ∘ e) := e.summable_iff.2 hψ
  rw [← hψ.tsum_prod, ← e.tsum_eq, show (∑' c, ψ (e c)) = ∑' c, (ψ ∘ e) c from rfl,
    hσ.tsum_sigma' (fun b => Summable.of_finite)]
  refine tsum_congr fun m => ?_
  rw [← Finset.tsum_subtype]
  rfl

/-- The sum of a Cauchy product is the product of the sums. -/
theorem eval_conv [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] {z : ℝ × ℝ}
    (β : F →L[ℝ] G →L[ℝ] H) {f : ℕ × ℕ → F} {g : ℕ × ℕ → G} (hf : wnorm (zw z) f < ∞)
    (hg : wnorm (zw z) g < ∞) : eval (conv β f g) z = β (eval f z) (eval g z) := by
  have hsf := summable_eval hf
  have hsg := summable_eval hg
  set a := fun m : ℕ × ℕ => (z.1 ^ m.1 * z.2 ^ m.2) • f m with ha
  set b := fun m : ℕ × ℕ => (z.1 ^ m.1 * z.2 ^ m.2) • g m with hb
  have key : ∀ m : ℕ × ℕ, (z.1 ^ m.1 * z.2 ^ m.2) • conv β f g m =
      ∑ p ∈ antidiagonal m, β (a p.1) (b p.2) := by
    intro m
    unfold conv
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hm : p.1 + p.2 = m := mem_antidiagonal.1 hp
    simp only [ha, hb, map_smul, smul_apply, smul_smul]
    congr 1
    rw [← hm]
    simp only [Prod.fst_add, Prod.snd_add, pow_add]
    ring
  have hfin : ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ‖β (a m₁) (b m₂)‖ₑ < ∞ := by
    calc ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ‖β (a m₁) (b m₂)‖ₑ
        ≤ ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ‖β‖ₑ * ‖a m₁‖ₑ * ‖b m₂‖ₑ :=
          tsum_le_tsum fun _ => tsum_le_tsum fun _ => β.le_opENorm₂ _ _
      _ = ‖β‖ₑ * wnorm (zw z) f * wnorm (zw z) g := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, wnorm, ha, hb, enorm_term]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hf) hg
  unfold eval
  rw [tsum_congr key, tsum_antidiagonal_eq (fun m₁ m₂ => β (a m₁) (b m₂)) hfin]
  calc ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, β (a m₁) (b m₂)
      = ∑' m₁ : ℕ × ℕ, β (a m₁) (∑' m₂ : ℕ × ℕ, b m₂) :=
        tsum_congr fun m₁ => ((β (a m₁)).map_tsum hsg).symm
    _ = (∑' m₁ : ℕ × ℕ, β (a m₁)) (∑' m₂ : ℕ × ℕ, b m₂) :=
        ((ContinuousLinearMap.apply ℝ H (∑' m₂ : ℕ × ℕ, b m₂)).map_tsum (β.summable hsf)).symm
    _ = β (∑' m₁ : ℕ × ℕ, a m₁) (∑' m₂ : ℕ × ℕ, b m₂) := by rw [β.map_tsum hsf]

theorem enorm_curryLeft_le {n : ℕ} (φ : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => F) G)
    (y : F) : ‖φ.curryLeft y‖ₑ ≤ ‖φ‖ₑ * ‖y‖ₑ := by
  refine (φ.curryLeft.le_opENorm y).trans ?_
  gcongr
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    coe_nnNorm, coe_nnNorm, ContinuousMultilinearMap.curryLeft_norm]

theorem mpow_zero_left (n : ℕ) (x : ℕ × ℕ → F) :
    mpow n (0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) x = 0 := by
  induction n with
  | zero => funext m; simp [mpow]
  | succ n ih =>
    funext m
    simp only [mpow, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have e : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => F) G).curryLeft (x p.1) =
        0 := by
      ext v
      simp [ContinuousMultilinearMap.curryLeft_apply]
    rw [e, ih]
    rfl

/-- Without a constant term, the n-th Cauchy power starts in total degree n. -/
theorem mpow_eq_zero_of_lt {x : ℕ × ℕ → F} (hx0 : x 0 = 0) (n : ℕ)
    (φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) {m : ℕ × ℕ}
    (hm : m.1 + m.2 < n) : mpow n φ x m = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    simp only [mpow]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := mem_antidiagonal.1 hp
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    by_cases hp1 : p.1 = 0
    · rw [hp1, hx0, map_zero, mpow_zero_left]
      rfl
    · have : p.1.1 + p.1.2 ≠ 0 := by
        intro h0
        exact hp1 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))
      exact ih _ (by omega)

/-- The sum of a Cauchy power is the multilinear map at the sum. -/
theorem eval_mpow [CompleteSpace F] [CompleteSpace G] {z : ℝ × ℝ} {x : ℕ × ℕ → F}
    (hx : wnorm (zw z) x < ∞) (n : ℕ) (φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => F) G) :
    eval (mpow n φ x) z = φ (fun _ => eval x z) := by
  induction n with
  | zero =>
    unfold eval
    rw [tsum_eq_single 0 (fun m hm => by simp [mpow, hm])]
    simp only [mpow, ↓reduceIte, Prod.fst_zero, Prod.snd_zero, pow_zero, mul_one, one_smul]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    have hsx := summable_eval hx
    set N := wnorm (zw z) x with hN
    -- the inner series
    have hin : ∀ m₁, wnorm (zw z) (mpow n (φ.curryLeft (x m₁)) x) ≤ ‖φ‖ₑ * ‖x m₁‖ₑ * N ^ n :=
      fun m₁ => (wnorm_mpow_le (zw_mul z) (zw_zero z) n _ x).trans
        (by gcongr; exact enorm_curryLeft_le φ (x m₁))
    have hinf : ∀ m₁, wnorm (zw z) (mpow n (φ.curryLeft (x m₁)) x) < ∞ := fun m₁ =>
      (hin m₁).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
        (ENNReal.pow_lt_top hx))
    set Φ : ℕ × ℕ → ℕ × ℕ → G := fun m₁ m₂ => (z.1 ^ m₁.1 * z.2 ^ m₁.2) •
      ((z.1 ^ m₂.1 * z.2 ^ m₂.2) • mpow n (φ.curryLeft (x m₁)) x m₂) with hΦ
    have key : ∀ m : ℕ × ℕ, (z.1 ^ m.1 * z.2 ^ m.2) • mpow (n + 1) φ x m =
        ∑ p ∈ antidiagonal m, Φ p.1 p.2 := by
      intro m
      simp only [mpow]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hm : p.1 + p.2 = m := mem_antidiagonal.1 hp
      simp only [hΦ, smul_smul]
      congr 1
      rw [← hm]
      simp only [Prod.fst_add, Prod.snd_add, pow_add]
      ring
    have hfin : ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ‖Φ m₁ m₂‖ₑ < ∞ := by
      calc ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, ‖Φ m₁ m₂‖ₑ
          = ∑' m₁ : ℕ × ℕ, zw z m₁ * wnorm (zw z) (mpow n (φ.curryLeft (x m₁)) x) := by
            refine tsum_congr fun m₁ => ?_
            simp only [hΦ, wnorm]
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun m₂ => ?_
            rw [eNorm_smul, enorm_term]
            simp only [zw, eNorm_mul, eNorm_pow]
        _ ≤ ∑' m₁ : ℕ × ℕ, (‖φ‖ₑ * N ^ n) * (zw z m₁ * ‖x m₁‖ₑ) := by
            refine tsum_le_tsum fun m₁ => ?_
            calc zw z m₁ * wnorm (zw z) (mpow n (φ.curryLeft (x m₁)) x)
                ≤ zw z m₁ * (‖φ‖ₑ * ‖x m₁‖ₑ * N ^ n) := mul_le_mul_right (hin m₁) _
              _ = _ := by ring
        _ = ‖φ‖ₑ * N ^ n * N := by rw [ENNReal.tsum_mul_left]; rfl
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top (ENNReal.pow_lt_top hx)) hx
    set L : F →L[ℝ] G := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => F) G
      (fun _ => eval x z)).comp φ.curryLeft with hL
    unfold eval
    rw [tsum_congr key, tsum_antidiagonal_eq Φ hfin]
    calc ∑' m₁ : ℕ × ℕ, ∑' m₂ : ℕ × ℕ, Φ m₁ m₂
        = ∑' m₁ : ℕ × ℕ, L ((z.1 ^ m₁.1 * z.2 ^ m₁.2) • x m₁) := by
          refine tsum_congr fun m₁ => ?_
          simp only [hΦ]
          rw [(summable_eval (hinf m₁)).tsum_const_smul]
          have := ih (φ.curryLeft (x m₁))
          unfold eval at this
          rw [this, map_smul]
          rfl
      _ = L (∑' m₁ : ℕ × ℕ, (z.1 ^ m₁.1 * z.2 ^ m₁.2) • x m₁) := (L.map_tsum hsx).symm
      _ = φ (fun _ => ∑' m : ℕ × ℕ, (z.1 ^ m.1 * z.2 ^ m.2) • x m) := by
          simp only [hL, ContinuousLinearMap.coe_comp, Function.comp_apply,
            ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply]
          congr 1
          exact Fin.cons_self_tail (fun _ : Fin (n + 1) => eval x z)

/-- The sum of a formal substitution is the power series at the sum. -/
theorem eval_subst [CompleteSpace F] [CompleteSpace G] {z : ℝ × ℝ} {x : ℕ × ℕ → F}
    (hx0 : x 0 = 0) (hx : wnorm (zw z) x < ∞) {p : FormalMultilinearSeries ℝ F G}
    (hp : ∑' n, ‖p n‖ₑ * wnorm (zw z) x ^ n < ∞) :
    HasSum (fun n => p n (fun _ => eval x z)) (eval (subst p x) z) := by
  set ψ : ℕ × (ℕ × ℕ) → G := fun q => (z.1 ^ q.2.1 * z.2 ^ q.2.2) • mpow q.1 (p q.1) x q.2
    with hψdef
  have hψ : Summable ψ := by
    refine Summable.of_eNorm (ne_of_lt (lt_of_le_of_lt ?_ hp))
    rw [tsum_prod']
    refine tsum_le_tsum fun n => ?_
    calc ∑' m : ℕ × ℕ, ‖ψ (n, m)‖ₑ = wnorm (zw z) (mpow n (p n) x) :=
          tsum_congr fun m => enorm_term z (mpow n (p n) x) m
      _ ≤ _ := wnorm_mpow_le (zw_mul z) (zw_zero z) n (p n) x
  have h1 : HasSum (fun n => ∑' m : ℕ × ℕ, ψ (n, m)) (∑' q, ψ q) :=
    hψ.hasSum.prod_fiberwise fun n => (hψ.prod_factor n).hasSum
  have hψ' : HasSum (ψ ∘ Equiv.prodComm (ℕ × ℕ) ℕ) (∑' q, ψ q) :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).hasSum_iff.2 hψ.hasSum
  have h2 : HasSum (fun m : ℕ × ℕ => ∑' n : ℕ, ψ (n, m)) (∑' q, ψ q) :=
    hψ'.prod_fiberwise fun m => ((hψ'.summable).prod_factor m).hasSum
  have h3 : ∀ m : ℕ × ℕ, ∑' n : ℕ, ψ (n, m) = (z.1 ^ m.1 * z.2 ^ m.2) • subst p x m := by
    intro m
    rw [tsum_eq_sum (s := range (m.1 + m.2 + 1)) fun n hn => by
      have : m.1 + m.2 < n := by simp only [mem_range, not_lt] at hn; omega
      simp only [hψdef]
      rw [mpow_eq_zero_of_lt hx0 n (p n) this, smul_zero]]
    rw [subst, smul_sum]
  have h4 : ∑' q, ψ q = eval (subst p x) z := by
    rw [← h2.tsum_eq]
    exact tsum_congr h3
  have h5 : ∀ n, ∑' m : ℕ × ℕ, ψ (n, m) = p n (fun _ => eval x z) := fun n =>
    eval_mpow hx n (p n)
  rw [← h4]
  simp_rw [← h5]
  exact h1

theorem zw_le_rw' {z : ℝ × ℝ} {ρ : ℝ≥0} (ht : ‖z.1‖ₑ ≤ ρ) (hs : ‖z.2‖ₑ ≤ ρ) (m : ℕ × ℕ) :
    zw z m ≤ rw' ρ m := by
  unfold zw rw'
  rw [pow_add]
  gcongr

theorem succ_mul_pow_le {ρ r : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ r) (n : ℕ) :
    ((n : ℝ) + 1) * ρ ^ n * (r - ρ) ≤ r ^ (n + 1) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h1 : ρ ^ (n + 1) ≤ r ^ (n + 1) := pow_le_pow_left₀ h0 h _
    have h2 : 0 ≤ r - ρ := by linarith
    have h3 : 0 ≤ ρ ^ n := pow_nonneg h0 n
    calc ((↑(n + 1) : ℝ) + 1) * ρ ^ (n + 1) * (r - ρ)
        = ρ * (((n : ℝ) + 1) * ρ ^ n * (r - ρ)) + ρ ^ (n + 1) * (r - ρ) := by push_cast; ring
      _ ≤ ρ * r ^ (n + 1) + r ^ (n + 1) * (r - ρ) := by gcongr
      _ = r ^ (n + 1 + 1) := by ring

theorem wnorm_mono' {w w' : ℕ × ℕ → ℝ≥0∞} (h : ∀ m, w m ≤ w' m) (f : ℕ × ℕ → F) :
    wnorm w f ≤ wnorm w' f :=
  tsum_le_tsum fun m => mul_le_mul_left (h m) _

theorem summable_of_wnorm {r : ℝ≥0} {f : ℕ × ℕ → F} (hf : wnorm (rw' r) f < ∞) :
    Summable (fun m : ℕ × ℕ => (r : ℝ) ^ (m.1 + m.2) * ‖f m‖) := by
  have h : ∑' m : ℕ × ℕ, ‖((r : ℝ) ^ (m.1 + m.2)) • f m‖ₑ ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq (tsum_congr fun m => ?_)) hf)
    rw [eNorm_smul, eNorm_pow]
    unfold rw'
    congr 2
    rw [Real.eNorm_of_nonneg r.coe_nonneg]
    simp
  have := tsum_eNorm_ne_top_iff_summable_norm.1 h
  refine this.congr fun m => ?_
  rw [norm_smul, norm_pow, Real.norm_of_nonneg r.coe_nonneg]


/-- The formal s-derivative converges on every smaller square. -/
theorem wnorm_ds_lt {r ρ : ℝ≥0} (hρ : ρ < r) {f : ℕ × ℕ → F} (hf : wnorm (rw' r) f < ∞) :
    wnorm (rw' ρ) (ds f) < ∞ := by
  have hS := summable_of_wnorm hf
  have hinj : Function.Injective (fun m : ℕ × ℕ => (m.1, m.2 + 1)) := fun m m' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)
  have hS' := (hS.comp_injective hinj).mul_left (((r : ℝ) - ρ)⁻¹)
  have hρr : (ρ : ℝ) < r := by exact_mod_cast hρ
  have hsum : Summable (fun m : ℕ × ℕ => ‖((ρ : ℝ) ^ (m.1 + m.2)) • ds f m‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hS'
    obtain ⟨j, k⟩ := m
    simp only [DS.ds, Function.comp_apply]
    rw [norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg
      (by positivity)]
    have h1 : (ρ : ℝ) ^ j ≤ (r : ℝ) ^ j := pow_le_pow_left₀ ρ.coe_nonneg hρr.le j
    have h2 : ((k + 1 : ℕ) : ℝ) * (ρ : ℝ) ^ k ≤ ((r : ℝ) - ρ)⁻¹ * (r : ℝ) ^ (k + 1) := by
      rw [le_inv_mul_iff₀ (by linarith)]
      have := succ_mul_pow_le ρ.coe_nonneg hρr.le k
      push_cast
      linarith
    calc (ρ : ℝ) ^ (j + k) * (((k + 1 : ℕ) : ℝ) * ‖f (j, k + 1)‖)
        = (ρ : ℝ) ^ j * (((k + 1 : ℕ) : ℝ) * (ρ : ℝ) ^ k) * ‖f (j, k + 1)‖ := by ring
      _ ≤ (r : ℝ) ^ j * (((r : ℝ) - ρ)⁻¹ * (r : ℝ) ^ (k + 1)) * ‖f (j, k + 1)‖ := by gcongr
      _ = ((r : ℝ) - ρ)⁻¹ * ((r : ℝ) ^ (j + (k + 1)) * ‖f (j, k + 1)‖) := by ring
  have := tsum_eNorm_ne_top_iff_summable_norm.2 hsum
  refine lt_of_le_of_lt (le_of_eq ?_) (lt_top_iff_ne_top.2 this)
  unfold wnorm
  refine tsum_congr fun m => ?_
  rw [eNorm_smul, eNorm_pow, Real.eNorm_of_nonneg ρ.coe_nonneg]
  unfold rw'
  simp

/-- Termwise differentiation in s. -/
theorem hasDerivAt_eval_snd [CompleteSpace F] {r : ℝ≥0} {f : ℕ × ℕ → F}
    (hf : wnorm (rw' r) f < ∞) {t s : ℝ} (ht : |t| < r) (hs : |s| < r) :
    HasDerivAt (fun s => eval f (t, s)) (eval (ds f) (t, s)) s := by
  set ρ : ℝ := (max |t| |s| + r) / 2 with hρ
  have hmx : max |t| |s| < r := max_lt ht hs
  have hρ0 : 0 ≤ ρ := by rw [hρ]; have := le_max_left |t| |s|; positivity
  have htρ : |t| < ρ := by rw [hρ]; linarith [le_max_left |t| |s|]
  have hsρ : |s| < ρ := by rw [hρ]; linarith [le_max_right |t| |s|]
  have hρr : ρ < r := by rw [hρ]; linarith
  have hS := summable_of_wnorm hf
  set g : ℕ × ℕ → ℝ → F := fun m y => (t ^ m.1 * y ^ m.2) • f m with hg
  set g' : ℕ × ℕ → ℝ → F := fun m y => (t ^ m.1 * ((m.2 : ℝ) * y ^ (m.2 - 1))) • f m with hg'
  set u : ℕ × ℕ → ℝ := fun m => |t| ^ m.1 * ((m.2 : ℝ) * ρ ^ (m.2 - 1)) * ‖f m‖ with hudef
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (hS.mul_left ((r - ρ)⁻¹))
    obtain ⟨j, _ | k⟩ := m
    · simp only [hudef, CharP.cast_eq_zero, zero_mul, mul_zero]
      positivity
    · simp only [hudef]
      have h1 : |t| ^ j ≤ (r : ℝ) ^ j := pow_le_pow_left₀ (abs_nonneg t) ht.le j
      have h2 : ((k + 1 : ℕ) : ℝ) * ρ ^ k ≤ (r - ρ)⁻¹ * (r : ℝ) ^ (k + 1) := by
        rw [le_inv_mul_iff₀ (by linarith)]
        have := succ_mul_pow_le hρ0 hρr.le k
        push_cast
        linarith
      calc |t| ^ j * (((k + 1 : ℕ) : ℝ) * ρ ^ (k + 1 - 1)) * ‖f (j, k + 1)‖
          ≤ (r : ℝ) ^ j * ((r - ρ)⁻¹ * (r : ℝ) ^ (k + 1)) * ‖f (j, k + 1)‖ := by
            rw [Nat.add_sub_cancel]
            gcongr
        _ = (r - ρ)⁻¹ * ((r : ℝ) ^ ((j, k + 1).1 + (j, k + 1).2) * ‖f (j, k + 1)‖) := by
            simp only [pow_add]
            ring
  have hmem : s ∈ Set.Ioo (-ρ) ρ := abs_lt.1 hsρ
  have hzt : ‖t‖ₑ ≤ r := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hzs : ‖s‖ₑ ≤ r := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hs.le
  have hg0 : Summable fun m => g m s :=
    summable_eval (z := (t, s)) ((wnorm_mono' (zw_le_rw' hzt hzs) f).trans_lt hf)
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    isPreconnected_Ioo (fun m y _ => ((hasDerivAt_pow m.2 y).const_mul (t ^ m.1)).smul_const (f m))
    (fun m y hy => by
      simp only [hg', hudef]
      rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        Nat.abs_cast]
      have : |y| ≤ ρ := (abs_lt.2 hy).le
      have : ‖y‖ ≤ ρ := by rw [Real.norm_eq_abs]; exact (abs_lt.2 hy).le
      gcongr) hmem hg0 hmem
  have hsupp : Function.support (fun m => g' m s) ⊆
      Set.range (fun m : ℕ × ℕ => (m.1, m.2 + 1)) := by
    rintro ⟨j, _ | k⟩ hm
    · simp [hg'] at hm
    · exact ⟨(j, k), rfl⟩
  have hinj : Function.Injective (fun m : ℕ × ℕ => (m.1, m.2 + 1)) := fun m m' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)
  have hval : ∑' m, g' m s = eval (ds f) (t, s) := by
    rw [← hinj.tsum_eq hsupp]
    unfold eval
    refine tsum_congr fun m => ?_
    simp only [hg', DS.ds, smul_smul, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring
  rw [← hval]
  exact hd

/-- Termwise differentiation in t. -/
theorem hasDerivAt_eval_fst [CompleteSpace F] {r : ℝ≥0} {f : ℕ × ℕ → F}
    (hf : wnorm (rw' r) f < ∞) {t s : ℝ} (ht : |t| < r) (hs : |s| < r) :
    HasDerivAt (fun t => eval f (t, s)) (eval (dt f) (t, s)) t := by
  set ρ : ℝ := (max |t| |s| + r) / 2 with hρ
  have hmx : max |t| |s| < r := max_lt ht hs
  have hρ0 : 0 ≤ ρ := by rw [hρ]; have := le_max_left |t| |s|; positivity
  have htρ : |t| < ρ := by rw [hρ]; linarith [le_max_left |t| |s|]
  have hρr : ρ < r := by rw [hρ]; linarith
  have hS := summable_of_wnorm hf
  set g : ℕ × ℕ → ℝ → F := fun m y => (y ^ m.1 * s ^ m.2) • f m with hg
  set g' : ℕ × ℕ → ℝ → F := fun m y => ((m.1 : ℝ) * y ^ (m.1 - 1) * s ^ m.2) • f m with hg'
  set u : ℕ × ℕ → ℝ := fun m => ((m.1 : ℝ) * ρ ^ (m.1 - 1)) * |s| ^ m.2 * ‖f m‖ with hudef
  have hu : Summable u := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (hS.mul_left ((r - ρ)⁻¹))
    obtain ⟨_ | j, k⟩ := m
    · simp only [hudef, CharP.cast_eq_zero, zero_mul]
      positivity
    · simp only [hudef]
      have h1 : |s| ^ k ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg s) hs.le k
      have h2 : ((j + 1 : ℕ) : ℝ) * ρ ^ j ≤ (r - ρ)⁻¹ * (r : ℝ) ^ (j + 1) := by
        rw [le_inv_mul_iff₀ (by linarith)]
        have := succ_mul_pow_le hρ0 hρr.le j
        push_cast
        linarith
      calc ((j + 1 : ℕ) : ℝ) * ρ ^ (j + 1 - 1) * |s| ^ k * ‖f (j + 1, k)‖
          ≤ ((r - ρ)⁻¹ * (r : ℝ) ^ (j + 1)) * (r : ℝ) ^ k * ‖f (j + 1, k)‖ := by
            rw [Nat.add_sub_cancel]
            gcongr
        _ = (r - ρ)⁻¹ * ((r : ℝ) ^ ((j + 1, k).1 + (j + 1, k).2) * ‖f (j + 1, k)‖) := by
            simp only [pow_add]
            ring
  have hmem : t ∈ Set.Ioo (-ρ) ρ := abs_lt.1 htρ
  have hzt : ‖t‖ₑ ≤ r := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ht.le
  have hzs : ‖s‖ₑ ≤ r := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hs.le
  have hg0 : Summable fun m => g m t :=
    summable_eval (z := (t, s)) ((wnorm_mono' (zw_le_rw' hzt hzs) f).trans_lt hf)
  have hd := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    isPreconnected_Ioo (fun m y _ => ((hasDerivAt_pow m.1 y).mul_const (s ^ m.2)).smul_const (f m))
    (fun m y hy => by
      simp only [hg', hudef]
      rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        Nat.abs_cast]
      have : |y| ≤ ρ := (abs_lt.2 hy).le
      have : ‖y‖ ≤ ρ := by rw [Real.norm_eq_abs]; exact (abs_lt.2 hy).le
      have : ‖s‖ ≤ |s| := (Real.norm_eq_abs s).le
      gcongr) hmem hg0 hmem
  have hsupp : Function.support (fun m => g' m t) ⊆
      Set.range (fun m : ℕ × ℕ => (m.1 + 1, m.2)) := by
    rintro ⟨_ | j, k⟩ hm
    · simp [hg'] at hm
    · exact ⟨(j, k), rfl⟩
  have hinj : Function.Injective (fun m : ℕ × ℕ => (m.1 + 1, m.2)) := fun m m' e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  have hval : ∑' m, g' m t = eval (dt f) (t, s) := by
    rw [← hinj.tsum_eq hsupp]
    unfold eval
    refine tsum_congr fun m => ?_
    simp only [hg', DS.dt, smul_smul, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring
  rw [← hval]
  exact hd

noncomputable section

/-- The monomial tʲ sⁿ⁻ʲ as a continuous multilinear map in n arguments. -/
def monoML (n j : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
    (fun i => if (i : ℕ) < j then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The power series of a double series, grouped by total degree. -/
def evalSeries (f : ℕ × ℕ → F) : FormalMultilinearSeries ℝ (ℝ × ℝ) F :=
  fun n => ∑ p ∈ antidiagonal n, (monoML n p.1).smulRight (f p)

end

theorem monoML_apply {n j : ℕ} (h : j ≤ n) (y : ℝ × ℝ) :
    monoML n j (fun _ => y) = y.1 ^ j * y.2 ^ (n - j) := by
  simp only [monoML, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  rw [Fin.prod_univ_eq_prod_range (fun i => (if i < j then ContinuousLinearMap.fst ℝ ℝ ℝ
    else ContinuousLinearMap.snd ℝ ℝ ℝ) y) n, ← prod_range_mul_prod_Ico _ h]
  congr 1
  · rw [prod_congr rfl (g := fun _ => y.1), prod_const, card_range]
    intro i hi
    simp only [mem_range.1 hi, ↓reduceIte]
    rfl
  · rw [prod_congr rfl (g := fun _ => y.2), prod_const, Nat.card_Ico]
    intro i hi
    have hij : ¬ i < j := by have := (mem_Ico.1 hi).1; omega
    simp only [hij, ↓reduceIte]
    rfl

theorem evalSeries_apply (f : ℕ × ℕ → F) (n : ℕ) (y : ℝ × ℝ) :
    evalSeries f n (fun _ => y) = ∑ p ∈ antidiagonal n, (y.1 ^ p.1 * y.2 ^ p.2) • f p := by
  simp only [evalSeries, _root_.sum_apply, ContinuousMultilinearMap.smulRight_apply]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.1 hp
  rw [monoML_apply (by omega)]
  congr 3
  omega

theorem norm_monoML_le (n j : ℕ) : ‖monoML n j‖ ≤ 1 := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ ≤ 1 :=
    ContinuousMultilinearMap.norm_mkPiAlgebraFin_le.trans (by simp)
  have h2 : ∏ i : Fin n, ‖(if (i : ℕ) < j then ContinuousLinearMap.fst ℝ ℝ ℝ
      else ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 := by
    refine prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    split_ifs
    · exact ContinuousLinearMap.norm_fst_le ..
    · exact ContinuousLinearMap.norm_snd_le ..
  simpa using mul_le_mul h1 h2 (by positivity) zero_le_one

theorem norm_evalSeries_le (f : ℕ × ℕ → F) (n : ℕ) :
    ‖evalSeries f n‖ ≤ ∑ p ∈ antidiagonal n, ‖f p‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [ContinuousMultilinearMap.norm_smulRight]
  calc ‖monoML n p.1‖ * ‖f p‖ ≤ 1 * ‖f p‖ := by gcongr; exact norm_monoML_le n p.1
    _ = ‖f p‖ := one_mul _

theorem le_radius_evalSeries {r : ℝ≥0} {f : ℕ × ℕ → F} (hf : wnorm (rw' r) f < ∞) :
    (r : ℝ≥0∞) ≤ (evalSeries f).radius := by
  have hS := summable_of_wnorm hf
  refine (evalSeries f).le_radius_of_bound (∑' m : ℕ × ℕ, (r : ℝ) ^ (m.1 + m.2) * ‖f m‖)
    fun n => ?_
  calc ‖evalSeries f n‖ * (r : ℝ) ^ n ≤ (∑ p ∈ antidiagonal n, ‖f p‖) * (r : ℝ) ^ n := by
        gcongr; exact norm_evalSeries_le f n
    _ = ∑ p ∈ antidiagonal n, (r : ℝ) ^ (p.1 + p.2) * ‖f p‖ := by
        rw [sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [mem_antidiagonal.1 hp, mul_comm]
    _ ≤ _ := hS.sum_le_tsum _ fun m _ => by positivity

theorem hasFPowerSeriesOnBall_eval [CompleteSpace F] {r : ℝ≥0} (hr : 0 < r) {f : ℕ × ℕ → F}
    (hf : wnorm (rw' r) f < ∞) :
    HasFPowerSeriesOnBall (eval f) (evalSeries f) 0 r where
  r_le := le_radius_evalSeries hf
  r_pos := by exact_mod_cast hr
  hasSum := by
    intro y hy
    rw [zero_add]
    have hy' := mem_eball_zero_iff.1 hy
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, Prod.nnNorm_def] at hy'
    have h1 : ‖y.1‖ₑ ≤ r := by
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.2 ((le_max_left _ _).trans hy'.le)
    have h2 : ‖y.2‖ₑ ≤ r := by
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.2 ((le_max_right _ _).trans hy'.le)
    have hw : wnorm (zw y) f < ∞ := lt_of_le_of_lt (wnorm_mono' (zw_le_rw' h1 h2) f) hf
    set g : ℕ × ℕ → F := fun m => (y.1 ^ m.1 * y.2 ^ m.2) • f m with hg
    have hgs : Summable g := summable_eval hw
    set e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
    have hσ : HasSum (g ∘ e) (eval f y) := e.hasSum_iff.2 hgs.hasSum
    simp_rw [evalSeries_apply]
    refine hσ.sigma fun n => ?_
    have := hasSum_fintype (fun c : antidiagonal n => g c)
    rw [Finset.sum_coe_sort] at this
    exact this

/-- The sum of a double series converging at radius r is analytic on the square of side r. -/
theorem analyticAt_eval [CompleteSpace F] {r : ℝ≥0} {f : ℕ × ℕ → F}
    (hf : wnorm (rw' r) f < ∞) {t s : ℝ} (ht : |t| < r) (hs : |s| < r) :
    AnalyticAt ℝ (eval f) (t, s) := by
  have hr : 0 < r := by
    have : (0 : ℝ) < r := lt_of_le_of_lt (abs_nonneg t) ht
    exact_mod_cast this
  refine (hasFPowerSeriesOnBall_eval hr hf).analyticAt_of_mem (mem_eball_zero_iff.2 ?_)
  rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, Prod.nnNorm_def, max_lt_iff, ← NNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨ht, hs⟩

end DS

end QS
