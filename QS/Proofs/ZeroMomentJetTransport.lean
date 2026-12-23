module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Transport of the diagonal fourth jet along the variational equation.

Directional derivatives `∂_a F = dF(·) a` of scalar functions in constant directions commute on
an open set where `F` is smooth (symmetry of second derivatives only), and iterated derivatives
are words in them (`iteratedFDeriv_eqOn_dirWord`). With `b = B x`, `A = DB(x)`, `w = A v`:
* the curve derivative of `D⁴Ψ(η)(ξ⁴)` is `∂_b ∂_v⁴ Ψ + Σ (words with one ∂_w)`, which equals
  `∂_v⁴ ∂_b Ψ + 4 ∂_v³ ∂_w Ψ` at `x`;
* `∂_b Ψ = -dΨ(B - b)` near `x` (`dΨ(B) = 0`); split `B - b = A(· - x) + β₂`. The part with
  `β₂` has vanishing fourth jet at `x` by the Leibniz bound (`D^{≤2}(dΨ)(x) = 0`,
  `β₂(x) = 0`, `Dβ₂(x) = 0`), and `∂_v⁴` of `dΨ(A(· - x))` is `4 ∂_v³ ∂_w Ψ` at `x` by the
  Leibniz rule with a linear factor (`iterate_dirDeriv_lin`). -/

public section

namespace QS.ZeroMoment

open scoped ContDiff
open Set

variable {W : Set E3}

/-- The derivative of a scalar function in a constant direction. -/
noncomputable def dirDeriv (v : E3) (F : E3 → ℝ) : E3 → ℝ := fun z => fderiv ℝ F z v

/-- Words in directional derivatives, outermost first. -/
noncomputable def dirWord : (n : ℕ) → (Fin n → E3) → (E3 → ℝ) → E3 → ℝ
  | 0, _, F => F
  | n + 1, m, F => dirDeriv (m 0) (dirWord n (Fin.tail m) F)

theorem dirWord_const (v : E3) (F : E3 → ℝ) (n : ℕ) :
    dirWord n (fun _ => v) F = (dirDeriv v)^[n] F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem contDiffOn_dirDeriv (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W) (v : E3) :
    ContDiffOn ℝ ∞ (dirDeriv v F) W :=
  (hF.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_iterate_dirDeriv (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    (v : E3) (k : ℕ) : ContDiffOn ℝ ∞ ((dirDeriv v)^[k] F) W := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_dirDeriv hW ih v

theorem differentiableAt_of_contDiffOn' (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    {z : E3} (hz : z ∈ W) : DifferentiableAt ℝ F z :=
  (hF.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)

theorem dirDeriv_congr (hW : IsOpen W) {F G : E3 → ℝ} (h : EqOn F G W) (v : E3) :
    EqOn (dirDeriv v F) (dirDeriv v G) W := fun z hz => by
  simp only [dirDeriv]
  rw [(Filter.eventuallyEq_of_mem (hW.mem_nhds hz) h).fderiv_eq]

theorem iterate_dirDeriv_congr (hW : IsOpen W) {F G : E3 → ℝ} (h : EqOn F G W) (v : E3)
    (k : ℕ) : EqOn ((dirDeriv v)^[k] F) ((dirDeriv v)^[k] G) W := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact dirDeriv_congr hW ih v

/-- `d(∂_c F)(z) a = d²F(z) a c`. -/
theorem fderiv_dirDeriv {F : E3 → ℝ} {z : E3} (hd : DifferentiableAt ℝ (fderiv ℝ F) z)
    (a c : E3) : fderiv ℝ (dirDeriv c F) z a = fderiv ℝ (fderiv ℝ F) z a c := by
  have h := (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp z hd.hasFDerivAt
  rw [show dirDeriv c F = (ContinuousLinearMap.apply ℝ ℝ c) ∘ fderiv ℝ F from rfl, h.fderiv]
  rfl

theorem differentiableAt_fderiv_of_contDiffOn (hW : IsOpen W) {F : E3 → ℝ}
    (hF : ContDiffOn ℝ ∞ F W) {z : E3} (hz : z ∈ W) : DifferentiableAt ℝ (fderiv ℝ F) z :=
  ((hF.contDiffAt (hW.mem_nhds hz)).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)

theorem dirDeriv_comm (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W) (a c : E3) :
    EqOn (dirDeriv a (dirDeriv c F)) (dirDeriv c (dirDeriv a F)) W := fun z hz => by
  have hFz : ContDiffAt ℝ ∞ F z := hF.contDiffAt (hW.mem_nhds hz)
  have hd := differentiableAt_fderiv_of_contDiffOn hW hF hz
  show fderiv ℝ (dirDeriv c F) z a = fderiv ℝ (dirDeriv a F) z c
  rw [fderiv_dirDeriv hd, fderiv_dirDeriv hd]
  exact hFz.isSymmSndFDerivAt (by simp) a c

theorem dirDeriv_comm_iterate (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    (a v : E3) (k : ℕ) :
    EqOn (dirDeriv a ((dirDeriv v)^[k] F)) ((dirDeriv v)^[k] (dirDeriv a F)) W := by
  induction k with
  | zero => intro z _; rfl
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      dirDeriv_comm hW (contDiffOn_iterate_dirDeriv hW hF v k) a v hz]
    exact dirDeriv_congr hW ih v hz

theorem dirDeriv_add {F G : E3 → ℝ} {z : E3} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) (v : E3) :
    dirDeriv v (fun y => F y + G y) z = dirDeriv v F z + dirDeriv v G z := by
  change fderiv ℝ (F + G) z v = fderiv ℝ F z v + fderiv ℝ G z v
  rw [(hF.hasFDerivAt.add hG.hasFDerivAt).fderiv]
  rfl

theorem dirDeriv_const_mul {F : E3 → ℝ} {z : E3} (hF : DifferentiableAt ℝ F z) (c : ℝ)
    (v : E3) : dirDeriv v (fun y => c * F y) z = c * dirDeriv v F z := by
  simp only [dirDeriv]
  rw [fderiv_const_mul hF c]
  rfl

theorem iterate_dirDeriv_neg (F : E3 → ℝ) (v : E3) (k : ℕ) :
    (dirDeriv v)^[k] (fun y => -F y) = fun y => -((dirDeriv v)^[k] F y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext y
    change fderiv ℝ (-((dirDeriv v)^[k] F)) y v = _
    rw [fderiv_neg]
    rfl

theorem iterate_dirDeriv_add (hW : IsOpen W) {F G : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    (hG : ContDiffOn ℝ ∞ G W) (v : E3) (k : ℕ) :
    EqOn ((dirDeriv v)^[k] (fun y => F y + G y))
      (fun y => (dirDeriv v)^[k] F y + (dirDeriv v)^[k] G y) W := by
  induction k with
  | zero => intro z _; rfl
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', dirDeriv_congr hW ih v hz]
    exact dirDeriv_add
      (differentiableAt_of_contDiffOn' hW (contDiffOn_iterate_dirDeriv hW hF v k) hz)
      (differentiableAt_of_contDiffOn' hW (contDiffOn_iterate_dirDeriv hW hG v k) hz) v

/-- Iterated derivatives are words in directional derivatives. -/
theorem iteratedFDeriv_eqOn_dirWord (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    (n : ℕ) (m : Fin n → E3) : EqOn (fun z => iteratedFDeriv ℝ n F z m) (dirWord n m F) W := by
  induction n with
  | zero =>
    intro z _
    simp [dirWord]
  | succ n ih =>
    intro z hz
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) z :=
      ((hF.contDiffAt (hW.mem_nhds hz)).iteratedFDeriv_right (m := 1) (i := n)
        (by simp)).differentiableAt (by simp)
    show iteratedFDeriv ℝ (n + 1) F z m = dirDeriv (m 0) (dirWord n (Fin.tail m) F) z
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply hd]
    exact dirDeriv_congr hW (ih (Fin.tail m)) (m 0) hz

/-- The Leibniz rule with a linear factor: for `L G = dG(·)(A(· - x))`,
`∂_v (L F) = L (∂_v F) + ∂_{Av} F`. -/
theorem dirDeriv_lin (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W) (x : E3)
    (A : E3 →L[ℝ] E3) (v : E3) :
    EqOn (dirDeriv v (fun z => fderiv ℝ F z (A (z - x))))
      (fun z => fderiv ℝ (dirDeriv v F) z (A (z - x)) + dirDeriv (A v) F z) W := by
  intro z hz
  have hFz : ContDiffAt ℝ ∞ F z := hF.contDiffAt (hW.mem_nhds hz)
  have hd := differentiableAt_fderiv_of_contDiffOn hW hF hz
  have hu : HasFDerivAt (fun z => A (z - x)) A z := by
    have h := A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at h
  show fderiv ℝ (fun z => fderiv ℝ F z (A (z - x))) z v =
    fderiv ℝ (dirDeriv v F) z (A (z - x)) + dirDeriv (A v) F z
  rw [fderiv_clm_apply hd hu.differentiableAt, hu.fderiv, fderiv_dirDeriv hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.flip_apply, dirDeriv]
  rw [hFz.isSymmSndFDerivAt (by simp) v (A (z - x))]
  ring

theorem contDiffOn_lin (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W) (x : E3)
    (A : E3 →L[ℝ] E3) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (A (z - x))) W :=
  (hF.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply
    ((A.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)

/-- Iterating `dirDeriv_lin`, with the commutation of `∂_{Av}` past `∂_v`. -/
theorem iterate_dirDeriv_lin (hW : IsOpen W) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F W) (x : E3)
    (A : E3 →L[ℝ] E3) (v : E3) (k : ℕ) :
    EqOn ((dirDeriv v)^[k + 1] (fun z => fderiv ℝ F z (A (z - x))))
      (fun z => fderiv ℝ ((dirDeriv v)^[k + 1] F) z (A (z - x)) +
        ((k : ℝ) + 1) * (dirDeriv v)^[k] (dirDeriv (A v) F) z) W := by
  induction k with
  | zero =>
    intro z hz
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero, zero_add,
      one_mul]
    exact dirDeriv_lin hW hF x A v hz
  | succ k ih =>
    intro z hz
    have hGs : ContDiffOn ℝ ∞ ((dirDeriv v)^[k + 1] F) W :=
      contDiffOn_iterate_dirDeriv hW hF v (k + 1)
    have hHs : ContDiffOn ℝ ∞ ((dirDeriv v)^[k] (dirDeriv (A v) F)) W :=
      contDiffOn_iterate_dirDeriv hW (contDiffOn_dirDeriv hW hF (A v)) v k
    have e1 : (dirDeriv v)^[k + 1 + 1] (fun z => fderiv ℝ F z (A (z - x))) z =
        dirDeriv v ((dirDeriv v)^[k + 1] (fun z => fderiv ℝ F z (A (z - x)))) z := by
      rw [Function.iterate_succ_apply']
    have e2 := dirDeriv_congr hW ih v hz
    have e3 : dirDeriv v (fun z => fderiv ℝ ((dirDeriv v)^[k + 1] F) z (A (z - x)) +
        ((k : ℝ) + 1) * (dirDeriv v)^[k] (dirDeriv (A v) F) z) z =
        dirDeriv v (fun z => fderiv ℝ ((dirDeriv v)^[k + 1] F) z (A (z - x))) z +
          ((k : ℝ) + 1) * dirDeriv v ((dirDeriv v)^[k] (dirDeriv (A v) F)) z := by
      rw [dirDeriv_add (differentiableAt_of_contDiffOn' hW (contDiffOn_lin hW hGs x A) hz)
        (differentiableAt_of_contDiffOn' hW (contDiffOn_const.mul hHs) hz) v,
        dirDeriv_const_mul (differentiableAt_of_contDiffOn' hW hHs hz)]
    have e4 := dirDeriv_lin hW hGs x A v hz
    have e5 := dirDeriv_comm_iterate hW hF (A v) v (k + 1) hz
    have e6 : dirDeriv v ((dirDeriv v)^[k] (dirDeriv (A v) F)) z =
        (dirDeriv v)^[k + 1] (dirDeriv (A v) F) z := by
      rw [Function.iterate_succ_apply']
    have e7 : dirDeriv v ((dirDeriv v)^[k + 1] F) = (dirDeriv v)^[k + 1 + 1] F := by
      rw [Function.iterate_succ_apply' _ (k + 1)]
    simp only at e4
    rw [e7] at e4
    rw [e1, e2, e3, e4, e5, e6]
    push_cast
    ring

/-- The diagonal evaluation of a curve of 4-linear forms on a curve of vectors. -/
theorem hasDerivAt_diag_eval {M : E3 → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E3) ℝ}
    {M' : E3 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E3) ℝ} {η ξ : ℝ → E3} {t : ℝ}
    {η' ξ' : E3} (hM : HasFDerivAt M M' (η t)) (hη : HasDerivAt η η' t)
    (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun s => M (η s) (fun _ => ξ s))
      (M' η' (fun _ => ξ t) + ∑ i : Fin 4, M (η t) (Function.update (fun _ => ξ t) i ξ')) t := by
  classical
  have hP : HasDerivAt (fun s => M (η s)) (M' η') t := hM.comp_hasDerivAt t hη
  have hm : HasDerivAt (fun s => (fun _ : Fin 4 => ξ s)) (fun _ => ξ') t :=
    hasDerivAt_pi.2 fun _ => hξ
  have h := (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry
    (M (η t), fun _ : Fin 4 => ξ t)).hasFDerivAt.comp_hasDerivAt t (hP.prodMk hm)
  exact h.congr_deriv (by simp [ContinuousMultilinearMap.linearDeriv_apply])

/-- The fourth jet of `y ↦ dΨ(y)(β y)` vanishes at `x` when the jets of `Ψ` of orders one to
three vanish there and `β(x) = 0`, `Dβ(x) = 0`: every term of the Leibniz bound vanishes. -/
theorem iteratedFDeriv_four_pair_eq_zero (hW : IsOpen W) {Ψ : E3 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ W) {β : E3 → E3} (hβ : ContDiffOn ℝ ∞ β W) {x : E3} (hx : x ∈ W)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ x = 0)
    (h0 : β x = 0) (h1 : fderiv ℝ β x = 0) :
    iteratedFDeriv ℝ 4 (fun y => fderiv ℝ Ψ y (β y)) x = 0 := by
  have hG : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hb := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
    (ContinuousLinearMap.id ℝ (E3 →L[ℝ] ℝ)) hG hβ hW.uniqueDiffOn hx (n := 4) (by simp)
  rw [iteratedFDerivWithin_of_isOpen 4 hW hx] at hb
  have hz : ∀ i, i ≤ 2 → ‖iteratedFDerivWithin ℝ i (fderiv ℝ Ψ) W x‖ = 0 := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hW hx, norm_iteratedFDeriv_fderiv,
      hjet (i + 1) (by omega) (by omega), norm_zero]
  have h3 : ‖iteratedFDerivWithin ℝ 1 β W x‖ = 0 := by
    rw [iteratedFDerivWithin_of_isOpen 1 hW hx, norm_iteratedFDeriv_one, h1, norm_zero]
  have h4 : ‖iteratedFDerivWithin ℝ 0 β W x‖ = 0 := by
    rw [norm_iteratedFDerivWithin_zero, h0, norm_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz 0 (by omega),
    hz 1 (by omega), hz 2 (by omega), h3, h4] at hb
  simp only [mul_zero, zero_mul, add_zero, ContinuousLinearMap.id_apply] at hb
  exact norm_le_zero_iff.1 hb

/-- The pointwise identity behind the transport: with `b = B x`, `w = DB(x) v`,
`D⁵Ψ(x)(b, v⁴) + Σᵢ D⁴Ψ(x)(v⁴ with w in slot i) = 0`. -/
theorem jet_identity (hW : IsOpen W) {Ψ : E3 → ℝ} {B : E3 → E3} (hΨ : ContDiffOn ℝ ∞ Ψ W)
    (hB : ContDiffOn ℝ ∞ B W) (hinv : ∀ y ∈ W, fderiv ℝ Ψ y (B y) = 0) {x : E3} (hx : x ∈ W)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ x = 0) (v : E3) :
    fderiv ℝ (iteratedFDeriv ℝ 4 Ψ) x (B x) (fun _ => v) +
      ∑ i : Fin 4, iteratedFDeriv ℝ 4 Ψ x (Function.update (fun _ => v) i (fderiv ℝ B x v)) =
      0 := by
  classical
  have hΨx : ContDiffAt ℝ ∞ Ψ x := hΨ.contDiffAt (hW.mem_nhds hx)
  have hword := iteratedFDeriv_eqOn_dirWord hW hΨ 4
  have c1 := dirDeriv_comm_iterate hW hΨ (fderiv ℝ B x v) v
  -- the field term
  have e0 : fderiv ℝ (iteratedFDeriv ℝ 4 Ψ) x (B x) (fun _ => v) =
      (dirDeriv v)^[4] (dirDeriv (B x) Ψ) x := by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 4 Ψ) x :=
      (hΨx.iteratedFDeriv_right (m := 1) (i := 4) (by simp)).differentiableAt (by simp)
    rw [← fderiv_continuousMultilinear_apply_const_apply hd]
    have h1 := dirDeriv_congr hW (hword (fun _ => v)) (B x) hx
    rw [dirWord_const] at h1
    exact h1.trans (dirDeriv_comm_iterate hW hΨ (B x) v 4 hx)
  -- the four variational terms
  set w := fderiv ℝ B x v with hw
  have u0 : Function.update (fun _ : Fin 4 => v) 0 w = ![w, v, v, v] := by
    ext j; fin_cases j <;> simp
  have u1 : Function.update (fun _ : Fin 4 => v) 1 w = ![v, w, v, v] := by
    ext j; fin_cases j <;> simp
  have u2 : Function.update (fun _ : Fin 4 => v) 2 w = ![v, v, w, v] := by
    ext j; fin_cases j <;> simp
  have u3 : Function.update (fun _ : Fin 4 => v) 3 w = ![v, v, v, w] := by
    ext j; fin_cases j <;> simp
  have e₀ : iteratedFDeriv ℝ 4 Ψ x ![w, v, v, v] = (dirDeriv v)^[3] (dirDeriv w Ψ) x :=
    (hword _ hx).trans (c1 3 hx)
  have e₁ : iteratedFDeriv ℝ 4 Ψ x ![v, w, v, v] = (dirDeriv v)^[3] (dirDeriv w Ψ) x :=
    (hword _ hx).trans (dirDeriv_congr hW (c1 2) v hx)
  have e₂ : iteratedFDeriv ℝ 4 Ψ x ![v, v, w, v] = (dirDeriv v)^[3] (dirDeriv w Ψ) x :=
    (hword _ hx).trans (dirDeriv_congr hW (dirDeriv_congr hW (c1 1) v) v hx)
  have e₃ : iteratedFDeriv ℝ 4 Ψ x ![v, v, v, w] = (dirDeriv v)^[3] (dirDeriv w Ψ) x :=
    hword _ hx
  -- the field term through `dΨ(B) = 0`
  have hlin : ContDiffOn ℝ ∞ (fun z => fderiv ℝ Ψ z (fderiv ℝ B x (z - x))) W :=
    contDiffOn_lin hW hΨ x (fderiv ℝ B x)
  have hβs : ContDiffOn ℝ ∞ (fun z => B z - B x - fderiv ℝ B x (z - x)) W :=
    (hB.sub contDiffOn_const).sub
      (((fderiv ℝ B x).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hrem : ContDiffOn ℝ ∞ (fun z => fderiv ℝ Ψ z (B z - B x - fderiv ℝ B x (z - x))) W :=
    (hΨ.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply hβs
  have E1 : EqOn (dirDeriv (B x) Ψ) (fun z => -(fderiv ℝ Ψ z (fderiv ℝ B x (z - x)) +
      fderiv ℝ Ψ z (B z - B x - fderiv ℝ B x (z - x)))) W := by
    intro z hz
    simp only [dirDeriv]
    rw [← map_add, show fderiv ℝ B x (z - x) + (B z - B x - fderiv ℝ B x (z - x)) =
      B z - B x by abel, map_sub, hinv z hz]
    ring
  have E2 : (dirDeriv v)^[4] (dirDeriv (B x) Ψ) x =
      -((dirDeriv v)^[4] (fun z => fderiv ℝ Ψ z (fderiv ℝ B x (z - x))) x +
        (dirDeriv v)^[4] (fun z => fderiv ℝ Ψ z (B z - B x - fderiv ℝ B x (z - x))) x) := by
    rw [iterate_dirDeriv_congr hW E1 v 4 hx, iterate_dirDeriv_neg]
    beta_reduce
    rw [iterate_dirDeriv_add hW hlin hrem v 4 hx]
  have E3 : (dirDeriv v)^[4] (fun z => fderiv ℝ Ψ z (B z - B x - fderiv ℝ B x (z - x))) x =
      0 := by
    have h := iteratedFDeriv_eqOn_dirWord hW hrem 4 (fun _ => v) hx
    rw [dirWord_const] at h
    rw [← h]
    have hu : HasFDerivAt (fun z => fderiv ℝ B x (z - x)) (fderiv ℝ B x) x := by
      have h' := (fderiv ℝ B x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
      rwa [ContinuousLinearMap.comp_id] at h'
    have hBx : HasFDerivAt B (fderiv ℝ B x) x :=
      ((hB.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hβ1 : fderiv ℝ (fun z => B z - B x - fderiv ℝ B x (z - x)) x = 0 := by
      change fderiv ℝ ((fun z => B z - B x) - fun z => fderiv ℝ B x (z - x)) x = 0
      rw [((hBx.sub_const (B x)).sub hu).fderiv, sub_self]
    beta_reduce
    rw [iteratedFDeriv_four_pair_eq_zero hW hΨ hβs hx hjet (by simp) hβ1]
    rfl
  have E4 : (dirDeriv v)^[4] (fun z => fderiv ℝ Ψ z (fderiv ℝ B x (z - x))) x =
      4 * (dirDeriv v)^[3] (dirDeriv w Ψ) x := by
    have h : (dirDeriv v)^[4] (fun z => fderiv ℝ Ψ z (fderiv ℝ B x (z - x))) x =
        fderiv ℝ ((dirDeriv v)^[4] Ψ) x (fderiv ℝ B x (x - x)) +
          (((3 : ℕ) : ℝ) + 1) * (dirDeriv v)^[3] (dirDeriv (fderiv ℝ B x v) Ψ) x :=
      iterate_dirDeriv_lin hW hΨ x (fderiv ℝ B x) v 3 hx
    rw [h, sub_self, map_zero, map_zero, zero_add, hw]
    norm_num
  rw [e0, Fin.sum_univ_four, u0, u1, u2, u3, e₀, e₁, e₂, e₃, E2, E3, E4]
  ring

/-- Along an integral curve of `B` through points where the jets of orders one to three vanish,
the diagonal fourth jet on a solution of the variational equation is stationary. -/
theorem hasDerivAt_iteratedFDeriv_four_variational {Ψ : E3 → ℝ} {B : E3 → E3} {W : Set E3}
    (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) (hB : ContDiffOn ℝ ∞ B W)
    (hinv : ∀ y ∈ W, fderiv ℝ Ψ y (B y) = 0) {η ξ : ℝ → E3} {t : ℝ} (ht : η t ∈ W)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → iteratedFDeriv ℝ j Ψ (η t) = 0)
    (hη : HasDerivAt η (B (η t)) t) (hξ : HasDerivAt ξ (fderiv ℝ B (η t) (ξ t)) t) :
    HasDerivAt (fun t => iteratedFDeriv ℝ 4 Ψ (η t) (fun _ => ξ t)) 0 t := by
  have hΨx : ContDiffAt ℝ ∞ Ψ (η t) := hΨ.contDiffAt (hW.mem_nhds ht)
  have hM : HasFDerivAt (iteratedFDeriv ℝ 4 Ψ) (fderiv ℝ (iteratedFDeriv ℝ 4 Ψ) (η t)) (η t) :=
    ((hΨx.iteratedFDeriv_right (m := 1) (i := 4) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  exact (hasDerivAt_diag_eval hM hη hξ).congr_deriv
    (jet_identity hW hΨ hB hinv ht hjet (ξ t))

end QS.ZeroMoment
