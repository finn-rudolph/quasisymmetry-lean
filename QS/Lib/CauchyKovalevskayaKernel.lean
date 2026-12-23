module

public import QS.Lib.DoubleSeries
public import QS.Lib.DoubleSeriesEval
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! The kernel of `QS.CK.quasilinearLocal`: quasilinear first-order Cauchy–Kovalevskaya with zero
data at the origin, Vₜ = A(t,s,V) Vₛ + B(t,s,V), V(0,s) = 0, for V with values in a Banach space
E. `CK.quasilinearLocal` is reduced to it in `QS/Lib/CauchyKovalevskayaLocal.lean`.

Write V = Σ V(j,k) tʲ sᵏ. The equation becomes the coefficient recursion
`dt V = rhs pA pB V`, with pA, pB the power series of A, B at 0 and `rhs` built from Cauchy
products and formal substitution (`QS/Lib/DoubleSeries.lean`).
1. `CK.formalSolution`: the Picard map `phi = it ∘ rhs` raises the agreement of two series by
   one row (`CK.phi_agree`), so its iterates stabilize row by row to a fixed point. Under the
   binomial weight aʲbᵏ/C(j+k,j) with a ≪ b, `phi` maps a ball into itself (`CK.phi_bound`), so
   the fixed point has a positive radius of convergence. No contraction estimate is needed.
2. `CK.sumSolves`: a convergent double series solving the recursion sums to an analytic
   solution. -/

@[expose] public section

namespace QS

open Set
open scoped ENNReal NNReal

namespace CK

open DS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable section

/-- The coefficients of (t, s) ↦ ((t, s), V(t, s)). -/
def lift (V : ℕ × ℕ → E) (m : ℕ × ℕ) : (ℝ × ℝ) × E :=
  ((if m = (1, 0) then 1 else 0, if m = (0, 1) then 1 else 0), V m)

/-- The coefficients of A(t,s,V) Vₛ + B(t,s,V), for the power series pA, pB of A, B at 0. -/
def rhs (pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E))
    (pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E) (V : ℕ × ℕ → E) : ℕ × ℕ → E :=
  conv (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) (subst pA (lift V)) (ds V) + subst pB (lift V)

/-- The Picard map V ↦ ∫₀ᵗ (A(·,V) Vₛ + B(·,V)) on coefficients. -/
def phi (pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E))
    (pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E) (V : ℕ × ℕ → E) : ℕ × ℕ → E :=
  it (rhs pA pB V)

/-- The Picard iterates from 0. -/
def iter (pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E))
    (pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E) (n : ℕ) : ℕ × ℕ → E :=
  (phi pA pB)^[n] 0

end

theorem _root_.QS.DS.AgreeBelow.lift {n : ℕ} {V V' : ℕ × ℕ → E} (h : AgreeBelow n V V') :
    AgreeBelow n (lift V) (lift V') := fun m hm => by
  simp only [CK.lift, h m hm]

/-- `phi` raises agreement by one row. -/
theorem phi_agree {pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E)}
    {pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E} {n : ℕ} {V V' : ℕ × ℕ → E}
    (h : AgreeBelow n V V') : AgreeBelow (n + 1) (phi pA pB V) (phi pA pB V') :=
  (((h.lift.subst pA).conv h.ds).add (h.lift.subst pB)).it

theorem iter_agree (pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E))
    (pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E) (n : ℕ) :
    AgreeBelow n (iter pA pB n) (iter pA pB (n + 1)) := by
  induction n with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ n ih =>
    have e : ∀ k, iter pA pB (k + 1) = phi pA pB (iter pA pB k) := fun k =>
      Function.iterate_succ_apply' _ _ _
    rw [e n, e (n + 1)]
    exact phi_agree ih

theorem iter_agree_le (pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E))
    (pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E) {n n' : ℕ} (hn : n ≤ n') :
    AgreeBelow n (iter pA pB n) (iter pA pB n') := by
  induction n', hn using Nat.le_induction with
  | base => intro m _; rfl
  | succ n' hn ih =>
    intro m hm
    rw [ih m hm, iter_agree pA pB n' m (by omega)]

theorem wnorm_add_le {F : Type*} [NormedAddCommGroup F] (w : ℕ × ℕ → ℝ≥0∞) (f g : ℕ × ℕ → F) :
    wnorm w (f + g) ≤ wnorm w f + wnorm w g := by
  unfold wnorm
  rw [← tsum_add]
  refine tsum_le_tsum fun m => ?_
  rw [← mul_add]
  exact mul_le_mul_right (eNorm_add_le _ _) _

theorem enorm_pair_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] (u : X) (v : Y) :
    ‖(u, v)‖ₑ ≤ ‖u‖ₑ + ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem wnorm_lift_le' (w : ℕ × ℕ → ℝ≥0∞) (V : ℕ × ℕ → E) :
    wnorm w (lift V) ≤ w (1, 0) + w (0, 1) + wnorm w V := by
  unfold wnorm
  have h1 : ∑' m : ℕ × ℕ, w m * ‖(if m = (1, 0) then (1 : ℝ) else 0)‖ₑ = w (1, 0) := by
    rw [tsum_eq_single (1, 0) (fun m hm => by simp [hm])]
    simp
  have h2 : ∑' m : ℕ × ℕ, w m * ‖(if m = (0, 1) then (1 : ℝ) else 0)‖ₑ = w (0, 1) := by
    rw [tsum_eq_single (0, 1) (fun m hm => by simp [hm])]
    simp
  rw [← h1, ← h2, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun m => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_right ?_ _
  unfold lift
  refine (enorm_pair_le _ _).trans ?_
  gcongr
  exact enorm_pair_le _ _

theorem wnorm_lift_le (a b : ℝ≥0) (V : ℕ × ℕ → E) :
    wnorm (binomWeight a b) (lift V) ≤ (a : ℝ≥0∞) + b + wnorm (binomWeight a b) V := by
  refine (wnorm_lift_le' _ V).trans (le_of_eq ?_)
  simp [binomWeight]

theorem tsum_norm_mul_pow_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : FormalMultilinearSeries ℝ F G} {R : ℝ≥0}
    {C : ℝ} (hC : ∀ n, ‖p n‖ * (R : ℝ) ^ n ≤ C) {x : ℝ≥0∞} (hx : x ≤ ((R / 2 : ℝ≥0) : ℝ≥0∞)) :
    ∑' n, ‖p n‖ₑ * x ^ n ≤ 2 * ENNReal.ofReal C := by
  calc ∑' n, ‖p n‖ₑ * x ^ n ≤ ∑' n, ENNReal.ofReal C * 2⁻¹ ^ n := by
        refine tsum_le_tsum fun n => ?_
        calc ‖p n‖ₑ * x ^ n ≤ ‖p n‖ₑ * ((R / 2 : ℝ≥0) : ℝ≥0∞) ^ n := by gcongr
          _ = ENNReal.ofReal (‖p n‖ * (R : ℝ) ^ n) * 2⁻¹ ^ n := by
              rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← NNReal.coe_pow,
                ENNReal.ofReal_coe_nnreal, ENNReal.coe_div two_ne_zero, ENNReal.div_eq_inv_mul,
                mul_pow, ENNReal.coe_pow, ENNReal.coe_ofNat]
              ring
          _ ≤ ENNReal.ofReal C * 2⁻¹ ^ n := by gcongr; exact hC n
    _ = 2 * ENNReal.ofReal C := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

/-- The a priori bound: for a ≤ b small, `phi` maps a ball of the binomially weighted norm into
itself. -/
theorem phi_bound {pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E)}
    {pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E} (hA : 0 < pA.radius) (hB : 0 < pB.radius) :
    ∃ a b ρ : ℝ≥0, 0 < a ∧ a ≤ b ∧ 0 < ρ ∧ ∀ V : ℕ × ℕ → E,
      wnorm (binomWeight a b) V ≤ ρ → wnorm (binomWeight a b) (phi pA pB V) ≤ ρ := by
  obtain ⟨RA, hRA0, hRA⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hA
  obtain ⟨RB, hRB0, hRB⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hB
  set R : ℝ≥0 := min RA RB with hRdef
  have hR0 : 0 < R := lt_min (by exact_mod_cast hRA0) (by exact_mod_cast hRB0)
  have hRA' : (R : ℝ≥0∞) < pA.radius :=
    lt_of_le_of_lt (by exact_mod_cast min_le_left RA RB) hRA
  have hRB' : (R : ℝ≥0∞) < pB.radius :=
    lt_of_le_of_lt (by exact_mod_cast min_le_right RA RB) hRB
  obtain ⟨CA, -, hCA⟩ := pA.norm_mul_pow_le_of_lt_radius hRA'
  obtain ⟨CB, -, hCB⟩ := pB.norm_mul_pow_le_of_lt_radius hRB'
  set K : ℝ≥0 := CA.toNNReal + CB.toNNReal with hK
  set ρ : ℝ≥0 := R / 8 with hρdef
  set a : ℝ≥0 := ρ / (2 * K + 1) with hadef
  have hρ : 0 < ρ := by positivity
  have hK1 : 0 < 2 * K + 1 := by positivity
  have ha : 0 < a := div_pos hρ hK1
  have hab : a ≤ ρ := div_le_self (le_of_lt hρ) (by simp)
  refine ⟨a, ρ, ρ, ha, hab, hρ, fun V hV => ?_⟩
  have hsum : wnorm (binomWeight a ρ) (lift V) ≤ ((R / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine (wnorm_lift_le a ρ V).trans ?_
    calc (a : ℝ≥0∞) + ρ + wnorm (binomWeight a ρ) V ≤ (ρ : ℝ≥0∞) + ρ + ρ := by
          gcongr
      _ = ((3 * ρ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((R / 2 : ℝ≥0) : ℝ≥0∞) := by
          refine ENNReal.coe_le_coe.2 ?_
          rw [hρdef]
          rw [← NNReal.coe_le_coe]
          push_cast
          linarith [R.coe_nonneg]
  have hA' : wnorm (binomWeight a ρ) (subst pA (lift V)) ≤ 2 * ((CA.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    (wnorm_subst_le (binomWeight_mul a ρ) (binomWeight_zero a ρ).le pA (lift V)).trans
      (tsum_norm_mul_pow_le hCA hsum)
  have hB' : wnorm (binomWeight a ρ) (subst pB (lift V)) ≤ 2 * ((CB.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    (wnorm_subst_le (binomWeight_mul a ρ) (binomWeight_zero a ρ).le pB (lift V)).trans
      (tsum_norm_mul_pow_le hCB hsum)
  have hid : ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le
  have key : a / ρ * 1 * (2 * CA.toNNReal) * ρ + a * (2 * CB.toNNReal) ≤ ρ := by
    have e : a / ρ * 1 * (2 * CA.toNNReal) * ρ + a * (2 * CB.toNNReal) = 2 * K * a := by
      rw [hK]
      field_simp
    rw [e, hadef, mul_div_assoc', div_le_iff₀ hK1]
    calc 2 * K * ρ ≤ 2 * K * ρ + ρ := le_self_add
      _ = ρ * (2 * K + 1) := by ring
  unfold phi rhs
  rw [it_add]
  calc wnorm (binomWeight a ρ) (it (conv (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
        (subst pA (lift V)) (ds V)) + it (subst pB (lift V)))
      ≤ wnorm (binomWeight a ρ) (it (conv (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
          (subst pA (lift V)) (ds V))) + wnorm (binomWeight a ρ) (it (subst pB (lift V))) :=
        wnorm_add_le _ _ _
    _ ≤ ((a / ρ : ℝ≥0) : ℝ≥0∞) * ‖ContinuousLinearMap.id ℝ (E →L[ℝ] E)‖ₑ *
          wnorm (binomWeight a ρ) (subst pA (lift V)) * wnorm (binomWeight a ρ) V +
          (a : ℝ≥0∞) * wnorm (binomWeight a ρ) (subst pB (lift V)) :=
        add_le_add (wnorm_it_conv_ds_le a ρ hρ _ _ _) (wnorm_it_le a ρ _)
    _ ≤ ((a / ρ : ℝ≥0) : ℝ≥0∞) * 1 * (2 * ((CA.toNNReal : ℝ≥0) : ℝ≥0∞)) * ρ +
          (a : ℝ≥0∞) * (2 * ((CB.toNNReal : ℝ≥0) : ℝ≥0∞)) := by
        gcongr
    _ = ((a / ρ * 1 * (2 * CA.toNNReal) * ρ + a * (2 * CB.toNNReal) : ℝ≥0) : ℝ≥0∞) := by
        push_cast
        ring
    _ ≤ ρ := ENNReal.coe_le_coe.2 key

/-- The formal solution of the coefficient recursion, with a positive radius of convergence. -/
theorem formalSolution {pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E)}
    {pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E} (hA : 0 < pA.radius) (hB : 0 < pB.radius) :
    ∃ V : ℕ × ℕ → E, ∃ r : ℝ≥0, 0 < r ∧ wnorm (fun m => (r : ℝ≥0∞) ^ (m.1 + m.2)) V < ∞ ∧
      (∀ k, V (0, k) = 0) ∧ dt V = rhs pA pB V := by
  obtain ⟨a, b, ρ, ha, hab, hρ, hφ⟩ := phi_bound hA hB
  set V : ℕ × ℕ → E := fun m => iter pA pB (m.1 + 1) m with hVdef
  have hVi : ∀ n, AgreeBelow n V (iter pA pB n) := fun n m hm =>
    iter_agree_le pA pB (show m.1 + 1 ≤ n by omega) m (Nat.lt_succ_self _)
  have hfix : phi pA pB V = V := by
    funext m
    have e : iter pA pB (m.1 + 1) = phi pA pB (iter pA pB m.1) :=
      Function.iterate_succ_apply' _ _ _
    rw [phi_agree (hVi m.1) m (Nat.lt_succ_self _), ← e]
  have hbd : ∀ n, wnorm (binomWeight a b) (iter pA pB n) ≤ ρ := by
    intro n
    induction n with
    | zero => simp [iter, wnorm]
    | succ n ih =>
      rw [show iter pA pB (n + 1) = phi pA pB (iter pA pB n) from
        Function.iterate_succ_apply' _ _ _]
      exact hφ _ ih
  have hVb : wnorm (binomWeight a b) V ≤ ρ := wnorm_le_of_agreeBelow hVi hbd
  refine ⟨V, a / 2, by positivity, ?_, fun k => ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hVb ENNReal.coe_lt_top)
    exact tsum_le_tsum fun m => by gcongr; exact pow_le_binomWeight hab m
  · rw [← hfix]
    rfl
  · conv_lhs => rw [← hfix]
    exact dt_it _

theorem lift_zero {V : ℕ × ℕ → E} (hV0 : V 0 = 0) : lift V 0 = 0 := by
  simp [lift, hV0, Prod.ext_iff]

theorem hasSum_lift [CompleteSpace E] {V : ℕ × ℕ → E} {z : ℝ × ℝ} (hV : wnorm (zw z) V < ∞) :
    HasSum (fun m : ℕ × ℕ => (z.1 ^ m.1 * z.2 ^ m.2) • lift V m) (z, eval V z) := by
  have h1 : HasSum (fun m : ℕ × ℕ => (z.1 ^ m.1 * z.2 ^ m.2) • (if m = (1, 0) then (1 : ℝ) else 0))
      z.1 := by
    convert hasSum_ite_eq ((1, 0) : ℕ × ℕ) z.1 using 1
    funext m
    split_ifs with h <;> simp [h]
  have h2 : HasSum (fun m : ℕ × ℕ => (z.1 ^ m.1 * z.2 ^ m.2) • (if m = (0, 1) then (1 : ℝ) else 0))
      z.2 := by
    convert hasSum_ite_eq ((0, 1) : ℕ × ℕ) z.2 using 1
    funext m
    split_ifs with h <;> simp [h]
  have h3 := (summable_eval hV).hasSum
  have := (h1.prodMk h2).prodMk h3
  simpa [lift, Prod.smul_mk, eval] using this

theorem eval_lift [CompleteSpace E] {V : ℕ × ℕ → E} {z : ℝ × ℝ} (hV : wnorm (zw z) V < ∞) :
    eval (lift V) z = (z, eval V z) :=
  (hasSum_lift hV).tsum_eq

theorem tsum_enorm_mul_pow_lt_top {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : FormalMultilinearSeries ℝ X Y} {x : ℝ≥0∞}
    (hx : x < p.radius) : ∑' n, ‖p n‖ₑ * x ^ n < ∞ := by
  lift x to ℝ≥0 using (hx.trans_le le_top).ne
  have hs := p.summable_norm_mul_pow hx
  have e : ∑' n, ‖p n‖ₑ * (x : ℝ≥0∞) ^ n = ENNReal.ofReal (∑' n, ‖p n‖ * (x : ℝ) ^ n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← NNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
  rw [e]
  exact ENNReal.ofReal_lt_top

/-- The sum of a formal substitution of the lifted solution is the composite. -/
theorem eval_subst_lift [CompleteSpace E] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : (ℝ × ℝ) × E → Y} {p : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) Y}
    {rf : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 rf) {V : ℕ × ℕ → E} (hV0 : V 0 = 0)
    {z : ℝ × ℝ} (hV : wnorm (zw z) V < ∞) (hx : wnorm (zw z) (lift V) < rf) :
    eval (subst p (lift V)) z = f (z, eval V z) := by
  have hfin : wnorm (zw z) (lift V) < ∞ := hx.trans_le le_top
  have h1 := eval_subst (lift_zero hV0) hfin (tsum_enorm_mul_pow_lt_top (hx.trans_le hf.r_le))
  rw [eval_lift hV] at h1
  have hy : ((z, eval V z) : (ℝ × ℝ) × E) ∈ Metric.eball (0 : (ℝ × ℝ) × E) rf := by
    rw [mem_eball_zero_iff, ← eval_lift hV]
    exact (enorm_eval_le hfin).trans_lt hx
  have h2 := hf.hasSum hy
  rw [zero_add] at h2
  exact h1.unique h2

theorem eval_zero_fst {V : ℕ × ℕ → E} (hV0 : ∀ k, V (0, k) = 0) (s : ℝ) :
    eval V (0, s) = 0 := by
  unfold eval
  refine (tsum_congr fun m => ?_).trans tsum_zero
  obtain ⟨_ | j, k⟩ := m
  · simp [hV0]
  · simp

theorem wnorm_mono {F : Type*} [NormedAddCommGroup F] {w w' : ℕ × ℕ → ℝ≥0∞}
    (h : ∀ m, w m ≤ w' m) (f : ℕ × ℕ → F) : wnorm w f ≤ wnorm w' f :=
  tsum_le_tsum fun m => mul_le_mul_left (h m) _

/-- Without a zero row, the evaluation weight at |t|,|s| ≤ ε ≤ ρ gains the factor ε/ρ. -/
theorem wnorm_zw_mul_le {V : ℕ × ℕ → E} (hV0 : ∀ k, V (0, k) = 0) {z : ℝ × ℝ} {ε ρ : ℝ≥0}
    (ht : ‖z.1‖ₑ ≤ ε) (hs : ‖z.2‖ₑ ≤ ε) (hερ : ε ≤ ρ) :
    wnorm (zw z) V * ρ ≤ ε * wnorm (rw' ρ) V := by
  unfold wnorm
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  obtain ⟨_ | j, k⟩ := m
  · simp [hV0]
  · have hερ' : (ε : ℝ≥0∞) ≤ ρ := by exact_mod_cast hερ
    calc zw z (j + 1, k) * ‖V (j + 1, k)‖ₑ * ρ
        = ‖z.1‖ₑ * (‖z.1‖ₑ ^ j * ‖z.2‖ₑ ^ k * ρ) * ‖V (j + 1, k)‖ₑ := by
          unfold zw; ring
      _ ≤ ε * ((ρ : ℝ≥0∞) ^ j * (ρ : ℝ≥0∞) ^ k * ρ) * ‖V (j + 1, k)‖ₑ := by
          gcongr
          · exact ht.trans hερ'
          · exact hs.trans hερ'
      _ = ε * (rw' ρ (j + 1, k) * ‖V (j + 1, k)‖ₑ) := by
          unfold rw'; ring

theorem enorm_le_of_mem_box {ε : ℝ≥0} {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioo (-(ε : ℝ)) ε ×ˢ Set.Ioo (-(ε : ℝ)) ε) :
    ‖q.1‖ₑ ≤ ε ∧ ‖q.2‖ₑ ≤ ε ∧ |q.1| < ε ∧ |q.2| < ε := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
  have a1 : |q.1| < ε := abs_lt.2 ⟨h1, h2⟩
  have a2 : |q.2| < ε := abs_lt.2 ⟨h3, h4⟩
  refine ⟨?_, ?_, a1, a2⟩
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal a1.le
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal a2.le

/-- A convergent double series solving the coefficient recursion sums to an analytic solution of
Vₜ = A(t,s,V) Vₛ + B(t,s,V), V(0,·) = 0, on a square about 0. -/
theorem sumSolves [CompleteSpace E] {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E}
    {pA : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) (E →L[ℝ] E)}
    {pB : FormalMultilinearSeries ℝ ((ℝ × ℝ) × E) E} {rA rB : ℝ≥0∞}
    (hA : HasFPowerSeriesOnBall A pA 0 rA) (hB : HasFPowerSeriesOnBall B pB 0 rB)
    {V : ℕ × ℕ → E} {r : ℝ≥0} (hr : 0 < r)
    (hV : wnorm (fun m => (r : ℝ≥0∞) ^ (m.1 + m.2)) V < ∞)
    (hV0 : ∀ k, V (0, k) = 0) (hVe : dt V = rhs pA pB V) :
    ∃ ε > 0, AnalyticOnNhd ℝ (eval V) (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∧
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
        fderiv ℝ (eval V) q (1, 0) = A (q, eval V q) (fderiv ℝ (eval V) q (0, 1)) +
          B (q, eval V q)) ∧
      ∀ s ∈ Ioo (-ε) ε, eval V (0, s) = 0 := by
  have hV' : wnorm (rw' r) V < ∞ := hV
  obtain ⟨R, hR0, hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hA.r_pos hB.r_pos)
  have hRA : (R : ℝ≥0∞) < rA := hR.trans_le (min_le_left _ _)
  have hRB : (R : ℝ≥0∞) < rB := hR.trans_le (min_le_right _ _)
  have hR0' : 0 < R := by exact_mod_cast hR0
  set ρ : ℝ≥0 := r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρr : ρ < r := NNReal.half_lt_self hr.ne'
  have hVρ : wnorm (rw' ρ) V < ∞ :=
    lt_of_le_of_lt (wnorm_mono (fun m => by unfold rw'; gcongr) V) hV'
  have hdsρ : wnorm (rw' ρ) (ds V) < ∞ := wnorm_ds_lt hρr hV'
  set N : ℝ≥0 := (wnorm (rw' ρ) V).toNNReal with hNdef
  have hN : wnorm (rw' ρ) V = N := (ENNReal.coe_toNNReal hVρ.ne).symm
  set ε : ℝ≥0 := min ρ (min (R / 4) (R * ρ / (4 * (N + 1)))) with hεdef
  have hε : 0 < ε := lt_min hρ (lt_min (by positivity) (by positivity))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεR : ε ≤ R / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεN : ε * N ≤ R / 4 * ρ := by
    have h1 : ε ≤ R * ρ / (4 * (N + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * N ≤ R * ρ / (4 * (N + 1)) * N := by gcongr
      _ ≤ R * ρ / (4 * (N + 1)) * (N + 1) := by gcongr; exact le_self_add
      _ = R / 4 * ρ := by field_simp
  -- the facts at one point of the square
  have pt : ∀ q ∈ Ioo (-(ε : ℝ)) ε ×ˢ Ioo (-(ε : ℝ)) ε,
      wnorm (zw q) V < ∞ ∧ wnorm (zw q) (ds V) < ∞ ∧ wnorm (zw q) (lift V) < R := by
    intro q hq
    obtain ⟨h1, h2, -, -⟩ := enorm_le_of_mem_box hq
    have hle : ∀ m, zw q m ≤ rw' ρ m := zw_le_rw' (h1.trans (by exact_mod_cast hερ))
      (h2.trans (by exact_mod_cast hερ))
    refine ⟨(wnorm_mono hle V).trans_lt hVρ, (wnorm_mono hle (ds V)).trans_lt hdsρ, ?_⟩
    have hz := wnorm_zw_mul_le hV0 h1 h2 hερ
    rw [hN] at hz
    have hW : wnorm (zw q) V ≤ ((R / 4 : ℝ≥0) : ℝ≥0∞) := by
      have : wnorm (zw q) V * ρ ≤ ((R / 4 : ℝ≥0) : ℝ≥0∞) * ρ :=
        hz.trans (by exact_mod_cast hεN)
      exact (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hρ.ne') ENNReal.coe_ne_top).1 this
    refine (wnorm_lift_le' (zw q) V).trans_lt ?_
    have e1 : zw q (1, 0) = ‖q.1‖ₑ := by simp [zw]
    have e2 : zw q (0, 1) = ‖q.2‖ₑ := by simp [zw]
    rw [e1, e2]
    calc ‖q.1‖ₑ + ‖q.2‖ₑ + wnorm (zw q) V
        ≤ ((R / 4 : ℝ≥0) : ℝ≥0∞) + ((R / 4 : ℝ≥0) : ℝ≥0∞) + ((R / 4 : ℝ≥0) : ℝ≥0∞) := by
          gcongr
          · exact h1.trans (by exact_mod_cast hεR)
          · exact h2.trans (by exact_mod_cast hεR)
      _ = ((3 * (R / 4) : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ < R := by
          refine ENNReal.coe_lt_coe.2 ?_
          rw [← NNReal.coe_lt_coe]
          push_cast
          linarith [NNReal.coe_pos.2 hR0']
  refine ⟨ε, by exact_mod_cast hε, fun q hq => ?_, fun q hq => ?_, fun s _ => eval_zero_fst hV0 s⟩
  · obtain ⟨-, -, h3, h4⟩ := enorm_le_of_mem_box hq
    exact analyticAt_eval hV' (h3.trans_le (by exact_mod_cast hερ.trans hρr.le))
      (h4.trans_le (by exact_mod_cast hερ.trans hρr.le))
  · obtain ⟨-, -, h3, h4⟩ := enorm_le_of_mem_box hq
    obtain ⟨hq1, hq2, hq3⟩ := pt q hq
    have ht : |q.1| < r := h3.trans_le (by exact_mod_cast hερ.trans hρr.le)
    have hs : |q.2| < r := h4.trans_le (by exact_mod_cast hερ.trans hρr.le)
    have hd : DifferentiableAt ℝ (eval V) q := (analyticAt_eval hV' ht hs).differentiableAt
    -- the partial derivatives as line derivatives
    have d1 : HasDerivAt (fun t => eval V (t, q.2)) (fderiv ℝ (eval V) q (1, 0)) q.1 := by
      have hl : HasDerivAt (fun t : ℝ => ((t, q.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) q.1 :=
        HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
      have hq' : HasFDerivAt (eval V) (fderiv ℝ (eval V) q)
          ((fun t : ℝ => ((t, q.2) : ℝ × ℝ)) q.1) := hd.hasFDerivAt
      exact hq'.comp_hasDerivAt q.1 hl
    have d2 : HasDerivAt (fun s => eval V (q.1, s)) (fderiv ℝ (eval V) q (0, 1)) q.2 := by
      have hl : HasDerivAt (fun s : ℝ => ((q.1, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        HasDerivAt.prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id q.2)
      have hq' : HasFDerivAt (eval V) (fderiv ℝ (eval V) q)
          ((fun s : ℝ => ((q.1, s) : ℝ × ℝ)) q.2) := hd.hasFDerivAt
      exact hq'.comp_hasDerivAt q.2 hl
    have e1 : fderiv ℝ (eval V) q (1, 0) = eval (dt V) q :=
      d1.unique (hasDerivAt_eval_fst hV' ht hs)
    have e2 : fderiv ℝ (eval V) q (0, 1) = eval (ds V) q :=
      d2.unique (hasDerivAt_eval_snd hV' ht hs)
    have hsA : wnorm (zw q) (subst pA (lift V)) < ∞ :=
      (wnorm_subst_le (zw_mul q) (zw_zero q) pA (lift V)).trans_lt
        (tsum_enorm_mul_pow_lt_top ((hq3.trans hRA).trans_le hA.r_le))
    have hsB : wnorm (zw q) (subst pB (lift V)) < ∞ :=
      (wnorm_subst_le (zw_mul q) (zw_zero q) pB (lift V)).trans_lt
        (tsum_enorm_mul_pow_lt_top ((hq3.trans hRB).trans_le hB.r_le))
    have hcA : wnorm (zw q) (conv (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
        (subst pA (lift V)) (ds V)) < ∞ :=
      (wnorm_conv_le (zw_mul q) _ _ _).trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by simp) hsA) hq2)
    rw [e1, e2, hVe, rhs, eval_add hcA hsB, eval_conv _ hsA hq2,
      eval_subst_lift hA (hV0 0) hq1 (hq3.trans hRA), eval_subst_lift hB (hV0 0) hq1 (hq3.trans hRB)]
    rfl

/-- Quasilinear first-order Cauchy–Kovalevskaya with zero data about the origin, in the form
Vₜ = A(t,s,V) Vₛ + B(t,s,V), V(0,·) = 0, with A (operator-valued) and B analytic at 0.
The proof constructs a formal solution (`CK.formalSolution`) and takes its sum (`CK.sumSolves`). -/
theorem quasilinearZero [CompleteSpace E]
    {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) :
    ∃ ε > 0, ∃ W : ℝ × ℝ → E,
      AnalyticOnNhd ℝ W (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∧
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
        fderiv ℝ W q (1, 0) = A (q, W q) (fderiv ℝ W q (0, 1)) + B (q, W q)) ∧
      ∀ r ∈ Ioo (-ε) ε, W (0, r) = 0 := by
  obtain ⟨pA, rA, hpA⟩ := hA
  obtain ⟨pB, rB, hpB⟩ := hB
  obtain ⟨V, r, hr, hV, hV0, hVe⟩ := formalSolution hpA.radius_pos hpB.radius_pos
  obtain ⟨ε, hε, h1, h2, h3⟩ := sumSolves hpA hpB hr hV hV0 hVe
  exact ⟨ε, hε, eval V, h1, h2, h3⟩

end CK

end QS
