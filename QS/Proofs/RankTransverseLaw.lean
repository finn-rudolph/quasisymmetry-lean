module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-! A rigidity criterion for a smooth periodic function `K`.

If near every point where `DK ≠ 0` there are open intervals, as close as wanted,
on which `(DK)²` is an affine function of `K` or a cubic in `K` with a repeated
root, then `DK = 0` everywhere. The proof glues the local laws on a component of
`DK ≠ 0` by the fourth derivative of `(DK)²` in the variable `K`, and then uses
the two turning values at the ends of the component: both are roots, and a
repeated root cannot be reached in finite arclength (an exponential Grönwall
bound). -/

@[expose] public section

namespace QS.RankTransverse

open Set Polynomial
open scoped ContDiff

/-- The two laws for `(DK)²` as a function of `K`: affine or a polynomial of degree at most three
with a repeated root. -/
def CubicLaw (F : ℝ → ℝ) : Prop :=
  (∃ α β : ℝ, ∀ x, F x = α * x + β) ∨ (∃ r α β : ℝ, ∀ x, F x = (x - r) ^ 2 * (α * x + β))

/-- Near every point of `DK ≠ 0` there are intervals with a law, arbitrarily close. -/
def LocalLaws (K : ℝ → ℝ) : Prop :=
  ∀ x, deriv K x ≠ 0 → ∀ ε > 0, ∃ c e : ℝ, c < e ∧ Ioo c e ⊆ Ioo (x - ε) (x + ε) ∧
    ∃ F : ℝ → ℝ, CubicLaw F ∧ ∀ l ∈ Ioo c e, deriv K l ^ 2 = F (K l)

theorem cubicLaw_poly {F : ℝ → ℝ} (hF : CubicLaw F) :
    ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ ∀ x, F x = p.eval x := by
  rcases hF with ⟨α, β, h⟩ | ⟨r, α, β, h⟩
  · refine ⟨C α * X + C β, ?_, fun x => by simp [h]⟩
    exact (natDegree_linear_le).trans (by norm_num)
  · refine ⟨(X - C r) ^ 2 * (C α * X + C β), ?_, fun x => by simp [h]⟩
    compute_degree

/-- Successive derivatives of `(DK)²` with respect to `K`. -/
noncomputable def kder (K : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun l => deriv K l ^ 2
  | n + 1 => fun l => deriv (kder K n) l / deriv K l

theorem kder_eq_of_law {K : ℝ → ℝ} (hK : Differentiable ℝ K) {J : Set ℝ} (hJ : IsOpen J)
    (hne : ∀ l ∈ J, deriv K l ≠ 0) (F : ℝ[X]) (hF : ∀ l ∈ J, deriv K l ^ 2 = F.eval (K l)) :
    ∀ n, ∀ l ∈ J, kder K n l = (derivative^[n] F).eval (K l) := by
  intro n
  induction n with
  | zero => intro l hl; simpa [kder] using hF l hl
  | succ n ih =>
    intro l hl
    have heq : kder K n =ᶠ[nhds l] fun x => (derivative^[n] F).eval (K x) :=
      Filter.eventually_of_mem (hJ.mem_nhds hl) ih
    have hd : deriv (kder K n) l = (derivative^[n + 1] F).eval (K l) * deriv K l := by
      rw [heq.deriv_eq]
      have := ((derivative^[n] F).hasDerivAt (K l)).comp l (hK l).hasDerivAt
      rw [Function.iterate_succ_apply']
      exact this.deriv
    show deriv (kder K n) l / deriv K l = _
    rw [hd, mul_div_cancel_right₀ _ (hne l hl)]

theorem kder_contDiffOn {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {U : Set ℝ} (hU : IsOpen U)
    (hne : ∀ l ∈ U, deriv K l ≠ 0) : ∀ n, ContDiffOn ℝ ∞ (kder K n) U := by
  have hdK : ContDiff ℝ ∞ (deriv K) := by simpa using hK.iterate_deriv 1
  intro n
  induction n with
  | zero => exact (hdK.pow 2).contDiffOn
  | succ n ih =>
    exact (ih.deriv_of_isOpen hU (by simp)).div hdK.contDiffOn hne

/-- One step back: a function of zero `K`-derivative relative to a polynomial
is that polynomial, once it agrees at one point. -/
theorem kder_step {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {a b : ℝ}
    (hne : ∀ l ∈ Ioo a b, deriv K l ≠ 0) (F : ℝ[X]) (n : ℕ)
    (hnext : ∀ l ∈ Ioo a b, kder K (n + 1) l = (derivative^[n + 1] F).eval (K l))
    {m : ℝ} (hm : m ∈ Ioo a b) (hm' : kder K n m = (derivative^[n] F).eval (K m)) :
    ∀ l ∈ Ioo a b, kder K n l = (derivative^[n] F).eval (K l) := by
  have hKd : Differentiable ℝ K := hK.differentiable (by simp)
  have hsm := kder_contDiffOn hK isOpen_Ioo hne n
  have hdiff : DifferentiableOn ℝ (kder K n) (Ioo a b) := hsm.differentiableOn (by simp)
  set g : ℝ → ℝ := fun l => kder K n l - (derivative^[n] F).eval (K l) with hg
  have hgd : ∀ l ∈ Ioo a b, HasDerivAt g 0 l := by
    intro l hl
    have h1 : HasDerivAt (kder K n) (deriv (kder K n) l) l :=
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hl)).hasDerivAt
    have h2 := ((derivative^[n] F).hasDerivAt (K l)).comp l (hKd l).hasDerivAt
    have h3 := h1.sub h2
    have hk1 : deriv (kder K n) l = kder K (n + 1) l * deriv K l := by
      show _ = deriv (kder K n) l / deriv K l * deriv K l
      rw [div_mul_cancel₀ _ (hne l hl)]
    rw [hk1, hnext l hl, Function.iterate_succ_apply', sub_self] at h3
    exact h3
  intro l hl
  have := isOpen_Ioo.is_const_of_deriv_eq_zero (isPreconnected_Ioo)
    (fun l hl => (hgd l hl).differentiableAt.differentiableWithinAt)
    (fun l hl => (hgd l hl).deriv) hl hm
  simp only [hg] at this
  linarith [hm']

theorem eventually_Ioo {y : ℝ} {p : ℝ → Prop} (h : ∀ᶠ l in nhds y, p l) :
    ∃ δ > 0, ∀ l ∈ Ioo (y - δ) (y + δ), p l := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ, hδ, fun l hl => hsub ?_⟩
  rwa [Real.ball_eq_Ioo]

theorem Ioo_mono_radius {x ε ε' : ℝ} (h : ε' ≤ ε) :
    Ioo (x - ε') (x + ε') ⊆ Ioo (x - ε) (x + ε) := fun l hl =>
  ⟨by linarith [hl.1], by linarith [hl.2]⟩

/-- Gluing on a component: one law on the whole of `(a,b)`. -/
theorem law_glue {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {a b : ℝ} (hab : a < b)
    (hne : ∀ l ∈ Ioo a b, deriv K l ≠ 0) (hloc : LocalLaws K) :
    ∃ F : ℝ → ℝ, CubicLaw F ∧ ∀ l ∈ Ioo a b, deriv K l ^ 2 = F (K l) := by
  have hKd : Differentiable ℝ K := hK.differentiable (by simp)
  -- a law on a small interval around any point of (a,b), inside (a,b)
  have hlaw : ∀ x ∈ Ioo a b, ∀ ε > 0, ∃ c e : ℝ, c < e ∧
      Ioo c e ⊆ Ioo (x - ε) (x + ε) ∧ Ioo c e ⊆ Ioo a b ∧
      ∃ F : ℝ → ℝ, CubicLaw F ∧ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧ (∀ t, F t = p.eval t) ∧
        ∀ l ∈ Ioo c e, deriv K l ^ 2 = p.eval (K l) := by
    intro x hx ε hε
    set ε' := min ε (min (x - a) (b - x)) with hε'
    have hε'pos : 0 < ε' := lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    obtain ⟨c, e, hce, hsub, F, hF, hFl⟩ := hloc x (hne x hx) ε' hε'pos
    obtain ⟨p, hp, hFp⟩ := cubicLaw_poly hF
    refine ⟨c, e, hce, hsub.trans (Ioo_mono_radius (min_le_left _ _)), ?_, F, hF, p, hp, hFp,
      fun l hl => (hFl l hl).trans (hFp _)⟩
    intro l hl
    have := hsub hl
    have h1 : ε' ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε' ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- the fourth K-derivative vanishes on (a,b)
  have hsm := kder_contDiffOn hK isOpen_Ioo hne
  have h4 : ∀ x ∈ Ioo a b, kder K 4 x = 0 := by
    intro x hx
    by_contra hne4
    have hc : ContinuousAt (kder K 4) x :=
      ((hsm 4).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx))
    obtain ⟨ε, hε, hεne⟩ := eventually_Ioo (hc.eventually_ne hne4)
    obtain ⟨c, e, hce, hsub, hsubab, F, _, p, hp, _, hpl⟩ := hlaw x hx ε hε
    obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo c e := ⟨(c + e) / 2, by constructor <;> linarith⟩
    have := kder_eq_of_law hKd isOpen_Ioo (fun l hl => hne l (hsubab hl)) p hpl 4 y hy
    rw [iterate_derivative_eq_zero (by omega), eval_zero] at this
    exact hεne y (hsub hy) this
  -- one law near the middle, propagated back to (DK)^2
  obtain ⟨c, e, hce, -, hsubab, F, hF, p, hp, hFp, hpl⟩ :=
    hlaw ((a + b) / 2) ⟨by linarith, by linarith⟩ ((b - a) / 2) (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y ∈ Ioo c e := ⟨(c + e) / 2, by constructor <;> linarith⟩
  have hJ := kder_eq_of_law hKd isOpen_Ioo (fun l hl => hne l (hsubab hl)) p hpl
  have e4 : ∀ l ∈ Ioo a b, kder K 4 l = (derivative^[4] p).eval (K l) := by
    intro l hl
    rw [iterate_derivative_eq_zero (by omega), eval_zero, h4 l hl]
  have e3 := kder_step hK hne p 3 e4 (hsubab hy) (hJ 3 y hy)
  have e2 := kder_step hK hne p 2 e3 (hsubab hy) (hJ 2 y hy)
  have e1 := kder_step hK hne p 1 e2 (hsubab hy) (hJ 1 y hy)
  have e0 := kder_step hK hne p 0 e1 (hsubab hy) (hJ 0 y hy)
  refine ⟨F, hF, fun l hl => ?_⟩
  have := e0 l hl
  simp only [kder, Function.iterate_zero, id] at this
  rw [this, hFp]

/-- Exponential Grönwall towards a right endpoint where `K` reaches a repeated root. -/
theorem gronwall_right {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {m b r α β : ℝ} (hmb : m < b)
    (hlaw : ∀ l ∈ Icc m b, deriv K l ^ 2 = (K l - r) ^ 2 * (α * K l + β)) (hb : K b = r) :
    K m = r := by
  have hKd : Differentiable ℝ K := hK.differentiable (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun l => α * K l + β) (s := Icc m b)
    ((continuous_const.mul hKd.continuous).add continuous_const).continuousOn
  set c : ℝ := 1 + |M|
  set z : ℝ → ℝ := fun l => (K l - r) ^ 2 * Real.exp (c * l)
  have hz : ∀ l, HasDerivAt z ((2 * (K l - r) * deriv K l + c * (K l - r) ^ 2) *
      Real.exp (c * l)) l := by
    intro l
    have h1 := ((hKd l).hasDerivAt.sub_const r).pow 2
    have h2 := ((hasDerivAt_id l).const_mul c).exp
    convert h1.mul h2 using 1
    · ext x; simp [z]
    · simp only [id, Pi.pow_apply, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
  have hmono : MonotoneOn z (Icc m b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc m b)
      (fun l _ => (hz l).continuousAt.continuousWithinAt)
      (fun l _ => (hz l).differentiableAt.differentiableWithinAt) ?_
    intro l hl
    rw [interior_Icc] at hl
    rw [(hz l).deriv]
    apply mul_nonneg _ (Real.exp_pos _).le
    have hl' : l ∈ Icc m b := Ioo_subset_Icc_self hl
    have hb1 : |α * K l + β| ≤ |M| := by
      have := hM l hl'
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self M)
    have hsq : deriv K l ^ 2 ≤ (K l - r) ^ 2 * |M| := by
      rw [hlaw l hl']
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb1) (sq_nonneg _)
    nlinarith [sq_nonneg (K l - r + deriv K l), sq_nonneg (K l - r)]
  have hle := hmono ⟨le_rfl, hmb.le⟩ ⟨hmb.le, le_rfl⟩ hmb.le
  simp only [z, hb, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul] at hle
  have hpos := Real.exp_pos (c * m)
  have : (K m - r) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (K m - r)]) (sq_nonneg _)
  have := (pow_eq_zero_iff two_ne_zero).mp this
  linarith

/-- Exponential Grönwall from a left endpoint where `K` sits at a repeated root. -/
theorem gronwall_left {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {a m r α β : ℝ} (ham : a < m)
    (hlaw : ∀ l ∈ Icc a m, deriv K l ^ 2 = (K l - r) ^ 2 * (α * K l + β)) (ha : K a = r) :
    K m = r := by
  have hKd : Differentiable ℝ K := hK.differentiable (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun l => α * K l + β) (s := Icc a m)
    ((continuous_const.mul hKd.continuous).add continuous_const).continuousOn
  set c : ℝ := 1 + |M|
  set z : ℝ → ℝ := fun l => (K l - r) ^ 2 * Real.exp (-(c * l))
  have hz : ∀ l, HasDerivAt z ((2 * (K l - r) * deriv K l - c * (K l - r) ^ 2) *
      Real.exp (-(c * l))) l := by
    intro l
    have h1 := ((hKd l).hasDerivAt.sub_const r).pow 2
    have h2 := ((hasDerivAt_id l).const_mul c).neg.exp
    convert h1.mul h2 using 1
    · ext x; simp [z]
    · simp only [id, Pi.pow_apply, Pi.neg_apply, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
  have hanti : AntitoneOn z (Icc a m) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a m)
      (fun l _ => (hz l).continuousAt.continuousWithinAt)
      (fun l _ => (hz l).differentiableAt.differentiableWithinAt) ?_
    intro l hl
    rw [interior_Icc] at hl
    rw [(hz l).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hl' : l ∈ Icc a m := Ioo_subset_Icc_self hl
    have hb1 : |α * K l + β| ≤ |M| := by
      have := hM l hl'
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self M)
    have hsq : deriv K l ^ 2 ≤ (K l - r) ^ 2 * |M| := by
      rw [hlaw l hl']
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb1) (sq_nonneg _)
    nlinarith [sq_nonneg (K l - r - deriv K l), sq_nonneg (K l - r)]
  have hle := hanti ⟨le_rfl, ham.le⟩ ⟨ham.le, le_rfl⟩ ham.le
  simp only [z, ha, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul] at hle
  have hpos := Real.exp_pos (-(c * m))
  have : (K m - r) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (K m - r)]) (sq_nonneg _)
  have := (pow_eq_zero_iff two_ne_zero).mp this
  linarith

/-- No law allows two turning values bounding an arc of `DK ≠ 0`. -/
theorem law_endpoints {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {a b : ℝ} (hab : a < b)
    (ha : deriv K a = 0) (hb : deriv K b = 0) (hne : ∀ l ∈ Ioo a b, deriv K l ≠ 0)
    {F : ℝ → ℝ} (hF : CubicLaw F) (hlaw : ∀ l ∈ Ioo a b, deriv K l ^ 2 = F (K l)) : False := by
  have hdK : Continuous (deriv K) := hK.continuous_deriv (by simp)
  obtain ⟨p, -, hFp⟩ := cubicLaw_poly hF
  have hFc : Continuous F := by
    have : F = fun x => p.eval x := funext hFp
    rw [this]; exact p.continuous
  have hclosed : IsClosed {l | deriv K l ^ 2 = F (K l)} :=
    isClosed_eq (hdK.pow 2) (hFc.comp hK.continuous)
  have hIcc : ∀ l ∈ Icc a b, deriv K l ^ 2 = F (K l) := by
    intro l hl
    rw [← closure_Ioo hab.ne] at hl
    exact (closure_minimal (fun x hx => hlaw x hx) hclosed) hl
  have hFa : F (K a) = 0 := by rw [← hIcc a ⟨le_rfl, hab.le⟩, ha]; norm_num
  have hFb : F (K b) = 0 := by rw [← hIcc b ⟨hab.le, le_rfl⟩, hb]; norm_num
  have hKab : K a ≠ K b := by
    intro h
    obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero hab hK.continuous.continuousOn h
    exact hne c hc hc'
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  -- a law vanishing identically is impossible
  have hzero : ∀ α β : ℝ, α * K a + β = 0 → α * K b + β = 0 → α = 0 ∧ β = 0 := by
    intro α β h1 h2
    have : α * (K a - K b) = 0 := by linarith
    have hα : α = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hKab)
    exact ⟨hα, by rw [hα] at h1; linarith⟩
  rcases hF with ⟨α, β, h⟩ | ⟨r, α, β, h⟩
  · rw [h] at hFa hFb
    obtain ⟨rfl, rfl⟩ := hzero α β hFa hFb
    have := hlaw _ hmid
    rw [h] at this
    simp at this
    exact hne _ hmid this
  · rw [h] at hFa hFb
    have hlawIcc : ∀ l ∈ Icc a b, deriv K l ^ 2 = (K l - r) ^ 2 * (α * K l + β) := fun l hl =>
      (hIcc l hl).trans (h _)
    have hmr : K ((a + b) / 2) ≠ r := by
      intro hm
      have := hlaw _ hmid
      rw [h, hm] at this
      simp at this
      exact hne _ hmid this
    by_cases hra : K a = r
    · exact hmr (gronwall_left hK hmid.1 (fun l hl => hlawIcc l ⟨hl.1, hl.2.trans hmid.2.le⟩) hra)
    by_cases hrb : K b = r
    · exact hmr (gronwall_right hK hmid.2 (fun l hl => hlawIcc l ⟨hmid.1.le.trans hl.1, hl.2⟩) hrb)
    have h1 : α * K a + β = 0 :=
      (mul_eq_zero.mp hFa).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hra))
    have h2 : α * K b + β = 0 :=
      (mul_eq_zero.mp hFb).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hrb))
    obtain ⟨rfl, rfl⟩ := hzero α β h1 h2
    have := hlaw _ hmid
    rw [h] at this
    simp at this
    exact hne _ hmid this

/-- A point of `DK ≠ 0` on a periodic `K` lies between two turning points. -/
theorem exists_turning {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {L : ℝ} (hL : 0 < L)
    (hper : Function.Periodic K L) {x : ℝ} (hx : deriv K x ≠ 0) :
    ∃ a b, a < x ∧ x < b ∧ deriv K a = 0 ∧ deriv K b = 0 ∧ ∀ l ∈ Ioo a b, deriv K l ≠ 0 := by
  have hdK : Continuous (deriv K) := hK.continuous_deriv (by simp)
  have hZ : IsClosed {l | deriv K l = 0} := isClosed_eq hdK continuous_const
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_deriv_eq_zero (show x < x + L by linarith)
    hK.continuous.continuousOn (hper x).symm
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_deriv_eq_zero (show x - L < x by linarith)
    hK.continuous.continuousOn (hper.sub_eq x)
  set S := {l | deriv K l = 0} ∩ Ici x
  set S' := {l | deriv K l = 0} ∩ Iic x
  have hS : IsClosed S := hZ.inter isClosed_Ici
  have hS' : IsClosed S' := hZ.inter isClosed_Iic
  have hSne : S.Nonempty := ⟨c₁, hc₁', hc₁.1.le⟩
  have hS'ne : S'.Nonempty := ⟨c₀, hc₀', hc₀.2.le⟩
  have hSb : BddBelow S := ⟨x, fun l hl => hl.2⟩
  have hS'b : BddAbove S' := ⟨x, fun l hl => hl.2⟩
  have hbm := hS.csInf_mem hSne hSb
  have ham := hS'.csSup_mem hS'ne hS'b
  have hxb : x < sInf S := lt_of_le_of_ne hbm.2 (fun h => hx (h ▸ hbm.1))
  have hax : sSup S' < x := lt_of_le_of_ne ham.2 (fun h => hx (h.symm ▸ ham.1))
  refine ⟨sSup S', sInf S, hax, hxb, ham.1, hbm.1, fun l hl hl0 => ?_⟩
  rcases le_total x l with h | h
  · exact absurd (csInf_le hSb ⟨hl0, h⟩) (not_le.mpr hl.2)
  · exact absurd (le_csSup hS'b ⟨hl0, h⟩) (not_le.mpr hl.1)

/-- Local laws on a smooth periodic `K` force `DK = 0`. -/
theorem deriv_eq_zero_of_laws {K : ℝ → ℝ} (hK : ContDiff ℝ ∞ K) {L : ℝ} (hL : 0 < L)
    (hper : Function.Periodic K L) (hloc : LocalLaws K) : ∀ x, deriv K x = 0 := by
  intro x
  by_contra hx
  obtain ⟨a, b, hax, hxb, ha, hb, hne⟩ := exists_turning hK hL hper hx
  have hab : a < b := hax.trans hxb
  obtain ⟨F, hF, hlaw⟩ := law_glue hK hab hne hloc
  exact law_endpoints hK hab ha hb hne hF hlaw

/-- Either a function `G ≥ 0` vanishes on a whole interval, or it is positive on a
smaller interval inside it. -/
theorem dense_alt {G : ℝ → ℝ} (hG : Continuous G) (hnn : ∀ l, 0 ≤ G l) (x ε : ℝ) :
    (∀ l ∈ Ioo (x - ε) (x + ε), G l = 0) ∨
      ∃ y δ : ℝ, 0 < δ ∧ Ioo (y - δ) (y + δ) ⊆ Ioo (x - ε) (x + ε) ∧
        ∀ l ∈ Ioo (y - δ) (y + δ), 0 < G l := by
  by_cases h : ∀ l ∈ Ioo (x - ε) (x + ε), G l = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨y, hy, hGy⟩ := h
  have hpos : 0 < G y := lt_of_le_of_ne (hnn y) (Ne.symm hGy)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := eventually_Ioo (continuousAt_const.eventually_lt hG.continuousAt hpos)
  set δ := min δ₁ (min (y - (x - ε)) (x + ε - y))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  have h1 : δ ≤ y - (x - ε) := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ x + ε - y := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨y, δ, hδ, fun l hl => ⟨by linarith [hl.1], by linarith [hl.2]⟩, fun l hl => ?_⟩
  exact hδ₁' l (Ioo_mono_radius (min_le_left _ _) hl)

end QS.RankTransverse
