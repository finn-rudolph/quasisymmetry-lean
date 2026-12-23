module

public import QS.Proofs.RankMixedJets
public import QS.Statements.RankOneDisk
public import QS.Statements.BinormalMixedRigidity
public import QS.Proofs.RankMixedRows
import QS.Proofs.RankMixedConstant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! `BinormalMixedRigidity` from `Row32Identity`, `NoMovingArc` and the free identities of
`RankOneDisk`.

1. **No moving arc.** If `Dk(l) ≠ 0` at some `l ∈ J`, then `Dk ≠ 0` on an interval around `l`
   inside the open set `J`, where all hypotheses of `BinormalMixedRigidity` restrict;
   `NoMovingArc` excludes it. So `Dk = 0` on `J`, and `k = κ` is constant on the preconnected
   open set `J`.
2. **Constant `w`.** With `x = 0`, `w = κ²` on `J`, the undivided equations (`R₂₁` through
   `RankOneDisk`, `R₃₂` through `Row32Identity` at `Q = DQ = 0`) give `y y' = -e w m/4`,
   `m' = 1 + 2y/w`, `a = (w/4) y'` and `(w/4) y'' = φ`, quadratic in `m` with `m²` coefficient
   `3 v w ≠ 0`. `RankMixed.const_of_ode` makes `y = τ - I` constant on `J`.

Only `v > 0` is used from `v ≥ e²/8`, so the equality case is included. -/

public section

namespace QS.RankMixed

open QS.RankOne

/-- The hypotheses of `BinormalMixedRigidity` restrict to open subsets. -/
theorem regularOn_mono {d : RankOne.Data} {I J : Set ℝ} (reg : d.RegularOn J) (hI : IsOpen I)
    (hIJ : I ⊆ J) : d.RegularOn I :=
  ⟨hI, fun l hl => reg.positive l (hIJ hl), reg.curvature.mono hIJ, reg.torsion.mono hIJ,
    reg.tilt.mono hIJ, fun hb n h1 h2 => (reg.free hb n h1 h2).mono hIJ⟩

theorem mixedRowsOn_mono {d : RankOne.Data} {I J : Set ℝ} (rows : d.MixedRowsOn J) (hIJ : I ⊆ J) :
    d.MixedRowsOn I :=
  ⟨fun l hl => rows.1 l (hIJ hl), fun l hl => rows.2 l (hIJ hl)⟩

/-- Step 1: `Dk = 0` on `J`. -/
theorem deriv_k_eq_zero (moving : NoMovingArc) {d : RankOne.Data} {J : Set ℝ} (hL : d.c.InL)
    (he : d.c.e ≠ 0) (reg : d.RegularOn J) (ric : d.RiccatiOn J) (rows : d.MixedRowsOn J) :
    ∀ l ∈ J, deriv d.k l = 0 := by
  intro l hl
  by_contra h0
  have hJ := reg.isOpen
  have hcont : ContinuousOn (deriv d.k) J :=
    reg.curvature.continuousOn_deriv_of_isOpen hJ (by simp)
  have hev : ∀ᶠ t in nhds l, t ∈ J ∧ deriv d.k t ≠ 0 :=
    (hJ.eventually_mem hl).and ((hcont.continuousAt (hJ.mem_nhds hl)).eventually_ne h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : ∀ t ∈ Set.Ioo (l - ε) (l + ε), t ∈ J ∧ deriv d.k t ≠ 0 := fun t ht =>
    hball (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [ht.1, ht.2])
  have hsub : Set.Ioo (l - ε) (l + ε) ⊆ J := fun t ht => (hmem t ht).1
  exact moving d (l - ε) (l + ε) (by linarith) hL he (regularOn_mono reg isOpen_Ioo hsub)
    (fun t ht => ric t (hsub ht)) (mixedRowsOn_mono rows hsub) fun t ht => (hmem t ht).2

/-- The equations of `BinormalMixedRigidity` at constant curvature, in the form of `const_of_ode`. -/
abbrev ConstantEquations (d : RankOne.Data) (J : Set ℝ) (κ : ℝ) : Prop :=
    (∀ l ∈ J, y d l * deriv (y d) l = -d.c.e * κ ^ 2 * m d l / 4) ∧
    (∀ l ∈ J, deriv (m d) l = 1 + 2 * y d l / κ ^ 2) ∧
    (∀ l ∈ J, κ ^ 2 / 4 * deriv (deriv (y d)) l =
      (κ ^ 2 * d.c.higher 2 2 / 2 + 3 * d.c.higher 0 4 / κ ^ 2 +
          d.c.e * (κ ^ 2 * (2 * d.c.I + d.c.P / 2 - 1 / 2) - d.c.I ^ 2) / 4) +
        d.c.e * κ ^ 2 / 2 * y d l + d.c.e / 4 * y d l ^ 2 +
        3 * κ ^ 2 * d.c.higher 1 3 / 2 * m d l + 3 * d.c.higher 0 4 * κ ^ 2 * m d l ^ 2)

theorem constant_ode_free (free : FreeRows) (r32 : Row32Identity) {d : RankOne.Data} {J : Set ℝ}
    (hL : d.c.InL) (he : d.c.e ≠ 0) (reg : d.RegularOn J) (ric : d.RiccatiOn J)
    (rows : d.MixedRowsOn J) {κ : ℝ} (hkc : ∀ l ∈ J, d.k l = κ) : ConstantEquations d J κ := by
  have hJ := reg.isOpen
  have hL' := hL
  obtain ⟨hh, hb, _, _, _⟩ := hL'
  -- derivatives vanish where functions agree with simpler ones on the open set J
  have congr : ∀ {f g : ℝ → ℝ}, (∀ t ∈ J, f t = g t) → ∀ l ∈ J, deriv f l = deriv g l :=
    fun {f g} h l hl => (Filter.eventuallyEq_of_mem (hJ.mem_nhds hl) h).deriv_eq
  have hyd : ∀ l ∈ J, DifferentiableAt ℝ (y d) l := fun l hl =>
    ((reg.torsion.sub contDiffOn_const).differentiableOn (by simp)).differentiableAt (hJ.mem_nhds hl)
  have hy'd : ∀ l ∈ J, DifferentiableAt ℝ (deriv (y d)) l := fun l hl =>
    (((reg.torsion.sub contDiffOn_const).deriv_of_isOpen hJ (m := 1) (by simp)).differentiableOn
      (by simp)).differentiableAt (hJ.mem_nhds hl)
  have hkd : ∀ l ∈ J, deriv d.k l = 0 := fun l hl => by
    rw [congr hkc l hl, deriv_const]
  have hw : ∀ l ∈ J, w d l = κ ^ 2 := fun l hl => by simp [w, RankOne.Data.K, hkc l hl]
  have hx : ∀ l ∈ J, x d l = 0 := fun l hl => by simp [x, RankOne.Data.L₀, hkd l hl]
  have hxd : ∀ l ∈ J, deriv (x d) l = 0 := fun l hl => by
    rw [congr hx l hl, deriv_const]
  -- R₂₁: y y' = -e w m / 4
  have hQ : ∀ l ∈ J, Q d l = 0 := fun l hl =>
    (row21_eq_free free d J hL he reg ric l hl).symm.trans (rows.1 l hl).2.1
  have hE : ∀ t ∈ J, E d t = y d t ^ 2 + κ ^ 2 / 4 := fun t ht => by
    simp only [E, G, hx t ht, hw t ht]
    ring
  have hEd : ∀ l ∈ J, deriv (E d) l = 2 * y d l * deriv (y d) l := fun l hl => by
    rw [congr hE l hl]
    have : HasDerivAt (fun t => y d t ^ 2 + κ ^ 2 / 4) (2 * y d l * deriv (y d) l) l := by
      convert ((hyd l hl).hasDerivAt.pow 2).add_const (κ ^ 2 / 4) using 1
      push_cast
      ring
    exact this.deriv
  have h1 : ∀ l ∈ J, y d l * deriv (y d) l = -d.c.e * κ ^ 2 * m d l / 4 := fun l hl => by
    have := hQ l hl
    rw [Q, hEd l hl, hw l hl] at this
    linear_combination this / 8
  -- the tilt law
  have h2 : ∀ l ∈ J, deriv (m d) l = 1 + 2 * y d l / κ ^ 2 := fun l hl => by
    have hm : m d = fun t => -d.s t := rfl
    rw [hm, deriv.fun_neg, ric l hl, hh, hb]
    simp only [RankOne.Data.K, hkc l hl, y]
    ring
  refine ⟨h1, h2, ?_⟩
  -- R₃₂: Da = φ, and a = (w/4) y' at constant w
  have hQd : ∀ l ∈ J, deriv (Q d) l = 0 := fun l hl => by
    rw [congr hQ l hl, deriv_const]
  have hS : ∀ t ∈ J, S d t = 2 * y d t ^ 3 + κ ^ 2 / 4 * y d t := fun t ht => by
    simp only [S, E, G, hx t ht, hxd t ht, hw t ht]
    ring
  have hSd : ∀ l ∈ J, deriv (S d) l = (6 * y d l ^ 2 + κ ^ 2 / 4) * deriv (y d) l := fun l hl => by
    rw [congr hS l hl]
    have : HasDerivAt (fun t => 2 * y d t ^ 3 + κ ^ 2 / 4 * y d t)
        ((6 * y d l ^ 2 + κ ^ 2 / 4) * deriv (y d) l) l := by
      convert (((hyd l hl).hasDerivAt.pow 3).const_mul 2).add
        ((hyd l hl).hasDerivAt.const_mul (κ ^ 2 / 4)) using 1
      push_cast
      ring
    exact this.deriv
  have ha : ∀ t ∈ J, a d t = κ ^ 2 / 4 * deriv (y d) t := fun t ht => by
    simp only [a, hSd t ht, hw t ht, hx t ht]
    linear_combination (6 * y d t) * h1 t ht
  have had : ∀ l ∈ J, deriv (a d) l = κ ^ 2 / 4 * deriv (deriv (y d)) l := fun l hl => by
    rw [congr ha l hl, deriv_const_mul _ (hy'd l hl)]
  intro l hl
  have hr := r32 d J hL he reg ric (fun t ht => (rows.1 t ht).1) l hl
  rw [(rows.1 l hl).2.2.2.2, hQ l hl, hQd l hl, had l hl] at hr
  have hG : G d l = y d l ^ 2 := by simp [G, hx l hl]
  simp only [φ, hw l hl, hG] at hr
  linear_combination hr / 4

/-- `BinormalMixedRigidity` from the free identities of `RankOneDisk`, the third-degree row and
moving-arc exclusion. -/
theorem rigidity_of_free (free : FreeRows) (r32 : Row32Identity) (moving : NoMovingArc) :
    BinormalMixedRigidity := by
  intro d J hne hpc hL he reg ric rows
  have hJ := reg.isOpen
  obtain ⟨l₀, hl₀⟩ := hne
  have hk0 := deriv_k_eq_zero moving hL he reg ric rows
  have hkc : ∀ l ∈ J, d.k l = d.k l₀ := fun l hl =>
    hJ.is_const_of_deriv_eq_zero hpc (reg.curvature.differentiableOn (by simp)) (fun t ht => hk0 t ht)
      hl hl₀
  have hκ : 0 < d.k l₀ := reg.positive l₀ hl₀
  obtain ⟨h1, h2, h3⟩ := constant_ode_free free r32 hL he reg ric rows hkc
  have hv : 0 < d.c.higher 0 4 := lt_of_lt_of_le (by positivity) hL.2.2.2.1
  have hy := const_of_ode hJ hpc (y := y d) (m := m d) he (pow_ne_zero 2 hκ.ne')
    (γ := 3 * d.c.higher 0 4 * d.k l₀ ^ 2) (by positivity)
    ((reg.torsion.sub contDiffOn_const).of_le (by simp))
    (((reg.tilt.neg).differentiableOn (by simp))) h1 h2 h3
  refine ⟨d.k l₀, d.τ l₀, hκ, fun l hl => ⟨hkc l hl, ?_⟩⟩
  have := hy l hl l₀ hl₀
  simp only [y] at this
  linarith

theorem rigidity_of (disk : RankOneDisk) (r32 : Row32Identity) (moving : NoMovingArc) :
    BinormalMixedRigidity :=
  rigidity_of_free disk.2 r32 moving

end QS.RankMixed
