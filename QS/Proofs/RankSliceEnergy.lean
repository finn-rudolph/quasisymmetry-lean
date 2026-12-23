module

public import QS.Defs.BinormalMoments
public import QS.Defs.RankOneRows
public import QS.Proofs.PeriodicMomentIdentities
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary steps in part one of `BinormalSliceRigidity`. For L data with `e = 0` on the whole
line:

* smoothness of `w = k²`, `x = Dk/k`, `y = τ - I`, `m = -s`, and `Dw = 2wx`;
* the drift `Dm = 1 + 2y/w` from the tilt law (`h = 1`, `b = 0`);
* `4 DE + w d₃ = 0` from the recentered identity of `RankOneDisk` (`FreeIdentitiesOn.recentered`)
  and `R₂₁ = 0`;
* periodicity: `d₃ = 0`, so `E` is constant, and `E > 0`.

The energy of the data is `Moments.r x y + w/4`. -/

namespace QS.RankSlice

open scoped ContDiff

variable {d : RankOne.Data}

/-! ### Smoothness on the whole line -/

public theorem k_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.k :=
  contDiffOn_univ.mp reg.curvature

public theorem τ_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.τ :=
  contDiffOn_univ.mp reg.torsion

public theorem s_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.s :=
  contDiffOn_univ.mp reg.tilt

public theorem k_pos (reg : d.RegularOn Set.univ) (l : ℝ) : 0 < d.k l :=
  reg.positive l (Set.mem_univ l)

public theorem K_pos (reg : d.RegularOn Set.univ) (l : ℝ) : 0 < d.K l := by
  unfold RankOne.Data.K
  have := k_pos reg l
  positivity

public theorem K_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.K := by
  have hk := k_smooth reg
  show ContDiff ℝ ∞ (fun l => d.k l ^ 2)
  fun_prop

public theorem L₀_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.L₀ := by
  have hk := k_smooth reg
  have hk1 : ContDiff ℝ ∞ (deriv d.k) := hk.deriv'
  show ContDiff ℝ ∞ (fun l => deriv d.k l / d.k l)
  exact hk1.div hk fun l => (k_pos reg l).ne'

public theorem y_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.y := by
  have hτ := τ_smooth reg
  show ContDiff ℝ ∞ (fun l => d.τ l - d.c.I)
  fun_prop

public theorem m_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ (-d.s) :=
  (s_smooth reg).neg

public theorem deriv_K (reg : d.RegularOn Set.univ) (l : ℝ) :
    deriv d.K l = 2 * d.K l * d.L₀ l := by
  have hk := (k_smooth reg).differentiable (by simp)
  have h : HasDerivAt (fun l => d.k l ^ 2) (↑2 * d.k l ^ (2 - 1) * deriv d.k l) l :=
    (hk l).hasDerivAt.pow 2
  change deriv (fun l => d.k l ^ 2) l = _
  rw [h.deriv]
  unfold RankOne.Data.K RankOne.Data.L₀
  have := (k_pos reg l).ne'
  field_simp
  ring

/-- The drift of `m = -s` in L. -/
public theorem deriv_m (hL : d.c.InL) (ric : d.RiccatiOn Set.univ) (l : ℝ) :
    deriv (-d.s) l = 1 + 2 * d.y l / d.K l := by
  obtain ⟨hh, hb, _⟩ := hL
  rw [deriv.neg, ric l (Set.mem_univ l), hh, hb]
  unfold RankOne.Data.y
  ring

public theorem energy_eq_r (l : ℝ) : d.energy l = Moments.r d.L₀ d.y l + d.K l / 4 := by
  unfold RankOne.Data.energy Moments.r RankOne.Data.y
  ring

public theorem energy_smooth (reg : d.RegularOn Set.univ) : ContDiff ℝ ∞ d.energy := by
  have h1 := L₀_smooth reg
  have h2 := y_smooth reg
  have h3 := K_smooth reg
  have : d.energy = fun l => d.L₀ l ^ 2 + d.y l ^ 2 + d.K l / 4 := by
    funext l
    unfold RankOne.Data.energy RankOne.Data.y
    rfl
  rw [this]
  fun_prop

/-! ### Periodicity -/

public theorem L₀_periodic {L : ℝ} (per : d.HasPeriod L) : Function.Periodic d.L₀ L := by
  intro l
  have h1 := PeriodicMoment.periodic_deriv per.curvature l
  unfold RankOne.Data.L₀
  rw [h1, per.curvature l]

public theorem y_periodic {L : ℝ} (per : d.HasPeriod L) : Function.Periodic d.y L := by
  intro l
  unfold RankOne.Data.y
  rw [per.torsion l]

public theorem K_periodic {L : ℝ} (per : d.HasPeriod L) : Function.Periodic d.K L := by
  intro l
  unfold RankOne.Data.K
  rw [per.curvature l]

public theorem energy_periodic {L : ℝ} (per : d.HasPeriod L) : Function.Periodic d.energy L := by
  intro l
  unfold RankOne.Data.energy
  have h1 := L₀_periodic per l
  have h2 := K_periodic per l
  rw [h1, h2, per.torsion l]

/-! ### The second-degree identity -/

/-- `R₂₁ = 4 DE + w d₃` in L at `e = 0` (`FreeIdentitiesOn.recentered`, with `j = 0`). -/
public theorem energy_deriv_row (hL : d.c.InL) (he : d.c.e = 0)
    (free : d.FreeIdentitiesOn Set.univ) (l : ℝ) :
    d.row 2 1 l = 4 * deriv d.energy l + d.K l * d.c.d₃ := by
  obtain ⟨_, hb, hj, _⟩ := hL
  rw [free.recentered hb l (Set.mem_univ l), he, hj]
  ring

/-- Periodicity forces `d₃ = 0` by `4E' = -w d₃` with `w > 0`. -/
public theorem d₃_eq_zero {L : ℝ} (hL : d.c.InL) (he : d.c.e = 0)
    (reg : d.RegularOn Set.univ) (per : d.HasPeriod L) (free : d.FreeIdentitiesOn Set.univ)
    (low : d.LowerRowsOn Set.univ) : d.c.d₃ = 0 := by
  have hE : ∀ l, deriv d.energy l = -(d.K l * d.c.d₃) / 4 := by
    intro l
    have h := energy_deriv_row hL he free l
    rw [(low l (Set.mem_univ l)).2.1] at h
    linarith
  have hp := energy_periodic per 0
  rw [zero_add] at hp
  rcases lt_trichotomy d.c.d₃ 0 with hd | hd | hd
  · have hmono : StrictMono d.energy := strictMono_of_deriv_pos fun l => by
      rw [hE l]
      have := K_pos reg l
      have : d.K l * d.c.d₃ < 0 := mul_neg_of_pos_of_neg this hd
      linarith
    have := hmono per.positive
    rw [hp] at this
    exact absurd this (lt_irrefl _)
  · exact hd
  · have hanti : StrictAnti d.energy := strictAnti_of_deriv_neg fun l => by
      rw [hE l]
      have := K_pos reg l
      have : 0 < d.K l * d.c.d₃ := mul_pos this hd
      linarith
    have := hanti per.positive
    rw [hp] at this
    exact absurd this (lt_irrefl _)

/-- The energy is constant, equal to its value at `0`, and positive. -/
public theorem energy_const {L : ℝ} (hL : d.c.InL) (he : d.c.e = 0)
    (reg : d.RegularOn Set.univ) (per : d.HasPeriod L) (free : d.FreeIdentitiesOn Set.univ)
    (low : d.LowerRowsOn Set.univ) (l : ℝ) : d.energy l = d.energy 0 := by
  have hd := d₃_eq_zero hL he reg per free low
  have hdiff : Differentiable ℝ d.energy := (energy_smooth reg).differentiable (by simp)
  refine is_const_of_deriv_eq_zero hdiff (fun t => ?_) l 0
  have h := energy_deriv_row hL he free t
  rw [(low t (Set.mem_univ t)).2.1, hd] at h
  linarith

public theorem energy_pos (reg : d.RegularOn Set.univ) (l : ℝ) : 0 < d.energy l := by
  rw [energy_eq_r]
  have := K_pos reg l
  have := PeriodicMoment.r_nonneg d.L₀ d.y l
  linarith

/-- The energy relation in the form of `PeriodicMomentRigidity`, `r = E - w/4`. -/
public theorem r_eq {E : ℝ} (hE : ∀ l, d.energy l = E) (l : ℝ) :
    Moments.r d.L₀ d.y l = E - d.K l / 4 := by
  have := energy_eq_r (d := d) l
  rw [hE l] at this
  linarith

/-- If `k` is constant then so is `τ` since at constant `w` continuity makes `y` constant. -/
public theorem constantOn_of_k_const {E : ℝ} (reg : d.RegularOn Set.univ)
    (hE : ∀ l, d.energy l = E) (hk : ∀ l, d.k l = d.k 0) : d.ConstantOn Set.univ := by
  have hkf : d.k = fun _ => d.k 0 := funext hk
  have hL0 : ∀ l, d.L₀ l = 0 := by
    intro l
    unfold RankOne.Data.L₀
    rw [hkf]
    simp
  have hy2 : ∀ l, d.y l ^ 2 = d.y 0 ^ 2 := by
    intro l
    have h1 := hE l
    have h2 := hE 0
    unfold RankOne.Data.energy at h1 h2
    unfold RankOne.Data.y
    rw [hL0 l] at h1
    rw [hL0 0] at h2
    unfold RankOne.Data.K at h1 h2
    rw [hk l] at h1
    linarith
  have hyc : Continuous d.y := (y_smooth reg).continuous
  have hy : ∀ l, d.y l = d.y 0 := by
    intro l
    have h := hy2 l
    have hsq : (d.y l - d.y 0) * (d.y l + d.y 0) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hsq with h0 | h0
    · linarith
    · -- `y l = -y 0`: the intermediate value theorem gives a zero, so `y 0 = 0`
      have hmem : (0 : ℝ) ∈ Set.uIcc (d.y 0) (d.y l) := by
        rw [Set.mem_uIcc]
        rcases le_total 0 (d.y 0) with hy0 | hy0
        · right; constructor <;> linarith
        · left; constructor <;> linarith
      obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hyc.continuousOn hmem
      have h3 := hy2 t
      rw [ht] at h3
      have h4 : d.y 0 = 0 := by nlinarith [sq_nonneg (d.y 0)]
      linarith
  refine ⟨d.k 0, d.τ 0, k_pos reg 0, fun l _ => ⟨hk l, ?_⟩⟩
  have := hy l
  unfold RankOne.Data.y at this
  linarith

end QS.RankSlice
