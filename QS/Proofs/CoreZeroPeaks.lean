module

public import QS.Proofs.CoreZeroPropagate
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefect
import QS.Proofs.AngularDefectCurrent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite order of every extremum of strength on a nonzero speed surface. The nonconstant
analytic function used here is the squared norm of the time derivative of a trajectory. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

def off := b.U \ b.Γ
def live := b.off ∩ {x | b.a (b.s x) ≠ 0}
def F := strengthSq b.B
def rowF : ℕ → E3 → ℝ
  | 0 => b.F
  | n+1 => fun x => fderiv ℝ (rowF n) x (b.B x)

theorem off_open : IsOpen b.off := b.fill.label.isOpen
theorem live_open : IsOpen b.live :=
  (b.core.extended.regular.speed_smooth.continuousOn.comp b.fill.label.smooth.continuousOn
    fun _ hx => label_mem b.fill.band hx).isOpen_inter_preimage b.off_open isClosed_singleton.isOpen_compl

theorem off_scalar : IsScalarMHD b.off b.B b.p := by
  have eq := b.fill.band.equilibrium
  exact ⟨eq.isOpen, eq.field_smooth, eq.pressure_smooth, eq.solenoidal, eq.balance⟩

theorem smooth_F : ContDiffOn ℝ ∞ b.F b.off :=
  b.fill.band.equilibrium.contDiffOn_strengthSq

theorem smooth_rowF (n : ℕ) : ContDiffOn ℝ ∞ (b.rowF n) b.off := by
  induction n with
  | zero => exact b.smooth_F
  | succ n h => exact ZeroMoment.contDiffOn_dir h b.off_scalar.field_smooth b.off_open

theorem F_to_drift {x : E3} (hx : x ∈ b.off) (he : b.rowF 1 x = 0) :
    CoreVariation.driftH b.B b.p x = 0 := by
  have hp := b.off_scalar.pressure_smooth.contDiffAt (b.off_open.mem_nhds hx)
  have hf := b.smooth_F.contDiffAt (b.off_open.mem_nhds hx)
  have d : fderiv ℝ b.p x (b.B x) = 0 := by
    rw [fderiv_eq_inner_gradient, ← b.off_scalar.balance x hx, inner_cross_self_right]
  change fderiv ℝ (fun y => b.p y + b.F y / 2) x (b.B x) = 0
  change fderiv ℝ b.F x (b.B x) = 0 at he
  have h := hf.differentiableAt (by simp)
  simp only [div_eq_mul_inv]
  rw [fderiv_fun_add (hp.differentiableAt (by simp)) (h.mul_const _),
    fderiv_mul_const h, add_apply, smul_apply, d, he, smul_zero, zero_add]

variable {b} {γ : ℝ → E3} {J : Set ℝ} {t : ℝ} {x : E3}

theorem trajectory_F (ha : MagneticTimeAnalytic) (h : IsMagneticTrajectory b.off b.B J γ) :
    AnalyticOnNhd ℝ (fun t => b.F (γ t)) J := by
  intro t ht
  have d := ((ha _ _ _ b.off_scalar).1 _ _ h t ht).deriv
  have a (i : Fin 3) : AnalyticAt ℝ (fun u => deriv γ u i) t :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).analyticAt _).comp d
  have e := (((a 0).pow 2).add ((a 1).pow 2)).add ((a 2).pow 2)
  refine e.congr ?_
  filter_upwards [h.isOpen.mem_nhds ht] with u hu
  have r : deriv γ u = b.B (γ u) := ((h.velocity u hu).hasDerivAt (h.isOpen.mem_nhds hu)).deriv
  simp only [r, F, strengthSq, norm_sq_eq_sum3, Pi.add_apply, Pi.pow_apply]

theorem trajectory_rowF (h : IsMagneticTrajectory b.off b.B J γ) (n : ℕ) :
    ∀ t ∈ J, iteratedDeriv n (fun u => b.F (γ u)) t = b.rowF n (γ t) := by
  induction n with
  | zero => intro u _; simp [rowF]
  | succ n ih =>
    intro t ht
    have e : iteratedDeriv n (fun u => b.F (γ u)) =ᶠ[𝓝 t] fun u => b.rowF n (γ u) := by
      filter_upwards [h.isOpen.mem_nhds ht] with u hu using ih u hu
    rw [iteratedDeriv_succ, e.deriv_eq]
    exact ((dif b.off_open (b.smooth_rowF n) (h.interior ht)).hasFDerivAt.comp_hasDerivAt t
      ((h.velocity t ht).hasDerivAt (h.isOpen.mem_nhds ht))).deriv

theorem other_strength (hx : x ∈ b.off) :
    ∃ z ∈ b.off, b.s z = b.s x ∧ b.F z ≠ b.F x := by
  obtain ⟨y, hy, sy, z, hz, sz, e⟩ := exists_two_strengths b.fill.angular (label_mem b.fill.band hx)
  by_cases p : b.F y = b.F x
  · exact ⟨z, hz, sz, fun q => e (p.trans q.symm)⟩
  exact ⟨y, hy, sy, p⟩

theorem finite_order (ha : MagneticTimeAnalytic) (hx : x ∈ b.live) :
    ∃ n : ℕ, b.rowF (n+1) x ≠ 0 := by
  obtain ⟨z, hz, sz, ne⟩ := other_strength (b := b) hx.1
  have reg := b.core.extended.regular
  obtain ⟨I, f, t, w, hf, h0, ht, f0, ft⟩ := NonzeroJoin.lines_meet_orbits b.fill.band
    b.fill.angular reg (label_mem b.fill.band hx.1) hx.2 ⟨hx.1,rfl⟩ ⟨hz,sz⟩
  have af := trajectory_F (b := b) ha hf
  by_contra! h
  have hd : ∀ n : ℕ, iteratedDeriv n (fun v => b.F (f v) - b.F x) 0 = 0 := by
    rintro (_ | n)
    · simp [f0]
    rw [iteratedDeriv_succ', show deriv (fun v => b.F (f v) - b.F x) =
        deriv (fun v => b.F (f v)) from funext fun _ => deriv_sub_const _,
      ← iteratedDeriv_succ', trajectory_rowF (b := b) hf _ _ h0, f0, h n]
  have e : (fun v => b.F (f v)) =ᶠ[𝓝 0] fun _ => b.F x := by
    let g := fun v => b.F (f v) - b.F x
    have hv : analyticOrderAt g 0 = ⊤ := by
      by_contra hn
      have hc := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        (n := analyticOrderNatAt g 0 + 1) (show AnalyticAt ℝ g 0 from
          (af _ h0).sub analyticAt_const)).mpr fun i _ => hd i
      rw [← Nat.cast_analyticOrderNatAt hn] at hc
      exact (Nat.not_succ_le_self _ (by exact_mod_cast hc))
    exact (analyticOrderAt_eq_top.mp hv).mono fun _ hu => sub_eq_zero.mp hu
  have he := af.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    hf.interval.isPreconnected h0 e ht
  change b.F (f t) = b.F x at he
  rw [ft] at he
  exact ne ((reg.strength_invariant z hz w).symm.trans he)

theorem trajectory_isolated (ha : MagneticTimeAnalytic) (h : IsMagneticTrajectory b.off b.B J γ)
    (ht : t ∈ J) (hl : γ t ∈ b.live) :
    ∀ᶠ u in 𝓝[≠] t, b.F (γ u) ≠ b.F (γ t) := by
  refine ((trajectory_F ha h t ht).eventually_eq_or_eventually_ne
    (analyticAt_const (v := b.F (γ t)))).resolve_left ?_
  intro he
  obtain ⟨n, hn⟩ := finite_order ha hl
  rw [← trajectory_rowF h _ _ ht] at hn
  apply hn
  have hv : (fun u => b.F (γ u)) =ᶠ[𝓝 t] (fun _ => b.F (γ t)) := he
  rw [hv.iteratedDeriv_eq (n+1)]
  simp [iteratedDeriv_const]

end

end QS.CoreZero.Background
