module

public import QS.Proofs.DefiniteChartPolar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Simultaneous correction of the two angular velocities.

For the original signed density j and longitudinal speed q, put J = mean(j),
M = mean(jq), Q = M/J. With c the nonzero coefficient of the primitive, the
old angular speed is c/j. A primitive of j/J − 1 corrects this to c/J.
Correct the longitude in the original coordinates using (jQ − jq)/c. This
incorporates the change of measure in the second average. The positive flux
density H is M up to an orientation sign, absorbed by a reflection. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk
open scoped ContDiff Topology

noncomputable section

structure Straight (q j : ℝ × ℝ → ℝ) (c r : ℝ) (H Q : ℝ → ℝ)
    (T : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ → ℝ) : Prop where
  pos : 0 < r
  smooth_H : ContDiffOn ℝ ∞ H (Ico 0 r)
  smooth_Q : ContDiffOn ℝ ∞ Q (Ico 0 r)
  pos_H : ∀ t ∈ Ico 0 r, 0 < H t
  ne_Q : ∀ t ∈ Ico 0 r, Q t ≠ 0
  smooth_T : ContDiffOn ℝ ∞ T (disc r)
  smooth_L : ContDiffOn ℝ ∞ L (disc r)
  T_zero : T 0 = 0
  L_zero : L 0 = 0
  inj : Function.Injective (fderiv ℝ T 0)
  radius : ∀ z ∈ disc r, ψ (T z) = flux H (ψ z)
  longitude : ∀ z ∈ disc r, q z + (c / j z) * fderiv ℝ L z (R z) = Q (ψ z)
  transverse : ∀ z ∈ disc r, (c / j z) • fderiv ℝ T z (R z) =
    (Q (ψ z) * (c / H (ψ z))) • R (T z)

variable {q j : ℝ × ℝ → ℝ} {c r σ : ℝ}

private theorem straight_on (hr : 0 < r) (hc : c ≠ 0)
    (hq : ContDiffOn ℝ ∞ q (disc r)) (hj : ContDiffOn ℝ ∞ j (disc r))
    (hj0 : ∀ z ∈ disc r, j z ≠ 0)
    (hσ : σ * σ = 1) (hJ : ∀ z ∈ disc r, avg j z ≠ 0)
    (hM : ∀ z ∈ disc r, 0 < σ * avg (j * q) z) :
    ∃ H Q T L, Straight q j c r H Q T L := by
  let M := avg (j * q)
  let J := avg j
  let H := profile (fun z => σ * M z)
  let Q := profile (fun z => M z / J z)
  have hrH : Radial r (fun z => σ * M z) := fun z hz w hw he =>
    congrArg (σ * ·) (avg_radial _ _ z hz w hw he)
  have hrQ : Radial r (fun z => M z / J z) := by
    intro z hz w hw he
    exact congrArg₂ (· / ·) (avg_radial _ _ z hz w hw he) (avg_radial _ _ z hz w hw he)
  have hjq : ContDiffOn ℝ ∞ (j * q) (disc r) := hj.mul hq
  have hMs : ContDiffOn ℝ ∞ M (disc r) := smooth_avg hjq
  have hJs : ContDiffOn ℝ ∞ J (disc r) := smooth_avg hj
  have hHs : ContDiffOn ℝ ∞ H (Ico 0 r) :=
    smooth_profile (contDiffOn_const.mul hMs) hrH
  have hQs : ContDiffOn ℝ ∞ Q (Ico 0 r) := smooth_profile (hMs.div hJs hJ) hrQ
  have hHp : ∀ t ∈ Ico 0 r, 0 < H t := fun _ ht => hM _ (axis_mem ht)
  have hMn : ∀ z ∈ disc r, M z ≠ 0 := fun _ hz => right_ne_zero_of_mul (hM _ hz).ne'
  have hQn : ∀ t ∈ Ico 0 r, Q t ≠ 0 :=
    fun _ ht => div_ne_zero (hMn _ (axis_mem ht)) (hJ _ (axis_mem ht))
  let α := fun z => primitive j z / J z
  let T := polar σ H α
  let L := fun z => (primitive j z * (M z / J z) - primitive (j * q) z) / c
  have ha : ContDiffOn ℝ ∞ α (disc r) := (smooth_primitive hj).div hJs hJ
  have hL : ContDiffOn ℝ ∞ L (disc r) :=
    (((smooth_primitive hj).mul (hMs.div hJs hJ)).sub (smooth_primitive hjq)).div_const c
  have hT : ContDiffOn ℝ ∞ T (disc r) := smooth_polar _ hHs hHp ha
  refine ⟨H, Q, T, L, hr, hHs, hQs, hHp, hQn, hT, hL, by simp [T, polar, flipV],
    by simp [L], polar_inj hr hσ hHs hHp ha (by simp [α]),
    fun z hz => psi_polar hσ hHs hHp α hz, ?_, ?_⟩
  · intro z hz
    have hder : HasDerivAt (fun t => L (rot t z))
        (((j z - J z) * (M z / J z) - ((j * q) z - M z)) / c) 0 := by
      simp only [L, M, J, avg_rot]
      exact (((derivative_primitive hj hz).mul_const _).sub
        (derivative_primitive hjq hz)).div_const c
    have he : Q (ψ z) = M z / J z := (hrQ.eq_profile hz).symm
    rw [(rot_derivative ((hL.contDiffAt ((open_disc _).mem_nhds hz)).differentiableAt
      (by simp))).unique hder, he, Pi.mul_apply]
    have h1 : J z ≠ 0 := hJ z hz
    have h2 := hj0 z hz
    field_simp
    ring
  · intro z hz
    have h1 : J z ≠ 0 := hJ z hz
    have h2 := hj0 z hz
    have h3 := hMn z hz
    have h4 : σ ≠ 0 := left_ne_zero_of_mul (hσ.trans_ne one_ne_zero)
    have hd : HasDerivAt (fun t => α (rot t z)) (j z / J z - 1) 0 := by
      rw [show j z / J z - 1 = (j z - J z) / J z by rw [sub_div, div_self h1]]
      simp only [α, J, avg_rot]
      exact (derivative_primitive hj hz).div_const _
    have he : Q (ψ z) = M z / J z := (hrQ.eq_profile hz).symm
    have he' : H (ψ z) = σ * M z := (hrH.eq_profile hz).symm
    rw [polar_derivative hσ ((hT.contDiffAt ((open_disc _).mem_nhds hz)).differentiableAt
      (by simp)) hd, smul_smul, he, he']
    congr 1
    field_simp
    linear_combination hσ

theorem exists_straight (hc : c ≠ 0) (hr : 0 < r) (hq : ContDiffOn ℝ ∞ q (disc r))
    (hj : ContDiffOn ℝ ∞ j (disc r)) (hj0 : ∀ z ∈ disc r, j z ≠ 0) (hq0 : q 0 ≠ 0) :
    ∃ r' H Q T L, disc r' ⊆ disc r ∧ Straight q j c r' H Q T L := by
  have hn := hj0 0 (zero_disc hr)
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * (j 0 * q 0) := by
    rcases (mul_ne_zero hn hq0).lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by simpa⟩
  have hm := (open_disc r).mem_nhds (zero_disc hr)
  have hJ := (smooth_avg hj).continuousOn.continuousAt hm
  have hM : ContinuousAt (fun z => σ * avg (j * q) z) 0 :=
    continuousAt_const.mul ((smooth_avg (hj.mul hq)).continuousOn.continuousAt hm)
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ disc r ∧ avg j z ≠ 0 ∧ 0 < σ * avg (j * q) z :=
    ((open_disc _).eventually_mem (zero_disc hr)).and
      ((hJ.eventually_ne (by simpa using hn)).and (hM.eventually (lt_mem_nhds (by simpa))))
  obtain ⟨d, hd, hs⟩ := small_disc hev
  have hsub : disc d ⊆ disc r := fun _ hz => (hs _ hz).1
  obtain ⟨H,Q,T,L,h⟩ := straight_on hd hc (hq.mono hsub) (hj.mono hsub)
    (fun _ hz => hj0 _ (hsub hz)) hσ (fun _ hz => (hs _ hz).2.1) (fun _ hz => (hs _ hz).2.2)
  exact ⟨d, H, Q, T, L, hsub, h⟩

end

end QS.DefiniteDisk.Chart
