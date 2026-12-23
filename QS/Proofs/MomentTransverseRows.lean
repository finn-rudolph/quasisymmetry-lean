module

public import QS.Proofs.MomentTransverseOmega
public import QS.Proofs.MomentTransverseSums
public import QS.Proofs.MomentTransverseJets
import QS.Lib.Vector3
import QS.Proofs.ZeroMomentTraceCalculus
import QS.Proofs.ZeroMomentTrace
import QS.Proofs.ZeroMomentFrenet
import QS.Proofs.ZeroMomentFrame
import QS.Proofs.ZeroMomentBracket
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! The two evaluations of `dΩ`.

`Ω = d(tr (DB)² + Σ_u |DB u|²)(B) + 2 Σ_u ⟨DB DB u, DB u⟩` (`omegaFrame`), at `η l`:
* `omega_V_param`: `dΩ(V) = (dΦ(V))' + 2 dΦ₃(V)`, since `V = kL` along `η` has `V' = DB V`
  (`[B, V] = 0` on `Γ`).
* `omega_W_param`: `dΩ(W) = (dΦ(W))' + 2 dΦ(T) - (2y/w) dΦ(V) + 2 dΦ₃(W)`, since
  `DB W - W' = 2T - (2y/w) V` along `η` (`[W, B] = 2B - (2y/w)V` on `Γ`).
* `sqFrame_V_eq`: at constant energy, `dΦ(V) = -8S' - 6(wτ)'`; `cubeFrame_V_eq`:
  `dΦ₃(V) = 3(wτ)''`.
* `sqFrame_W_eq`: at constant energy and `dλ(W) = γ`, `dΦ(W) + 2Φ + 8(G/w - Cy) = h` with
  `h = 18w - 12λτ + 18τ² + 6x² - 6x' + 30E - 3λ²/2`; `cubeFrame_W_eq`:
  `-2 dΦ₃(W) - 12y(wτ)'/w = h'`.
* `omega_first`: `dΩ(V) = -8S''`; `omega_second`: `dΩ(W - mV) = -8𝒯'` with the constants of
  `ZeroHessianMoments`. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff Topology
open Set Filter

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}


section Core

variable (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
  (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
include H hη

/-- `dΩ(V) = (dΦ(V))' + 2 dΦ₃(V)` at `η l`. -/
theorem omega_V_param (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam) (l : ℝ) (t n : E3) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.V B (η l)) =
      deriv (fun l => fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l))) l +
        2 * fderiv ℝ (cubeFrame B t n) (η l) (Moments.V B (η l)) := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  set v : ℝ → E3 := fun l => Frenet.curvature η l • Frenet.binormal η l with hv
  have hvV : ∀ l, Moments.V B (η l) = v l := V_eq H hη
  have hvd : HasDerivAt v (Frenet.curvature η l • ((-Frenet.torsion η l) • Frenet.normal η l) +
      deriv (Frenet.curvature η) l • Frenet.binormal η l) l :=
    (hasDerivAt_of_smooth (jets_smooth hs hk).1 l).smul
      (Frenet3.hasDerivAt_binormal hs hu hk l)
  have hDB : fderiv ℝ B (η l) (v l) = deriv v l := by
    rw [hvd.deriv, hv, map_smul, fderiv_field_binormal H hη hlam l, deriv_curvature_eq hs hk]
    module
  have hfun : (fun l => fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l))) =
      fun l => fderiv ℝ (sqFrame B t n) (η l) (v l) := funext fun l => by rw [hvV l]
  rw [hvV l, fderiv_omegaFrame_curve H hη t n hvd.differentiableAt, hfun, hDB]
  ring

/-- `dΩ(W) = (dΦ(W))' + 2 dΦ(T) - (2y/w) dΦ(V) + 2 dΦ₃(W)` at `η l`. -/
theorem omega_W_param (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam) (l : ℝ) (t n : E3) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.W η l) =
      deriv (fun l => fderiv ℝ (sqFrame B t n) (η l) (Moments.W η l)) l +
        2 * fderiv ℝ (sqFrame B t n) (η l) (deriv η l) -
        2 * yf η lam l / wf η l * fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l)) +
        2 * fderiv ℝ (cubeFrame B t n) (η l) (Moments.W η l) := by
  have hs := H.contDiff_param hη
  have hu := hη.norm_deriv H.unit
  have hk := H.curvature_pos hη
  have hk0 : Frenet.curvature η l ≠ 0 := (hk l).ne'
  have hkd := hasDerivAt_of_smooth (jets_smooth hs hk).1 l
  have hvd : HasDerivAt (Moments.W η) ((Frenet.curvature η l)⁻¹ •
      ((-Frenet.curvature η l) • deriv η l + Frenet.torsion η l • Frenet.binormal η l) +
      (-deriv (Frenet.curvature η) l / Frenet.curvature η l ^ 2) • Frenet.normal η l) l :=
    (hkd.inv hk0).smul (Frenet3.hasDerivAt_normal hs hu hk l)
  have hkey : fderiv ℝ B (η l) (Moments.W η l) - deriv (Moments.W η) l =
      (2 : ℝ) • deriv η l - (2 * yf η lam l / wf η l) • Moments.V B (η l) := by
    rw [hvd.deriv, V_eq H hη l]
    unfold Moments.W
    rw [map_smul, fderiv_field_normal H hη hlam l, deriv_curvature_eq hs hk]
    unfold yf wf
    match_scalars <;> field_simp <;> ring
  have hQ : fderiv ℝ (sqFrame B t n) (η l) (fderiv ℝ B (η l) (Moments.W η l)) -
      fderiv ℝ (sqFrame B t n) (η l) (deriv (Moments.W η) l) =
      2 * fderiv ℝ (sqFrame B t n) (η l) (deriv η l) -
        2 * yf η lam l / wf η l * fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l)) := by
    rw [← map_sub, hkey, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [fderiv_omegaFrame_curve H hη t n hvd.differentiableAt]
  linarith

include hlam

/-- `Φ = 4E + 3w` along the core. -/
theorem sqFrame_param {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    sqFrame B t n (η l) = 4 * E + 3 * wf η l := by
  have h1 := traceSq_param H hη hlam l
  have h2 := frobFrame_param H hη hlam ht hn htn l
  have h3 := hE l
  unfold sqFrame
  rw [h1, h2]
  unfold Moments.r yf wf at *
  linear_combination 4 * h3

/-- `dΦ(T) = 6wx` at constant energy. -/
theorem sqFrame_tangent {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (sqFrame B t n) (η l) (deriv η l) = 6 * wf η l * xf η l := by
  have hE' := H.equilibrium
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  have hxU := H.subset (hη.mem l)
  have hQ : DifferentiableAt ℝ (sqFrame B t n) (η l) :=
    ((contDiffOn_sqFrame hE' t n).contDiffAt (hE'.isOpen.mem_nhds hxU)).differentiableAt
      (by simp)
  have hc := hQ.hasFDerivAt.comp_hasDerivAt l (hη.hasDerivAt l)
  have hf : (sqFrame B t n ∘ η) = fun l => 4 * E + 3 * wf η l :=
    funext fun l => sqFrame_param H hη hlam hE ht hn htn l
  rw [hf] at hc
  have h2 := ((hasDerivAt_wf hs hk l).const_mul 3).const_add (4 * E)
  rw [hη.velocity l]
  have := hc.unique h2
  rw [this]
  ring

/-- The two energy relations along `η`: `E' = 0` and `E'' = 0` for `E = x² + y² + w/4`. -/
theorem energy_relations {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    (l : ℝ) :
    2 * xf η l * deriv (xf η) l + 2 * yf η lam l * deriv (Frenet.torsion η) l +
        wf η l * xf η l / 2 = 0 ∧
    2 * deriv (xf η) l ^ 2 + 2 * xf η l * deriv (deriv (xf η)) l +
        2 * deriv (Frenet.torsion η) l ^ 2 +
        2 * yf η lam l * deriv (deriv (Frenet.torsion η)) l + wf η l * xf η l ^ 2 +
        wf η l * deriv (xf η) l / 2 = 0 := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  obtain ⟨-, hx, hx1, -, ht, ht1, -, -⟩ := jets_smooth hs hk
  have hd1 : ∀ l, HasDerivAt (fun l => xf η l ^ 2 + yf η lam l ^ 2 + wf η l / 4)
      (2 * xf η l * deriv (xf η) l + 2 * yf η lam l * deriv (Frenet.torsion η) l +
        wf η l * xf η l / 2) l := by
    intro l
    have hx' := hasDerivAt_of_smooth hx l
    have hy' : HasDerivAt (yf η lam) (deriv (Frenet.torsion η) l) l :=
      (hasDerivAt_of_smooth ht l).sub_const (lam / 2)
    have := ((hx'.fun_pow 2).fun_add (hy'.fun_pow 2)).fun_add ((hasDerivAt_wf hs hk l).div_const 4)
    exact this.congr_deriv (by norm_num; ring)
  have hconst : (fun l => xf η l ^ 2 + yf η lam l ^ 2 + wf η l / 4) = fun _ => E := by
    funext l
    have := hE l
    unfold Moments.r at this
    linarith
  have h1 : ∀ l, 2 * xf η l * deriv (xf η) l + 2 * yf η lam l * deriv (Frenet.torsion η) l +
      wf η l * xf η l / 2 = 0 := by
    intro l
    have := (hd1 l).unique (by rw [hconst]; exact hasDerivAt_const l E)
    exact this
  refine ⟨h1 l, ?_⟩
  have hd2 : HasDerivAt (fun l => 2 * xf η l * deriv (xf η) l +
      2 * yf η lam l * deriv (Frenet.torsion η) l + wf η l * xf η l / 2)
      (2 * deriv (xf η) l ^ 2 + 2 * xf η l * deriv (deriv (xf η)) l +
        2 * deriv (Frenet.torsion η) l ^ 2 +
        2 * yf η lam l * deriv (deriv (Frenet.torsion η)) l + wf η l * xf η l ^ 2 +
        wf η l * deriv (xf η) l / 2) l := by
    have hx' := hasDerivAt_of_smooth hx l
    have hx1' := hasDerivAt_of_smooth hx1 l
    have hy' : HasDerivAt (yf η lam) (deriv (Frenet.torsion η) l) l :=
      (hasDerivAt_of_smooth ht l).sub_const (lam / 2)
    have ht1' := hasDerivAt_of_smooth ht1 l
    have hw := hasDerivAt_wf hs hk l
    have := (((hx'.const_mul 2).fun_mul hx1').fun_add ((hy'.const_mul 2).fun_mul ht1')).fun_add
      ((hw.fun_mul hx').div_const 2)
    exact this.congr_deriv (by ring)
  have hz : (fun l => 2 * xf η l * deriv (xf η) l +
      2 * yf η lam l * deriv (Frenet.torsion η) l + wf η l * xf η l / 2) = fun _ => 0 :=
    funext h1
  rw [hz] at hd2
  exact hd2.unique (hasDerivAt_const l 0)

/-- At constant energy, `dΦ(V) = -8S' - 6(wτ)'` at `η l`. -/
theorem sqFrame_V_eq {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l)) =
      -8 * deriv (Moments.S E (xf η) (yf η lam)) l - 6 * deriv (wtf η) l := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  rw [fderiv_sqFrame_V H hη hlam l ht hn htn, (hasDerivAt_S hs hk E lam l).deriv,
    (hasDerivAt_wtf hs hk l).deriv]
  have hR0 := hE l
  have hR1 := (energy_relations H hη hlam hE l).1
  unfold Moments.r yf wf at *
  linear_combination (-8 * Frenet.torsion η l) * hR1 + (-8 * deriv (Frenet.torsion η) l) * hR0

/-- `dΦ₃(V) = 3(wτ)''` at `η l`. -/
theorem cubeFrame_V_eq {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0)
    (l : ℝ) :
    fderiv ℝ (cubeFrame B t n) (η l) (Moments.V B (η l)) = 3 * deriv (deriv (wtf η)) l := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  rw [fderiv_cubeFrame_V H hη hlam l ht hn htn, deriv_deriv_wtf hs hk l]
  unfold wf
  ring

/-- **The first evaluation.** At constant energy `E`, `dΩ(V) = -8S''` at `η l`. -/
theorem omega_first {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.V B (η l)) =
      -8 * deriv (deriv (Moments.S E (xf η) (yf η lam))) l := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  have hfun : (fun l => fderiv ℝ (sqFrame B t n) (η l) (Moments.V B (η l))) =
      fun l => -8 * deriv (Moments.S E (xf η) (yf η lam)) l - 6 * deriv (wtf η) l :=
    funext fun l => sqFrame_V_eq H hη hlam hE ht hn htn l
  have hS : DifferentiableAt ℝ (deriv (Moments.S E (xf η) (yf η lam))) l :=
    ((contDiff_infty_iff_deriv.1 (contDiff_S hs hk E lam)).2.differentiable (by simp)) l
  have hW : DifferentiableAt ℝ (deriv (wtf η)) l := differentiable_deriv_wtf hs hk l
  have hd := (hS.hasDerivAt.const_mul (-8)).fun_sub (hW.hasDerivAt.const_mul 6)
  rw [omega_V_param H hη hlam l t n, hfun, hd.deriv, cubeFrame_V_eq H hη hlam ht hn htn l]
  ring

/-- The function `G/w - Cy` of the second moment, with `g = 2E² - λ²E/2` and `C = λ - γ/2`. -/
theorem contDiff_secondPart (E γ : ℝ) :
    ContDiff ℝ ∞ (fun s => Moments.G E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (wf η) (xf η)
      (yf η lam) s / wf η s - (lam - γ / 2) * yf η lam s) := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  obtain ⟨-, hx, hx1, -, ht, ht1, -, hw⟩ := jets_smooth hs hk
  have hy : ContDiff ℝ ∞ (yf η lam) := contDiff_yf hs hk lam
  have hy1 : ContDiff ℝ ∞ (deriv (yf η lam)) := by rw [deriv_yf η lam]; exact ht1
  have hS := contDiff_S hs hk E lam
  have hG : ContDiff ℝ ∞ (Moments.G E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (wf η) (xf η)
      (yf η lam)) := by
    unfold Moments.G
    exact (((contDiff_const.add ((hw.pow 2).div_const 16)).sub
      ((hx1.sub (contDiff_const.mul (hy.pow 2))).pow 2)).sub
      ((hy1.add ((contDiff_const.mul hx).mul hy)).pow 2)).sub (contDiff_const.mul hS)
  exact (hG.div hw fun s => by unfold wf; exact (pow_pos (hk s) 2).ne').sub
    (contDiff_const.mul hy)

/-- At constant energy and `dλ(W) = γ`: `dΦ(W) = h - 2(4E + 3w) - 8(G/w - Cy)` at `η l`, with
`h = 18w - 12λτ + 18τ² + 6x² - 6x' + 30E - 3λ²/2`. -/
theorem sqFrame_W_eq {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {γ : ℝ} (hγ : ∀ l, fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.W η l) = γ)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (sqFrame B t n) (η l) (Moments.W η l) =
      (18 * wf η l - 12 * lam * Frenet.torsion η l + 18 * Frenet.torsion η l ^ 2 +
          6 * xf η l ^ 2 - 6 * deriv (xf η) l + 30 * E - 3 * lam ^ 2 / 2) -
        2 * (4 * E + 3 * wf η l) -
        8 * (Moments.G E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (wf η) (xf η) (yf η lam) l /
          wf η l - (lam - γ / 2) * yf η lam l) := by
  have hk0 : Frenet.curvature η l ≠ 0 := (H.curvature_pos hη l).ne'
  rw [fderiv_sqFrame_W H hη hlam l ht hn htn, hγ l]
  have hR0 := hE l
  obtain ⟨hR1, hR2⟩ := energy_relations H hη hlam hE l
  unfold Moments.G Moments.S Moments.r at *
  rw [deriv_yf η lam]
  unfold yf wf at *
  set k := Frenet.curvature η l
  set x0 := xf η l
  set x1 := deriv (xf η) l
  set x2 := deriv (deriv (xf η)) l
  set t0 := Frenet.torsion η l
  set t1 := deriv (Frenet.torsion η) l
  set t2 := deriv (deriv (Frenet.torsion η)) l
  have key : ∀ LHS RHS : ℝ, LHS = 2 * lam * γ - 4 * t0 * γ + 16 * k ^ 2 - 2 * lam ^ 2 -
      16 * lam * t0 + 32 * t0 ^ 2 + 24 * x0 ^ 2 - 8 * x1 +
      (4 * lam ^ 2 * t0 ^ 2 - 4 * lam ^ 2 * x0 ^ 2 - 4 * lam ^ 2 * x1 - 16 * lam * t0 ^ 3 +
        16 * lam * t0 * x0 ^ 2 + 24 * lam * t0 * x1 - 24 * lam * t1 * x0 + 4 * lam * t2 +
        16 * t0 ^ 4 - 32 * t0 ^ 2 * x1 + 64 * t0 * t1 * x0 - 8 * t0 * t2 - 16 * x0 ^ 4 +
        32 * x0 ^ 2 * x1 - 8 * x0 * x2) / k ^ 2 →
      RHS = (18 * k ^ 2 - 12 * lam * t0 + 18 * t0 ^ 2 + 6 * x0 ^ 2 - 6 * x1 + 30 * E -
          3 * lam ^ 2 / 2) - 2 * (4 * E + 3 * k ^ 2) -
        8 * ((2 * E ^ 2 - lam ^ 2 * E / 2 + (k ^ 2) ^ 2 / 16 - (x1 - 2 * (t0 - lam / 2) ^ 2) ^ 2 -
          (t1 + 2 * x0 * (t0 - lam / 2)) ^ 2 -
          lam * (x0 * t1 - (t0 - lam / 2) * x1 + (E + (x0 ^ 2 + (t0 - lam / 2) ^ 2)) *
            (t0 - lam / 2))) / k ^ 2 - (lam - γ / 2) * (t0 - lam / 2)) →
      (LHS - RHS) * k ^ 2 =
        -4 * (2 * x1 ^ 2 + 2 * x0 * x2 + 2 * t1 ^ 2 + 2 * (t0 - lam / 2) * t2 +
            k ^ 2 * x0 ^ 2 + k ^ 2 * x1 / 2) +
          16 * x0 * (2 * x0 * x1 + 2 * (t0 - lam / 2) * t1 + k ^ 2 * x0 / 2) -
          2 * (8 * E - 9 * k ^ 2 + 2 * lam ^ 2 - 12 * lam * t0 + 8 * t0 ^ 2 + 8 * x0 ^ 2) *
            (x0 ^ 2 + (t0 - lam / 2) ^ 2 - (E - k ^ 2 / 4)) := by
    intro LHS RHS hL hR
    rw [hL, hR]
    field_simp
    ring
  have h := (key _ _ rfl rfl).trans (show _ = (0 : ℝ) by
    linear_combination (-4 : ℝ) * hR2 + (16 * x0) * hR1 +
      (-2 * (8 * E - 9 * k ^ 2 + 2 * lam ^ 2 - 12 * lam * t0 + 8 * t0 ^ 2 + 8 * x0 ^ 2)) * hR0)
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hk2)

/-- `-2 dΦ₃(W) - 12y(wτ)'/w = h'` at `η l`, with `h' = 36wx - 12λτ' + 36ττ' + 12xx' - 6x''`. -/
theorem cubeFrame_W_eq {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0)
    (l : ℝ) :
    -2 * fderiv ℝ (cubeFrame B t n) (η l) (Moments.W η l) -
        12 * yf η lam l * deriv (wtf η) l / wf η l =
      36 * wf η l * xf η l - 12 * lam * deriv (Frenet.torsion η) l +
        36 * Frenet.torsion η l * deriv (Frenet.torsion η) l +
        12 * xf η l * deriv (xf η) l - 6 * deriv (deriv (xf η)) l := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  have hk0 : Frenet.curvature η l ≠ 0 := (hk l).ne'
  rw [fderiv_cubeFrame_W H hη hlam l ht hn htn, (hasDerivAt_wtf hs hk l).deriv]
  unfold yf wf
  field_simp
  ring

/-- `dΩ(W) = -8(G/w - Cy)' + 16yS'/w` at constant energy and `dλ(W) = γ`. -/
theorem omega_W_eq {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {γ : ℝ} (hγ : ∀ l, fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.W η l) = γ)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.W η l) =
      -8 * deriv (fun s => Moments.G E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (wf η) (xf η)
        (yf η lam) s / wf η s - (lam - γ / 2) * yf η lam s) l +
      16 * yf η lam l * deriv (Moments.S E (xf η) (yf η lam)) l / wf η l := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  obtain ⟨-, hx, hx1, -, ht0, ht1, -, hw⟩ := jets_smooth hs hk
  set D := fun s => Moments.G E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (wf η) (xf η)
    (yf η lam) s / wf η s - (lam - γ / 2) * yf η lam s with hD
  have hDd : HasDerivAt D (deriv D l) l :=
    hasDerivAt_of_smooth (contDiff_secondPart H hη hlam E γ) l
  have hfun : (fun l => fderiv ℝ (sqFrame B t n) (η l) (Moments.W η l)) =
      fun l => (18 * wf η l - 12 * lam * Frenet.torsion η l + 18 * Frenet.torsion η l ^ 2 +
          6 * xf η l ^ 2 - 6 * deriv (xf η) l + 30 * E - 3 * lam ^ 2 / 2) -
        2 * (4 * E + 3 * wf η l) - 8 * D l :=
    funext fun l => sqFrame_W_eq H hη hlam hE hγ ht hn htn l
  have hw' := hasDerivAt_wf hs hk l
  have hx' := hasDerivAt_of_smooth hx l
  have hx1' := hasDerivAt_of_smooth hx1 l
  have ht' := hasDerivAt_of_smooth ht0 l
  have hd : HasDerivAt (fun l => (18 * wf η l - 12 * lam * Frenet.torsion η l +
      18 * Frenet.torsion η l ^ 2 + 6 * xf η l ^ 2 - 6 * deriv (xf η) l + 30 * E -
      3 * lam ^ 2 / 2) - 2 * (4 * E + 3 * wf η l) - 8 * D l)
      ((18 * (2 * wf η l * xf η l) - 12 * lam * deriv (Frenet.torsion η) l +
        36 * Frenet.torsion η l * deriv (Frenet.torsion η) l +
        12 * xf η l * deriv (xf η) l - 6 * deriv (deriv (xf η)) l) -
        6 * (2 * wf η l * xf η l) - 8 * deriv D l) l := by
    have h := ((((((hw'.const_mul 18).fun_sub (ht'.const_mul (12 * lam))).fun_add
      ((ht'.fun_pow 2).const_mul 18)).fun_add ((hx'.fun_pow 2).const_mul 6)).fun_sub
      (hx1'.const_mul 6)).add_const (30 * E) |>.sub_const (3 * lam ^ 2 / 2)).fun_sub
      (((hw'.const_mul 3).const_add (4 * E)).const_mul 2) |>.fun_sub (hDd.const_mul 8)
    refine h.congr_deriv ?_
    norm_num
    ring
  have hW := cubeFrame_W_eq H hη hlam ht hn htn l
  have hV := sqFrame_V_eq H hη hlam hE ht hn htn l
  have hT := sqFrame_tangent H hη hlam hE ht hn htn l
  have hw0 : wf η l ≠ 0 := by unfold wf; exact (pow_pos (hk l) 2).ne'
  rw [omega_W_param H hη hlam l t n, hfun, hd.deriv, hT, hV]
  linear_combination (-1 : ℝ) * hW

/-- **The second evaluation.** At constant energy `E`, with `dλ(W) = γ` and `m' = 2y/w`,
`dΩ(W - mV) = -8𝒯'` at `η l`, for `𝒯 = G/w - Cy - mS'`, `g = 2E² - λ²E/2`, `C = λ - γ/2`. -/
theorem omega_second {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {γ : ℝ} (hγ : ∀ l, fderiv ℝ (parallelCurrentCoeff B) (η l) (Moments.W η l) = γ)
    {m : ℝ → ℝ} (hm : ∀ l, HasDerivAt m (2 * yf η lam l / wf η l) l)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.W η l - m l • Moments.V B (η l)) =
      -8 * deriv (Moments.T E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (lam - γ / 2) (wf η) (xf η)
        (yf η lam) m) l := by
  have hs := H.contDiff_param hη
  have hk := H.curvature_pos hη
  have hDd := hasDerivAt_of_smooth (contDiff_secondPart H hη hlam E γ) l
  have hS1 : HasDerivAt (deriv (Moments.S E (xf η) (yf η lam)))
      (deriv (deriv (Moments.S E (xf η) (yf η lam))) l) l :=
    hasDerivAt_of_smooth (contDiff_infty_iff_deriv.1 (contDiff_S hs hk E lam)).2 l
  have hT := hDd.fun_sub ((hm l).fun_mul hS1)
  have hTe : Moments.T E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (lam - γ / 2) (wf η) (xf η)
      (yf η lam) m = fun s => (Moments.G E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (wf η) (xf η)
        (yf η lam) s / wf η s - (lam - γ / 2) * yf η lam s) -
        m s * deriv (Moments.S E (xf η) (yf η lam)) s := by
    funext s
    unfold Moments.T
    ring
  have hw0 : wf η l ≠ 0 := by unfold wf; exact (pow_pos (hk l) 2).ne'
  rw [map_sub, map_smul, smul_eq_mul, omega_W_eq H hη hlam hE hγ ht hn htn l,
    omega_first H hη hlam hE ht hn htn l, hTe, hT.deriv]
  field_simp
  ring

end Core

/-- First transverse derivative, with the hypotheses of `first_moment`: `dΩ(V) = -8 S''` at `η l`
for any fixed oriented orthonormal frame `(t, n, t × n)`. -/
theorem transverse_first (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.V B (η l)) =
      -8 * deriv (deriv (Moments.S E (xf η) (yf η lam))) l :=
  omega_first H hη hlam hE ht hn htn l

/-- Second transverse derivative, with the hypotheses of `second_moment`: `dΩ(W - mV) = -8 𝒯'` at
`η l` for any fixed oriented orthonormal frame `(t, n, t × n)`. -/
theorem transverse_second (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {γ : ℝ} (hγ : ∀ x ∈ Γ, fderiv ℝ (parallelCurrentCoeff B) x (normalField B x) = γ)
    {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {m : ℝ → ℝ} (hm : ∀ l, HasDerivAt m (2 * yf η lam l / wf η l) l)
    {t n : E3} (ht : ‖t‖ = 1) (hn : ‖n‖ = 1) (htn : inner ℝ t n = 0) (l : ℝ) :
    fderiv ℝ (omegaFrame B t n) (η l) (Moments.W η l - m l • Moments.V B (η l)) =
      -8 * deriv (Moments.T E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (lam - γ / 2) (wf η) (xf η)
        (yf η lam) m) l := by
  refine omega_second H hη hlam hE (fun l' => ?_) hm ht hn htn l
  rw [hη.W_eq H.equilibrium H.subset H.unit l']
  exact hγ _ (hη.mem l')

end QS.ZeroMoment
