module

public import QS.Defs.PressureArc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two conics of `ParticularConics`, constructed on the entire real line.
K is the squared curvature, S its sine quadrature. The formulas for tilt
and its derivative stay regular at the turns. -/

@[expose] public section

namespace QS.QuarticExample

open scoped ContDiff

noncomputable section

def K (A w l : ℝ) := A + Real.sqrt (A ^ 2 - 1) * Real.cos (2 * w * l)

def S (A w l : ℝ) := Real.sqrt (A ^ 2 - 1) * Real.sin (2 * w * l)

def conic (r : PressureProfiles) (a A w : ℝ) : PressureData where
  profiles := r
  k l := Real.sqrt (K A w l)
  τ l := r.I₂ + (1-a)*A*w - w / K A w l
  σ l := -S A w l / K A w l
  modes := ⟨0, 0⟩

variable {a A w : ℝ} {r : PressureProfiles}

private theorem radius_pos (hA : 1 < A) : 0 < A ^ 2 - 1 := by nlinarith

theorem K_pos (hA : 1 < A) (w l : ℝ) : 0 < K A w l := by
  have hb := Real.sqrt_nonneg (A ^ 2 - 1)
  have he := Real.sq_sqrt (radius_pos hA).le
  have ha : Real.sqrt (A ^ 2 - 1) < A := by nlinarith
  unfold K
  nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2*w*l)) hb]

private theorem energy (hA : 1 < A) (w l : ℝ) :
    S A w l ^ 2 + K A w l ^ 2 - 2*A*K A w l + 1 = 0 := by
  unfold K S
  linear_combination Real.sqrt (A^2-1)^2 * Real.sin_sq_add_cos_sq (2*w*l) +
    Real.sq_sqrt (radius_pos hA).le

private theorem k_deriv (A w l : ℝ) :
    HasDerivAt (K A w) (-(2*w)*S A w l) l := by
  have h := ((((hasDerivAt_id' l).const_mul (2*w)).cos).const_mul
    (Real.sqrt (A^2-1))).const_add A
  convert h using 1 <;> try rfl
  unfold S
  ring

private theorem s_deriv (A w l : ℝ) :
    HasDerivAt (S A w) (2*w*(K A w l - A)) l := by
  have h := (((hasDerivAt_id' l).const_mul (2*w)).sin).const_mul (Real.sqrt (A^2-1))
  convert h using 1 <;> try rfl
  unfold K
  ring

theorem conic_regular (hA : 1 < A) (hn : r.n ≠ 0) (a w : ℝ) :
    (conic r a A w).RegularOn Set.univ := by
  have hK : ContDiff ℝ ∞ (K A w) := by unfold K; fun_prop
  have hS : ContDiff ℝ ∞ (S A w) := by unfold S; fun_prop
  have hne (l : ℝ) := (K_pos hA w l).ne'
  refine ⟨isOpen_univ, hn, fun l _ => Real.sqrt_pos.mpr (K_pos hA w l),
    (hK.sqrt hne).contDiffOn,
    (contDiff_const.sub (contDiff_const.div hK hne)).contDiffOn,
    (hS.neg.div hK hne).contDiffOn, fun j m _ _ => ?_⟩
  exact ⟨contDiffOn_const, contDiffOn_const, fun l _ => by simp [conic]⟩

theorem conic_particular (r : PressureProfiles) (a A w : ℝ) :
    (conic r a A w).ParticularThrough Set.univ 4 := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩

theorem conic_square (hA : 1 < A) (r : PressureProfiles) (a w l : ℝ) :
    (conic r a A w).kSq l = K A w l := Real.sq_sqrt (K_pos hA w l).le

theorem conic_moves (hA : 1 < A) (hw : w ≠ 0) (r : PressureProfiles) (a : ℝ) :
    (conic r a A w).MovesOn Set.univ := by
  refine ⟨0, Set.mem_univ _, Real.pi / (2*w), Set.mem_univ _, ?_⟩
  intro he
  have hh : (conic r a A w).kSq 0 = (conic r a A w).kSq (Real.pi / (2*w)) :=
    congrArg (· ^ 2) he
  rw [conic_square hA, conic_square hA, K, K, mul_zero, Real.cos_zero,
    mul_div_cancel₀ _ (by exact mul_ne_zero two_ne_zero hw), Real.cos_pi] at hh
  linarith [Real.sqrt_pos.mpr (radius_pos hA)]

private theorem log_deriv (hA : 1 < A) (r : PressureProfiles) (a w l : ℝ) :
    deriv (conic r a A w).k l / (conic r a A w).k l = -w * S A w l / K A w l := by
  have hk := K_pos hA w l
  have hs := Real.sqrt_pos.mpr hk
  unfold conic
  dsimp only
  rw [((k_deriv A w l).sqrt hk.ne').deriv]
  field_simp
  nlinarith [congrArg (fun x => w * S A w l * x) (Real.sq_sqrt hk.le)]

theorem conic_form (ha : a = 1 ∨ a = 2) (hA : 1 < A) (hw : w ≠ 0) (hn : r.n = a*w) :
    (conic r a A w).HasConicOn Set.univ a A w 0 := by
  refine ⟨ha, hA, hw, hn, fun l _ => ?_⟩
  rw [conic_square hA, sub_zero, log_deriv hA]
  refine ⟨rfl, ?_, rfl⟩
  change -S A w l / K A w l = _
  field_simp

theorem conic_riccati (hA : 1 < A) (hn : r.n = a*w) :
    (conic r a A w).RiccatiOn Set.univ := by
  intro l _
  have hk := K_pos hA w l
  have hd := ((s_deriv A w l).neg.div (k_deriv A w l) hk.ne').deriv
  rw [conic_square hA]
  dsimp only [conic]
  rw [hn, show (fun l => -S A w l / K A w l) = -S A w / K A w from rfl, hd, Pi.neg_apply]
  field_simp
  linear_combination (a-2)*w * energy hA w l

theorem conic_Gc (hA : 1 < A) (hn : r.n = a*w) (l : ℝ) :
    (conic r a A w).Gc l = (a-1)^2 * (A^2-1) * w^2 := by
  have hk := K_pos hA w l
  rw [PressureData.Gc, PressureData.pD, PressureData.x, PressureData.Yc, log_deriv hA,
    conic_square hA]
  dsimp only [conic]
  rw [hn]
  field_simp
  linear_combination (a-1)^2 * w^2 * energy hA w l

end
end QS.QuarticExample
