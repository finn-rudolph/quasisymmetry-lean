module

public import QS.Proofs.FlatFrontierDriving
import QS.Proofs.ZeroJoinMeridianComponents
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Fourier projection in the strip ring. Use coefficients over the
physical base point to differentiate up to both ends of the strip. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed Meridian Meridian.Fixed
open scoped ContDiff

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {g j : Scalar}

/-- A physical scalar with its specified coefficient on the closed strip. -/
structure Harmonic (n : ℤ) (g : Scalar) (a : s.C) : Prop where
  smooth : ContDiffOn ℝ ∞ g d.regularSet
  proj : ∀ y : Plane, ∀ hy : y.1 ∈ Icc 0 ε, coeff d.frame n 1 g (d.base y) = s.ev y hy a

noncomputable def harmonic (hg : ContDiffOn ℝ ∞ g d.regularSet) (n : ℤ) :=
  s.name (field_period s.valid s.le hg n)

theorem project (hg : ContDiffOn ℝ ∞ g d.regularSet) (n : ℤ) :
    s.Harmonic n g (s.harmonic hg n) :=
  ⟨hg,fun _ hy => (base_coeff s.valid (box_of s.valid s.le hy)).symm⟩

namespace Harmonic

variable {s : Strip d ε} {a b : s.C} {n : ℤ} (ha : s.Harmonic n g a)

include ha

theorem eq (hb : s.Harmonic n j b) (he : EqOn g j d.regularSet) : a = b :=
  s.ext fun _ hy => (ha.proj _ hy).symm.trans
    ((coeff_congr s.valid.regular (s.mem hy) he).trans (hb.proj _ hy))

theorem congr (hj : ContDiffOn ℝ ∞ j d.regularSet) (he : EqOn j g d.regularSet) :
    s.Harmonic n j a :=
  ⟨hj,fun _ hy => (coeff_congr s.valid.regular (s.mem hy) he).trans (ha.proj _ hy)⟩

theorem add (hb : s.Harmonic n j b) : s.Harmonic n (fun x => g x + j x) (a+b) := by
  refine ⟨ha.smooth.add hb.smooth,fun y hy => ?_⟩
  rw [coeff_add s.valid.regular (s.mem hy) ha.smooth hb.smooth,ha.proj _ hy,hb.proj _ hy,map_add]

theorem mul (hj : Invariant d j) : s.Harmonic n (fun x => j x * g x) (s.atom hj.smooth * a) := by
  refine ⟨hj.smooth.mul ha.smooth,fun y hy => ?_⟩
  rw [coeff_mul (hj.inv _ (s.mem hy)),ha.proj _ hy,map_mul,s.atom_read]

theorem scale (hj : Invariant d j) {v : s.C}
    (he : ∀ y : Plane, ∀ hy : y.1 ∈ Icc 0 ε, s.ev y hy v = j (d.base y)) :
    s.Harmonic n (fun x => j x * g x) (v*a) := by
  rw [show v = s.atom hj.smooth from s.ext he]
  exact ha.mul hj

theorem neg : s.Harmonic n (fun x => -g x) (-a) := by
  have he := ha.scale (Invariant.const (-1)) (v := -1) (fun _ _ => by simp)
  simpa only [neg_one_mul] using he

theorem sub (hb : s.Harmonic n j b) : s.Harmonic n (fun x => g x - j x) (a-b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem R (hn : n ≠ 0) : s.Harmonic n (Meridian.along d.frame.R g) (s.iz n * a) := by
  refine ⟨s.valid.regular.smooth_along d.frame.smooth_R.contDiffOn ha.smooth,fun y hy => ?_⟩
  rw [coeff_R s.valid.regular ha.smooth (s.mem hy) hn,ha.proj _ hy,map_mul]
  rfl

theorem as_coeff : a = s.name (over_base s.valid s.le
    (smooth_coeff s.valid.regular ha.smooth n 1)) :=
  s.ext fun _ hy => (ha.proj _ hy).symm

theorem X : s.Harmonic n (Meridian.along d.frame.X g) (s.X a) := by
  have hr := s.valid.regular
  refine ⟨hr.smooth_along hr.smooth_X ha.smooth,fun y hy => ?_⟩
  have hc := (hr.diff (smooth_coeff hr ha.smooth n 1) (s.mem hy)).hasFDerivAt
  have hd := hc.comp_hasDerivAt y.1 (s.valid.radial_deriv (m := y.2) (φ := 0)
    (box_of s.valid s.le hy))
  rw [ha.as_coeff,s.read_X,← coeff_dir hr ha.smooth (s.mem hy) (hr.equiv_X (s.mem hy))]
  exact hd.deriv.symm

theorem T : s.Harmonic n (Meridian.along d.frame.T g) (s.T a) := by
  have hr := s.valid.regular
  refine ⟨hr.smooth_along hr.smooth_T ha.smooth,fun y hy => ?_⟩
  have hc := (hr.diff (smooth_coeff hr ha.smooth n 1) (s.mem hy)).hasFDerivAt
  have hd := hc.comp_hasDerivAt y.2 (s.valid.tangent (m := y.2) (φ := 0)
    (box_of s.valid s.le hy))
  have he : dm (fun z => coeff d.frame n 1 g (d.base z)) y =
      FlatFixed.scale d y * coeff d.frame n 1 (Meridian.along d.frame.T g) (d.base y) := by
    refine hd.deriv.trans ?_
    rw [← coeff_dir hr ha.smooth (s.mem hy) (hr.equiv_T (s.mem hy)),map_smul,Complex.real_smul]
    rfl
  rw [ha.as_coeff,s.read_T,he,inv_mul_cancel_left₀ (scale_ne s.valid s.le hy)]

theorem P (hn : n ≠ 0) : s.Harmonic n (Meridian.along d.frame.P g) (s.P n a) := by
  have h := ha.T.add ((ha.R hn).scale (inv_ω s.valid) (v := s.omega) (fun _ h => s.read_ω h))
  rw [← mul_assoc] at h
  exact h.congr (s.valid.regular.smooth_along s.valid.regular.smooth_P ha.smooth)
    (fun x _ => along_P _ _ _)

end Harmonic
end QS.FrontierRows.Strip
