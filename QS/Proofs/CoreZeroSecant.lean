module

public import QS.Proofs.CoreZeroSpeeds
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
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

/-! The current on a support and the derivative there, including zero speed. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


open Asymptotics

def Squeeze (t C : ℝ) : Prop :=
  ∀ v ∈ b.I, v < t → ∀ i, ∀ x ∈ b.level v, ∀ y ∈ b.level v,
    |b.Jbar x - b.Jbar y| ≤ C * |b.side i x - b.side i y|

variable {b} {t v C : ℝ} {i : Bool} {x : E3}

theorem secant_all {u : ℝ} (hn : b.NoShell u) (ht : t ≤ u)
    (h : ∀ v ∈ b.I, v < t → b.a v ≠ 0 → ∀ x ∈ b.level v, ∀ y ∈ b.level v,
      |b.Jbar x - b.Jbar y| ≤ C * |invF b.B x - invF b.B y|) :
    b.Squeeze t C := by
  intro v hv hl i x hx y hy
  obtain ⟨z,hz,he,hm⟩ := through hx
  obtain ⟨w,hw,hf,hw'⟩ := through hy
  have atz {f : E3 → ℝ} (h : ContDiffOn ℝ ∞ f b.U) : ContinuousAt (f ∘ z) v :=
    (h.continuousOn.continuousAt (b.fill.equilibrium.isOpen.mem_nhds
      (show z v ∈ b.U by rw [he]; exact hx.1.1))).comp hz.continuousAt
  have atw {f : E3 → ℝ} (h : ContDiffOn ℝ ∞ f b.U) : ContinuousAt (f ∘ w) v :=
    (h.continuousOn.continuousAt (b.fill.equilibrium.isOpen.mem_nhds
      (show w v ∈ b.U by rw [hf]; exact hy.1.1))).comp hw.continuousAt
  by_contra! bad
  have p := (continuousAt_const (y := C)).mul
      (((atz (b.smooth_side i)).sub (atw (b.smooth_side i))).abs)
  have e := p.eventually_lt ((atz b.sj).sub (atw b.sj)).abs (by simpa [he,hf] using bad)
  obtain ⟨r,hr,lr,ar,hz',hw'',hb⟩ := hn.before hv (hl.le.trans ht)
    ((hm.and (hw'.and e)).filter_mono nhdsWithin_le_nhds)
  apply hb.not_ge
  have q := h r hr (lr.trans hl) ar _ hz' _ hw''
  change |b.Jbar (z r) - b.Jbar (w r)| ≤ C * |b.side i (z r) - b.side i (w r)|
  cases i
  · simp only [side,Bool.false_eq_true,ite_false,Pi.neg_apply,neg_sub_neg,X,sub_sub_sub_cancel_right]
    rwa [abs_sub_comm (invF b.B (w r))]
  · simpa [side,X] using q

theorem Squeeze.face_eq (h : b.Squeeze t C) (hv : v ∈ b.I) (hl : v < t)
    (hx : x ∈ b.face i v) : |b.Jbar x| = b.val i v := by
  suffices h : IsGreatest ((fun y => |b.Jbar y|) '' b.face i v) |b.Jbar x| from h.csSup_eq.symm
  refine ⟨mem_image_of_mem (fun y => |b.Jbar y|) hx,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have k := h v hv hl i y hy.1 x hx.1
  rw [hx.2,hy.2,sub_self,abs_zero,mul_zero] at k
  exact le_of_eq (congrArg abs (sub_eq_zero.mp (abs_nonpos_iff.mp k)))

theorem zero_compare {f g : E3 → ℝ}
    (hf : f x = 0) (hg : g x = 0) (dg : HasFDerivAt g (0 : E3 →L[ℝ] ℝ) x)
    (h : ∀ᶠ y in 𝓝 x, |f y| ≤ C * |g y|) :
    HasFDerivAt f (0 : E3 →L[ℝ] ℝ) x := by
  have k : f =O[𝓝 x] g := IsBigO.of_bound C (by simpa only [Real.norm_eq_abs] using h)
  have z := dg.isLittleO
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hf,hg,sub_zero,zero_apply] at z ⊢
  exact k.trans_isLittleO z

/-- Pull back along one transverse section. The secant estimate makes
the error first-order flat for *every* choice of section. -/
theorem Squeeze.face_deriv (h : b.Squeeze t C) (hv : v ∈ b.I) (hl : v < t)
    (hx : x ∈ b.face i v) {z : ℝ → E3} (hz : DifferentiableAt ℝ z v) (he : z v = x)
    (hm : ∀ᶠ q in 𝓝 v, z q ∈ b.level q) :
    fderiv ℝ b.Jbar x = fderiv ℝ b.Jbar x (deriv z v) • fderiv ℝ b.s x := by
  let J := b.Jbar
  let X := b.side i
  have e : v = b.s x := hx.1.2.symm
  have ds := (dif b.off_open b.fill.label.smooth hx.1.1).hasFDerivAt
  have dj := (dif b.fill.equilibrium.isOpen b.sj hx.1.1.1).hasFDerivAt
  have dx := (dif b.fill.equilibrium.isOpen (b.smooth_side i) hx.1.1.1).hasFDerivAt
  have sq : ∀ᶠ y in 𝓝 x,
      |(J - J ∘ z ∘ b.s) y| ≤ C * |(X - X ∘ z ∘ b.s) y| := by
    rw [e] at hm hl
    filter_upwards [b.off_open.eventually_mem hx.1.1, ds.continuousAt.eventually hm,
      ds.continuousAt.eventually (gt_mem_nhds hl)] with y hy hq l
    exact h _ (label_mem b.fill.band hy) l i y ⟨hy,rfl⟩ _ hq
  have kg : HasFDerivAt (X - X ∘ z ∘ b.s) (0 : E3 →L[ℝ] ℝ) x := by
    have a := dx.sub ((section_speed hv hx hz he hm).2.comp_hasFDerivAt_of_eq x ds e)
    rwa [side_rate hv hx,sub_self] at a
  have j := (show DifferentiableAt ℝ b.Jbar (z v) by rw [he]; exact dj.differentiableAt).hasFDerivAt.comp_hasDerivAt v hz.hasDerivAt
  rw [he] at j
  have gj := dj.sub (j.comp_hasFDerivAt_of_eq x ds e)
  exact sub_eq_zero.mp (gj.unique (zero_compare (by simp [hx.1.2,he]) (by simp [hx.1.2,he]) kg sq))

end

end QS.CoreZero.Background
