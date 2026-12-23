module

public import QS.Defs.FrontierErrors
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A periodic primitive loses one turn in each azimuthal integration,
uniformly with all transverse derivatives. -/

@[expose] public section

namespace QS.FrontierPeriodic

open Set Real FlatCollar Filter Topology
open scoped ContDiff

abbrev Domain := ℝ × ℝ × ℝ

noncomputable def dir (v : Domain) (f : Signal) (y : Domain) := fderiv ℝ f y v

noncomputable def e : Domain := (0,0,1)

structure Smooth (J : Set ℝ) (f : Signal) : Prop where
  smooth : ∀ y : Domain, y.1 ∈ J → ContDiffAt ℝ ∞ f y
  periodic : ∀ y : Domain, y.1 ∈ J → f (y+(0,0,2*π)) = f y

variable {J : Set ℝ} {f g h : Signal} {t : ℝ} {y : Domain}

theorem coord_near (ho : IsOpen J) (hy : y.1 ∈ J) : ∀ᶠ z in 𝓝 y, z.1 ∈ J :=
  continuousAt_fst.preimage_mem_nhds (ho.mem_nhds hy)

theorem Smooth.dir (hf : Smooth J f) (ho : IsOpen J) (v : Domain) :
    Smooth J (dir v f) := by
  refine ⟨fun y hy => ((hf.smooth y hy).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const, ?_⟩
  intro y hy
  have he : (fun z => f (z+(0,0,2*π))) =ᶠ[𝓝 y] f :=
    (coord_near ho hy).mono fun z hz => hf.periodic z hz
  unfold FrontierPeriodic.dir
  rw [← fderiv_comp_add_right, he.fderiv_eq]

theorem Smooth.smul (hf : Smooth J f) (c : ℝ) : Smooth J (c • f) :=
  ⟨fun y hy => (hf.smooth y hy).const_smul c,
    fun y hy => congrArg (c • ·) (hf.periodic y hy)⟩

theorem dir_comm (hf : ContDiffAt ℝ ∞ f y) (v w : Domain) :
    dir v (dir w f) y = dir w (dir v f) y := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he (v w : Domain) : dir v (dir w f) y = fderiv ℝ (fderiv ℝ f) y v w := by
    let L := ContinuousLinearMap.apply ℝ ℂ w
    change fderiv ℝ (L ∘ fderiv ℝ f) y v = _
    rw [(L.comp_hasFDerivAt hd).fderiv]
    rfl
  rw [he, he]
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem derivative_of_eq (ho : IsOpen J) (hf : Smooth J f)
    (he : ∀ y : Domain, y.1 ∈ J → dir e f y = g y)
    (v : Domain) (z : Domain) (hz : z.1 ∈ J) : dir e (dir v f) z = dir v g z := by
  rw [dir_comm (hf.smooth _ hz)]
  have he' : dir e f =ᶠ[𝓝 z] g := (coord_near ho hz).mono he
  exact DFunLike.congr_fun he'.fderiv_eq _

theorem turn {f g h : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hp : f (2*π) = f 0)
    {C : ℝ} (hC : 0 ≤ C) (hh : ∀ t, ‖h t‖ ≤ C) : ‖g 0‖ ≤ C * (2*π) := by
  have h1 (t : ℝ) (ht : t ∈ Ico 0 (2*π)) : ‖g t - g 0‖ ≤ C * (2*π) := by
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 2*π)
      (fun z _ => (hg z).hasDerivWithinAt) (fun z _ => hh z) t ⟨ht.1,ht.2.le⟩
    rw [sub_zero] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left ht.2.le hC)
  have h2 (t : ℝ) : HasDerivAt (fun z => f z - z • g 0) (g t - g 0) t := by
    simpa using! (hf t).sub ((hasDerivAt_id t).smul_const (g 0))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 2*π)
    (fun z _ => (h2 z).hasDerivWithinAt) h1 (2*π) ⟨two_pi_pos.le,le_rfl⟩
  rw [hp, zero_smul, sub_zero, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos two_pi_pos, sub_zero, mul_comm (2*π) ‖g 0‖] at hmv
  exact le_of_mul_le_mul_right hmv two_pi_pos

theorem along (hf : Smooth J f) (he : ∀ y : Domain, y.1 ∈ J → dir e f y = g y)
    (hy : y.1 ∈ J) (s : ℝ) : HasDerivAt (fun z : ℝ => f (y+z • e)) (g (y+s • e)) s := by
  have hm : (y+s • e).1 ∈ J := by simpa [e]
  have hl : HasDerivAt (fun z : ℝ => y+z • e) e s :=
    by simpa using ((hasDerivAt_id s).smul_const e).const_add y
  rw [← he _ hm]
  exact ((hf.smooth _ hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hl

theorem dir_norm (hf : ContDiffAt ℝ ∞ f y) (v : Domain) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (dir v f) y‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (i+1) f y‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) y := hf.fderiv_right (by simp)
  have eq : dir v f = ContinuousLinearMap.apply ℝ ℂ v ∘ fderiv ℝ f := rfl
  rw [eq, (ContinuousLinearMap.apply ℝ ℂ v).iteratedFDeriv_comp_left hd (by simp),
    ← norm_iteratedFDeriv_fderiv]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => ?_
  rw [ContinuousLinearMap.apply_apply, mul_comm]
  exact L.le_opNorm v

theorem norm_of_dirs {i : ℕ} (hf : ContDiffAt ℝ ∞ f y) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v, ‖iteratedFDeriv ℝ i (dir v f) y‖ ≤ ‖v‖ * C) :
    ‖iteratedFDeriv ℝ (i+1) f y‖ ≤ C := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hd := (ContinuousLinearMap.apply ℝ ℂ v).iteratedFDeriv_comp_left
    (hf.fderiv_right (m := ∞) (by simp)) (i := i) (by simp)
  have hl := (iteratedFDeriv ℝ i (dir v f) y).le_opNorm m
  have he : iteratedFDeriv ℝ i (dir v f) y m =
      iteratedFDeriv ℝ i (fderiv ℝ f) y m v := DFunLike.congr_fun hd m
  rw [← he]
  exact hl.trans ((mul_le_mul_of_nonneg_right (hb v) (by positivity)).trans_eq (by ring))

theorem estimate (ho : IsOpen J) (hf : Smooth J f) (hg : Smooth J g) (hh : Smooth J h)
    (hfg : ∀ y : Domain, y.1 ∈ J → dir e f y = g y)
    (hgh : ∀ y : Domain, y.1 ∈ J → dir e g y = h y)
    {C : ℝ} (hC : 0 ≤ C) (hy : y.1 ∈ J) (i : ℕ)
    (hb : ∀ z : Domain, z.1 = y.1 → ‖iteratedFDeriv ℝ i h z‖ ≤ C) :
    ‖iteratedFDeriv ℝ i g y‖ ≤ C * (2*π) := by
  induction i generalizing f g h C with
  | zero =>
    have hp : f (y + (2*π) • e) = f (y + (0:ℝ) • e) := by
      simpa [e] using hf.periodic y hy
    have h0 (s : ℝ) : ‖h (y+s • e)‖ ≤ C := by
      simpa using hb (y+s • e) (by simp [e])
    simpa using turn (along hf hfg hy) (along hg hgh hy) hp hC h0
  | succ i ih =>
    refine norm_of_dirs (hg.smooth _ hy) (by positivity) fun v => ?_
    rw [← mul_assoc]
    refine ih (hf.dir ho v) (hg.dir ho v) (hh.dir ho v) (derivative_of_eq ho hf hfg v)
      (derivative_of_eq ho hg hgh v) (by positivity) ?_
    intro z hz
    exact (dir_norm (hh.smooth _ (hz ▸ hy)) v i).trans
      (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _))

end QS.FrontierPeriodic
