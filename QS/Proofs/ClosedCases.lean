module

public import QS.Proofs.ClosedTransverse
import QS.Proofs.ClosedDisk
import QS.Proofs.PhaseCircle
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # All invariants constant is impossible (step C6), and the two cases

Suppose all lines are closed, `Y(F) ≠ 0` somewhere on each surface of an
interval of quasisymmetric surfaces, and every invariant is constant. Then
every point is critical and some `c_n`, `n ≥ 1`, has no zero. By steps C4.1
to C4.3 the field `Z` is analytic without zero on the solid (step C6.1). The
section `Im(c_n/c_n(z)) = 0` through a point `z` is transverse to the field, `Z` is
tangent to it, and it cuts a flux surface of the interval in circles
(step C6.3). Step C6.4 gives a contradiction. So some invariant is not
constant.

`closed_cases` is what the rest of the proof uses: if all lines are closed,
either the field is axisymmetric (step C1.5), or there are the data of
`ClosedData` on a smaller interval and an invariant that is not constant.
-/

namespace QS.Analytic

open Set Filter Topology JointBoozer OpenLine Complex
open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s T : E3 → ℝ} {D : Set ℝ}
    {φ : ℝ × E3 → E3} {x : E3} {n : ℤ}

private theorem cut {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, L z = 0 ∧ ∀ u : ℂ, u ≠ 0 → L u = 0 → L (Complex.I * u) ≠ 0 := by
  let L : ℂ →L[ℝ] ℝ := imCLM.comp (z⁻¹ • (1 : ℂ →L[ℝ] ℂ))
  have he (v) : L v = (z⁻¹ * v).im := by simp [L]
  refine ⟨L,by rw [he,inv_mul_cancel₀ hz,one_im],?_⟩
  intro u hu hi hr
  rw [he] at hi
  rw [he, mul_left_comm, I_mul_im] at hr
  exact mul_ne_zero (inv_ne_zero hz) hu (Complex.ext hr hi)

private theorem radial_lift (h : IsNestedEquilibrium U Γ B p s)
    (hy : AnalyticOnNhd ℝ (Y B) U) {A : E3 → E3} (ha : AnalyticOnNhd ℝ A U)
    (he : ∀ z ∈ U, inner ℝ (A z) (Y B z) = 1) (b : ℝ) :
    ∃ W : E3 → E3, ContDiffOn ℝ ∞ W (U \ Γ) ∧
      (∀ z ∈ U \ Γ, fderiv ℝ s z (W z) = b) ∧ ∀ z ∈ U \ Γ, inner ℝ (A z) (W z) = 0 := by
  let W (z : E3) := (b / ‖gradient s z‖ ^ 2) •
    (gradient s z - inner ℝ (A z) (gradient s z) • Y B z)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro z hz
    have hg : ContDiffAt ℝ ∞ (gradient s) z :=
      contDiffAt_gradient ((h.label.smooth.contDiffAt ((Analytic.isOpen_regular h).mem_nhds hz)).of_le
        (by simp))
    exact ((contDiffAt_const.div (hg.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.label.regular _ hz)))).smul
      (hg.sub (((ha _ hz.1).contDiffAt.inner ℝ hg).smul
        (hy _ hz.1).contDiffAt))).contDiffWithinAt
  · intro z hz
    unfold W
    rw [map_smul,map_sub,map_smul,ds_Y h hz,smul_zero,sub_zero,
      fderiv_eq_inner_gradient,real_inner_self_eq_norm_sq,smul_eq_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.label.regular _ hz)))]
  intro z hz
  unfold W
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,he _ hz.1,
    mul_one,sub_self,mul_zero]

namespace WaveBand

variable (w : WaveBand U Γ B p s D φ T)

include w

private theorem varying_mode (hv : fderiv ℝ (F B) x (Y B x) ≠ 0) (hx : x ∈ U) :
    ∃ n : ℤ, 0 < n ∧ mode B φ T n x ≠ 0 := by
  by_contra! h
  apply hv
  apply w.per.recover w.an hx
  intro l hl
  rw [w.per.along_Y w.eq w.an _ hx]
  rcases hl.eq_or_lt with rfl|hl
  · simp [UnitFourier.freq]
  rw [h l hl,mul_zero]

private theorem common_section (hn : 0 < n) (hc : ∀ z ∈ U, mode B φ T n z ≠ 0)
    (hd : ∀ z ∈ U, Critical U Γ s D z)
    (hz : ∀ z ∈ U, ∀ l : ℤ, 0 < l → mode B φ T l z = 0 → fderiv ℝ (mode B φ T l) z = 0)
    (b : ℝ) (hb : b ∈ D) (hx : x ∈ leaf (U \ Γ) s b) : False := by
  let c := mode B φ T n
  let Z := phaseField B c
  let A := phaseVector B c
  have hc' : AnalyticOnNhd ℝ c U := w.per.mode_analytic w.an n
  have hZ : AnalyticOnNhd ℝ Z U := (w.phase_analytic hn).mono (fun z hz => ⟨hz,hc _ hz⟩)
  have hy (z) (hu : z ∈ U) : fderiv ℝ c z (Y B z) ≠ 0 := w.dcY_ne hu hn (hc _ hu)
  have hne (z) (hu : z ∈ U) : Z z ≠ 0 := by
    obtain ⟨L,hzL,hL⟩ := w.closed z hu
    exact w.phase_ne hL (fun y h => hd _ (hL.1 h)) (fun y h => hz _ (hL.1 h))
      hn (fun y h => hc _ (hL.1 h)) hzL
  have hA : AnalyticOnNhd ℝ A U := by
    intro z hu
    have he : A =ᶠ[𝓝 z] fun y => B y - cross (B y) (Z y) := by
      filter_upwards [w.per.flow.isOpen.mem_nhds hu] with y hv
      have hh : cross (B y) (Z y) = B y - A y := phase_cross (w.eq.nonzero y hv) (hy y hv)
      rw [hh,sub_sub_cancel]
    exact ((w.an _ hu).sub (contDiffAt_cross (w.an _ hu).contDiffAt
      (hZ _ hu).contDiffAt).analyticAt).congr he.symm
  obtain ⟨W,hw,hs,hw'⟩ := radial_lift w.eq w.per.flow.field hA (fun z hu => phase_Y (hy z hu)) b
  obtain ⟨L,hL,hcut⟩ := cut (hc _ hx.1.1)
  let g := L ∘ c
  have hg : AnalyticOnNhd ℝ g U := fun z hu => (L.analyticAt _).comp (hc' z hu)
  have he (z) (hu : z ∈ U) (v) : fderiv ℝ g z v = L (fderiv ℝ c z v) := by
    rw [show g = L ∘ c by rfl, fderiv_comp _ L.differentiableAt (hc' z hu).differentiableAt,
      L.fderiv,ContinuousLinearMap.comp_apply]
  have ht (z) (hu : z ∈ U) (h0 : g z = 0) : fderiv ℝ g z (B z) ≠ 0 := by
    rw [he _ hu]
    unfold c
    rw [w.per.along_B w.eq w.an n hu, map_smul,smul_eq_mul]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hT := w.per.pos _ hu
    have hF := F_pos (w.eq.nonzero _ hu)
    exact mul_ne_zero (by positivity) (hcut _ (hc _ hu) h0)
  have hzero (z) (hu : z ∈ U) (v) (hv : inner ℝ (A z) v = 0) : fderiv ℝ g z v = 0 := by
    rw [he _ hu,show fderiv ℝ c z v = _ from w.phase_slope hu (hd _ hu) hn (hc _ hu) v,
      show inner ℝ (phaseVector B (mode B φ T n) z) v = 0 from hv,zero_smul,map_zero]
  obtain ⟨v,hv,hk⟩ := w.null_dir hb
  have hnv : v ≠ 0 := fun h => hv (congrArg Prod.snd h)
  obtain ⟨a,ha⟩ := phase_const (V := U \ Γ) (m := s) (t := b)
    (fun z h => hy _ h.1.1) v hnv (hk n)
  obtain ⟨X,hX⟩ := w.chart hb
  obtain ⟨M,hM⟩ := chart_basis (frameHyp w.eq) hX
  have hmk : M.symm v ≠ 0 := by simpa using hnv
  have hdir (u) : fderiv ℝ g (X u) (fderiv ℝ X u (M.symm v)) = 0 := by
    rw [hM,M.apply_symm_apply,he _ (chart_mem hX u).1.1,hk n _ (chart_mem hX u),map_zero]
  obtain ⟨C,hC,-,⟨e⟩,hopen⟩ := phase_circle (frameHyp w.eq) hX
    (w.eq.label.compact b (w.band.1 hb))
    ((hg.contDiffOn w.per.flow.isOpen.uniqueDiffOn).mono sdiff_subset) hmk hdir
    (fun z h => ht _ h.1.1) (show x ∈ leaf (leaf (U \ Γ) s b) g 0 from ⟨hx,hL⟩)
  exact no_section w.eq (w.band.1 hb) hg ht hw hs (fun z hu => hzero _ hu.1 _ (hw' z hu))
    e hC hopen hZ hne (fun z hu => hzero _ hu _ (phase_normal _ _ _)) (a := a)
    (fun z h => by rw [fderiv_eq_inner_gradient,real_inner_comm]; exact ha _ h)

/-- Step C6. Some invariant is not constant on the solid. -/
public theorem nonconstant : ∃ m, Inv U Γ s D m ∧ ∃ x ∈ U, ∃ y ∈ U, m x ≠ m y := by
  by_contra! h
  have hd (z) (hu : z ∈ U) : Critical U Γ s D z := by
    intro f hi
    have he : f =ᶠ[𝓝 z] fun _ => f z :=
      Filter.eventually_of_mem (w.per.flow.isOpen.mem_nhds hu) fun y hy => h _ hi _ hy _ hu
    rw [he.fderiv_eq,fderiv_fun_const,Pi.zero_apply]
  have hs (l : ℤ) (z) (hu : z ∈ U) (h0 : mode B φ T l z = 0) :
      ∀ y ∈ U, mode B φ T l y = 0 := by
    intro y hy
    have he := h _ (w.weight l) y hy z hu
    simpa [h0] using he
  have hz (z) (hu : z ∈ U) (l : ℤ) (_ : 0 < l) (h0 : mode B φ T l z = 0) :
      fderiv ℝ (mode B φ T l) z = 0 := by
    have he : mode B φ T l =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (w.per.flow.isOpen.mem_nhds hu) (hs _ _ hu h0)
    rw [he.fderiv_eq,fderiv_fun_const,Pi.zero_apply]
  obtain ⟨b,hb⟩ := w.band.2.2.2
  obtain ⟨x,hx,hv⟩ := w.varying b hb
  have hy : fderiv ℝ (F B) x (Y B x) ≠ 0 := by rw [Y_eq_frame B s]; exact hv
  obtain ⟨n,hn,hne⟩ := w.varying_mode hy hx.1.1
  exact w.common_section hn (fun z hu h0 => hne (hs n z hu h0 x hx.1.1)) hd hz b hb hx

end WaveBand

/-- Steps C1 and C6. If all field lines are closed and the field is
quasisymmetric on an interval of surfaces, either it is axisymmetric, or
`ClosedData` holds on a smaller interval and some invariant is not
constant. -/
public theorem closed_cases (h : IsNestedEquilibrium U Γ B p s) (ha : AnalyticOnNhd ℝ B U)
    (hD : IsBandInterval (s '' (U \ Γ)) D)
    (hq : ∀ t ∈ D, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s)
    (hc : ∀ x ∈ U, OnClosedLine U B x) :
    IsAxisymmetric U B ∨ ∃ I T c, ClosedData U Γ B p s I T c ∧
      ∃ m, Inv U Γ s I m ∧ ∃ x ∈ U, ∃ y ∈ U, m x ≠ m y := by
  rcases varying_band h ha hD hq with hax|⟨I,hi,sub,hv⟩
  · exact Or.inl hax
  obtain ⟨φ,T,hT⟩ := period_exists h ha hc
  have w : WaveBand U Γ B p s I φ T := ⟨h,ha,hc,hi,fun t ht => hq _ (sub ht),hv,hT⟩
  exact Or.inr ⟨I,T,mode B φ T,w.data,w.nonconstant⟩

end QS.Analytic
