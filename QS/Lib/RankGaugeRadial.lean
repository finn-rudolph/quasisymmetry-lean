module

public import QS.Lib.RankGaugeArea
import QS.Proofs.DefiniteChartDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The longitude correction is the line integral on rays of the mean covector
divided by the longitudinal pairing. Smooth division gives the new coefficient. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Set Filter Topology DefiniteDisk.Chart
open scoped ContDiff

noncomputable section

variable {δ : ℝ} {p q a : Plane → ℝ}

theorem ray_disc {z : Plane} (hz : z ∈ disc δ) {t : ℝ} (ht : t ∈ uIcc 0 1) :
    t • z ∈ disc δ := by
  rw [uIcc_of_le zero_le_one] at ht
  change ((t*z.1)^2 + (t*z.2)^2)/2 < δ
  change (z.1^2+z.2^2)/2 < δ at hz
  have hh : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  rw [mul_pow, mul_pow, ← mul_add, mul_div_assoc]
  exact (mul_le_of_le_one_left (by positivity) hh).trans_lt hz

def ray (p q : Plane → ℝ) (z : Plane) (t : ℝ) : ℝ :=
  z.1 * p (t • z) + z.2 * q (t • z)

def radial (p q : Plane → ℝ) (z : Plane) := ∫ t in (0:ℝ)..1, ray p q z t

theorem radial_smooth (hp : ContDiffOn ℝ ∞ p (disc δ)) (hq : ContDiffOn ℝ ∞ q (disc δ)) :
    ContDiffOn ℝ ∞ (radial p q) (disc δ) := by
  have ht : ContDiffOn ℝ ∞ (fun w : Plane × ℝ => w.2 • w.1) (disc δ ×ˢ uIcc 0 1) :=
    contDiffOn_snd.smul contDiffOn_fst
  have hm : MapsTo (fun w : Plane × ℝ => w.2 • w.1) (disc δ ×ˢ uIcc 0 1) (disc δ) :=
    fun _ hw => ray_disc hw.1 hw.2
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (ray p q)) (disc δ ×ˢ uIcc 0 1) :=
    (contDiffOn_fst.fst.mul (hp.comp ht hm)).add (contDiffOn_fst.snd.mul (hq.comp ht hm))
  exact hf.parametric_intervalIntegral (open_disc _)

theorem radial_eq (p q : Plane → ℝ) (z : Plane) (u : ℝ) :
    radial p q (u • z) = ∫ t in (0:ℝ)..u, ray p q z t := by
  have he := intervalIntegral.smul_integral_comp_mul_right (ray p q z) (a := 0) (b := 1) u
  rw [zero_mul,one_mul,smul_eq_mul,← intervalIntegral.integral_const_mul] at he
  rw [← he,radial]
  apply intervalIntegral.integral_congr
  intro t _
  simp [ray,smul_smul]
  ring

theorem radial_deriv (hp : ContDiffOn ℝ ∞ p (disc δ)) (hq : ContDiffOn ℝ ∞ q (disc δ))
    {z : Plane} (hz : z ∈ disc δ) :
    fderiv ℝ (radial p q) z z = z.1*p z + z.2*q z := by
  let U := (fun t : ℝ => t • z) ⁻¹' disc δ
  have ht : Continuous (fun t : ℝ => t • z) := by fun_prop
  have hc : ContinuousOn (ray p q z) U :=
    (continuousOn_const.mul (hp.continuousOn.comp ht.continuousOn (mapsTo_preimage _ _))).add
      (continuousOn_const.mul (hq.continuousOn.comp ht.continuousOn (mapsTo_preimage _ _)))
  have he : HasDerivAt (fun t : ℝ => radial p q (t • z)) (ray p q z 1) 1 := by
    simp_rw [radial_eq]
    exact ftc ((open_disc _).preimage ht) hc (fun _ h => ray_disc hz h)
  have hl : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).smul_const z
  have hd := ((radial_smooth hp hq).contDiffAt ((open_disc _).mem_nhds hz)).differentiableAt
    (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (one_smul ℝ z).symm
  simpa [ray] using h.unique he

theorem angular_divide (hp : Smooth p) (hq : Smooth q)
    (he : ∀ᶠ z in 𝓝 0, z.1 * p z + z.2 * q z = 0) :
    ∃ b : Plane → ℝ, Smooth b ∧ ∀ᶠ z in 𝓝 0, p z = -z.2*b z ∧ q z = z.1*b z := by
  obtain ⟨r,hr,h⟩ := small_disc ((show ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ p z from hp).and
    ((show ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ q z from hq).and he))
  have ha : ContDiffOn ℝ ∞ (fun w : Cover => q w.2) (tube r) :=
    fun w hw => (((h _ hw.2).2.1).comp w contDiffAt_snd).contDiffWithinAt
  have hb : ContDiffOn ℝ ∞ (fun w : Cover => -p w.2) (tube r) :=
    fun w hw => (((h _ hw.2).1.comp w contDiffAt_snd).neg).contDiffWithinAt
  obtain ⟨b,hs,hh⟩ := divide_radial ha hb (by
    intro w hw
    linarith [(h _ hw.2).2.2])
  have hs' : ContDiffOn ℝ ∞ (fun z => b (0,z)) (disc r) :=
    hs.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨trivial,hz⟩)
  refine ⟨fun z => b (0,z), smooth_of_disc hr hs',?_⟩
  filter_upwards [(open_disc _).mem_nhds (zero_disc hr)] with z hz
  obtain ⟨h1,h2⟩ := hh (0,z) ⟨trivial,hz⟩
  exact ⟨by simpa using congrArg Neg.neg h2, h1⟩

/-- Shift the action time by minus f. -/
theorem radial_gauge (hp : Smooth p) (hq : Smooth q) (ha : Smooth a) (ha0 : a 0 ≠ 0) :
    ∃ (f b : Plane → ℝ), Smooth f ∧ Smooth b ∧
      ∀ᶠ z in 𝓝 0, p z - a z * part X f z = -z.2 * b z ∧
        q z - a z * part Y f z = z.1 * b z := by
  have hn := ha.zero.continuousAt.eventually_ne ha0
  have hh : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (fun u => p u / a u) z ∧
      ContDiffAt ℝ ∞ (fun u => q u / a u) z := by
    filter_upwards [hp,hq,ha,hn] with z h1 h2 h3 h4
    exact ⟨h1.div h3 h4,h2.div h3 h4⟩
  obtain ⟨r,hr,h⟩ := small_disc hh
  have h1 : ContDiffOn ℝ ∞ (fun u => p u / a u) (disc r) :=
    fun _ hz => (h _ hz).1.contDiffWithinAt
  have h2 : ContDiffOn ℝ ∞ (fun u => q u / a u) (disc r) :=
    fun _ hz => (h _ hz).2.contDiffWithinAt
  let f := radial (fun u => p u / a u) (fun u => q u / a u)
  have hf : Smooth f := smooth_of_disc hr (radial_smooth h1 h2)
  have sm {g : Plane → ℝ} (hg : Smooth g) (v : Plane) :
      Smooth (fun z => g z - a z * part v f z) := by
    filter_upwards [hg,ha,hf.dp v] with z h1 h2 h3
    exact h1.sub (h2.mul h3)
  obtain ⟨b,hb,he⟩ := angular_divide (sm hp X) (sm hq Y) (by
    filter_upwards [(open_disc _).mem_nhds (zero_disc hr),hn] with z hz hn
    have hd : fderiv ℝ f z z = z.1 * (p z / a z) + z.2 * (q z / a z) :=
      radial_deriv h1 h2 hz
    rw [lin (fderiv ℝ f z) z,smul_eq_mul,smul_eq_mul] at hd
    unfold part
    field_simp at hd
    linear_combination -hd)
  exact ⟨f,b,hf,hb,he⟩

end
end QS.RankDisk.Gauge
