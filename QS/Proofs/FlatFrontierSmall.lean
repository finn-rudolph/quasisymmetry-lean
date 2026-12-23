module

public import QS.Proofs.FlatFrontierLevel
public import QS.Proofs.FlatFrontierStrips
import QS.Proofs.FlatFrontierOrbit
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import QS.Proofs.FlatFrontierEstimatesDisplaced
import QS.Proofs.FlatFrontierEstimatesPhysical
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-! An order-zero calculus for smooth physical errors on the closed slab. Return
to the all-derivative classes by the interpolation theorem. -/

@[expose] public section

namespace QS.FlatCollar

open Set Filter Topology FlatFrontierLevel
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def Small (d : FlatCollar) (k : ℝ) (g : E3 → E) : Prop :=
  ∀ b : ℝ, 0 < b → b < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ d.slab τ,
    ‖g x‖ ≤ C * d.F τ ^ b

variable {d : FlatCollar} {k ε : ℝ} {f g : E3 → E} {h : E3 → F}

theorem mem_slab_mono {τ ε} (hle : τ ≤ ε) : d.slab τ ⊆ d.slab ε :=
  image_mono (strip_mono' hle)

theorem Small.compare (hf : d.Small k f) (hε : 0 < ε) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x ∈ d.slab ε, ‖h x‖ ≤ M * ‖f x‖) : d.Small k h := by
  intro b hb hbk
  obtain ⟨C,hC,hc⟩ := hf _ hb hbk
  refine ⟨M*C,by positivity,?_⟩
  filter_upwards [hc,Ioc_mem_nhdsGT hε] with τ hτ ht
  intro x hx
  rw [mul_assoc]
  exact (hle x (mem_slab_mono ht.2 hx)).trans (mul_le_mul_of_nonneg_left (hτ x hx) hM)

theorem Small.congr (hf : d.Small k f) (hε : 0 < ε)
    (he : ∀ x ∈ d.slab ε, g x = f x) : d.Small k g :=
  hf.compare hε zero_le_one fun x hx => by rw [he _ hx,one_mul]

theorem Small.sub (hf : d.Small k f) (hg : d.Small k g) : d.Small k (fun x => f x - g x) := by
  intro b hb hbk
  obtain ⟨C,hC,hc⟩ := hf _ hb hbk
  obtain ⟨D,hD,hd⟩ := hg _ hb hbk
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd] with τ hτ ht
  intro x hx
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hτ x hx) (ht x hx))

theorem Small.add (hf : d.Small k f) (hg : d.Small k g) : d.Small k (fun x => f x + g x) := by
  intro b hb hbk
  obtain ⟨C,hC,hc⟩ := hf _ hb hbk
  obtain ⟨D,hD,hd⟩ := hg _ hb hbk
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd] with τ hτ ht
  intro x hx
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hτ x hx) (ht x hx))

theorem ScalarBound.small {f : E3 → ℝ} (hf : d.ScalarBound 1 f) : d.Small 1 f := by
  intro b hb hb'
  obtain ⟨C,hC,η,hη,h⟩ := hf.2 0 (1-b) (by linarith) (by linarith) (by linarith)
  refine ⟨C,hC.le,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hη.1] with τ hτ
  rintro _ ⟨y,hy,rfl⟩
  have he := h τ hτ _ rfl y hy 0 le_rfl
  rwa [norm_iteratedFDeriv_zero,Complex.norm_real,sub_sub_cancel] at he

variable (hv : d.Valid)
include hv

theorem Small.scale {F' : Type*} [NormedAddCommGroup F'] {c : E3 → F'}
    (hf : d.Small k f) (hε : 0 < ε) (hle : ε ≤ d.ε)
    (hc : ∀ x ∈ d.slab ε, ContinuousAt c x) (hcomp : ∀ x ∈ d.slab ε, ‖h x‖ ≤ ‖c x‖ * ‖f x‖) :
    d.Small k h := by
  obtain ⟨M,hM⟩ := (compact_slab hv hε.le hle).exists_bound_of_continuousOn
    (f := c) (fun x hx => (hc x hx).continuousWithinAt)
  exact hf.compare hε (le_max_right M 0) fun x hx =>
    (hcomp x hx).trans (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _))

theorem Small.bilinear {F' : Type*} [NormedAddCommGroup F'] {z : E3 → F'}
    (hf : d.Small 1 f) (hh : d.Small 1 h)
    (hcomp : ∀ x, ‖z x‖ ≤ ‖f x‖ * ‖h x‖) : d.Small 2 z := by
  intro b hb hb'
  obtain ⟨C,hC,hc⟩ := hf (b/2) (by positivity) (by linarith)
  obtain ⟨D,hD,hd⟩ := hh (b/2) (by positivity) (by linarith)
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hc,hd,Ioc_mem_nhdsGT hv.width] with τ hτ ht hτ'
  intro x hx
  have hF := d.F_nonneg_of_valid hv τ hτ'
  have h0 : 0 ≤ b/2 := by positivity
  convert (hcomp x).trans (mul_le_mul (hτ x hx) (ht x hx) (norm_nonneg _) (by positivity)) using 1
  rw [mul_mul_mul_comm C (d.F τ ^ (b/2)) D,← Real.rpow_add_of_nonneg hF h0 h0,add_halves]

theorem small_vector {g : E3 → E3} (hs : ∀ i, d.Small k (fun x => g x i)) : d.Small k g := by
  intro b hb hb'
  choose C hC hc using fun i => hs i b hb hb'
  let M := C 0 + C 1 + C 2
  have hM : 0 ≤ M := add_nonneg (add_nonneg (hC _) (hC _)) (hC _)
  have he : ∀ i, C i ≤ M := by
    intro i
    fin_cases i <;> dsimp [M] <;> linarith [hC 0,hC 1,hC 2]
  refine ⟨3*M,by positivity,?_⟩
  filter_upwards [Filter.eventually_all.mpr hc,Ioc_mem_nhdsGT hv.width] with τ hτ ht
  intro x hx
  rw [mul_assoc]
  exact norm_le_three_mul_d fun i => by
    rw [← Real.norm_eq_abs]
    exact (hτ i x hx).trans (mul_le_mul_of_nonneg_right (he i)
      (Real.rpow_nonneg (d.F_nonneg_of_valid hv τ ht) _))

theorem VectorBound.small {g : E3 → E3} (hs : d.VectorBound 1 g) : d.Small 1 g :=
  small_vector hv fun i => (hs i).small

theorem physical_bound {f : E3 → ℝ} (hε : 0 < ε) (hle : ε ≤ d.ε)
    (hs : ∀ x ∈ d.slab ε, ContDiffAt ℝ ∞ f x) (hf : d.Small k f) : d.ScalarBound k f := by
  let g : Signal := fun y => (f (d.χ y) : ℂ)
  have hg (y) (hy : y ∈ strip ε) : ContDiffAt ℝ ∞ g y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((hs _ ⟨y,hy,rfl⟩).comp y (hv.chart y (d.mem_box_of_strip hv hle hy)).1)
  refine d.bound_of_family hv {g} hε hle ?_ ?_ ?_
  · rintro _ rfl y hy
    exact hg _ hy
  · intro j
    let K := Icc 0 ε ×ˢ (Icc 0 d.L ×ˢ Icc 0 (2*Real.pi))
    have hc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨C,-,h⟩ := FrontierStrip.compact_bound (f := g) hc (fun y hy => hg y ⟨hy.1,trivial⟩) j
    refine ⟨C,ε,hε,?_⟩
    rintro τ hτ _ rfl y hy
    have hy' := strip_mono' hτ.2 hy
    obtain ⟨m,hm,φ,hφ,he⟩ := FrontierStrip.strip_periodic hε hv.length hg
      (fun z hz => by unfold g; rw [d.chart_add_L hv (d.mem_box_of_strip hv hle hz)])
      (fun z hz => by unfold g; rw [d.chart_add_two_pi hv (d.mem_box_of_strip hv hle hz)]) j hy'
    rw [he]
    exact h (y.1,m,φ) ⟨hy'.1,hm,hφ⟩ _ le_rfl
  · intro b hb hb'
    obtain ⟨C,-,h⟩ := hf b hb hb'
    obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    refine ⟨C,a/2,half_pos ha,?_⟩
    rintro τ hτ _ rfl y hy
    have hτ' : τ ∈ Ioo 0 a := ⟨hτ.1,hτ.2.trans_lt (half_lt_self ha)⟩
    rw [show g y = ↑(f (d.χ y)) from rfl,Complex.norm_real]
    exact ha' hτ' _ ⟨y,hy,rfl⟩

end QS.FlatCollar
