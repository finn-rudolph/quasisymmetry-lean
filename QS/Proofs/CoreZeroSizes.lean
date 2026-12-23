module

public import QS.Proofs.CoreZeroBand
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smallness of the derivatives of the current defect and the fitted generator. All
differentiations of the fit in these estimates hold the choice of rotation fixed. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem post_bound (a : E →L[ℝ] F) {f : E3 → E} {g : Scalar} (h : c.test f =O[atTop] g) :
    c.test (a ∘ f) =O[atTop] g :=
  (IsBigO.of_bound ‖a‖ (Eventually.of_forall fun n => a.le_opNorm (f (c.p n)) :
    ∀ᶠ n in atTop, ‖c.test (a ∘ f) n‖ ≤ ‖a‖ * ‖c.test f n‖)).trans h

theorem d_post (a : E →L[ℝ] F) {f : E3 → E} (hf : c.Smooth f) (X : VF) :
    EqOn (D X (a ∘ f)) (a ∘ D X f) c.patch := by
  intro x hx
  exact DFunLike.congr_fun (a.hasFDerivAt.comp x (c.df hf hx).hasFDerivAt).fderiv _

theorem Band.post {c : Frame} {g : Scalar} {f : E3 → E} (h : c.Band g f) (a : E →L[ℝ] F) :
    c.Band g (a ∘ f) := by
  refine ⟨a.contDiff.comp_contDiffOn h.smooth, c.post_bound a (g := c.s) h.size, ?_⟩
  rw [c.test_eq (c.d_post a h.smooth c.L)]
  exact c.post_bound a h.diff

variable {f : E3 → E} {g : Scalar}

theorem band_of_diff (hs : c.s =O[atTop] g) (hf : c.Smooth f) (h : c.Small f)
    (hd : c.Small (fderiv ℝ f)) : c.Band g f :=
  ⟨hf, h, (c.apply_bound (g := c.s) hd c.sL).trans hs⟩

theorem low_of_diff (hs : c.s =O[atTop] g) (hf : c.Smooth f) (h : c.Small f)
    (hd : c.Small (fderiv ℝ f)) (hd' : c.Small (fderiv ℝ (fderiv ℝ f))) : c.Low g f :=
  ⟨c.band_of_diff hs hf h hd, fun _ hx =>
    (c.band_of_diff hs (hf.fderiv_of_isOpen c.op (by simp)) hd hd').eval hs hx⟩

omit [NormedSpace ℝ E] in
theorem small_defct {m : ℕ} (eq : ∀ x ∈ c.patch,
    ‖f x‖ = ‖iteratedFDeriv ℝ m c.defct x‖) : c.Small f := by
  obtain ⟨γ, _, _, image, _⟩ := c.b.fill.axis.2
  have hx : γ 0 ∈ c.b.Γ := image ▸ mem_range_self 0
  obtain ⟨V, op, inc, _, C, pos, bd⟩ := (c.hw.singular _ hx).1 m 1
  rw [c.b.core.orbit _ hx] at inc
  refine IsBigO.of_bound C ?_
  filter_upwards [c.hc.close V op inc] with j hj
  have h := bd _ hj
  rw [pow_one] at h
  rw [test, Function.comp_apply, eq _ (c.mem j), s, norm_sizes]
  exact (le_add_of_nonneg_right (norm_nonneg
    (iteratedFDeriv ℝ m (defectPotential c.b.B c.b.Φ) (c.p j)))).trans (h.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (norm_nonneg (fderiv ℝ (fderiv ℝ c.b.Ψ) (c.p j)))) pos.le))

theorem low_defct (hs : c.s =O[atTop] g) : c.Low g c.defct :=
  c.low_of_diff hs c.sDefct
    (c.small_defct (m := 0) fun _ _ => (norm_iteratedFDeriv_zero).symm)
    (c.small_defct (m := 1) fun _ _ => (norm_iteratedFDeriv_one c.defct).symm)
    (c.small_defct (m := 2) fun _ _ => by
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one])

def dk := fderiv ℝ c.b.K
def axis := fitAxis c.b.K
def remainder (x : E3) := c.dk x - crossLeftCLM (c.axis x)

theorem sdk : c.Smooth c.dk := c.sK.fderiv_of_isOpen c.op (by simp)

omit [NormedSpace ℝ E] in
/-- Only use time zero in the fitted square estimate here. -/
theorem small_K {m : ℕ} (hm : m ≤ 5)
    (eq : ∀ x ∈ c.patch, ‖f x‖ = ‖iteratedFDeriv ℝ m (c.b.K - fit c.b.K x) x‖) :
    c.Small f := by
  obtain ⟨V, op, inc, _, C, _, bound⟩ := c.hs
  have aux : c.test f =O[atTop] (c.s * c.s) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [c.hc.close V op inc] with j hj
    have h := bound _ hj 0 ⟨le_rfl, Real.two_pi_pos.le⟩ m hm
    rw [c.b.core.extended.action.zero _ (c.sub (c.mem j)), sq] at h
    rw [test, Function.comp_apply, eq _ (c.mem j), Pi.mul_apply, norm_mul, s, norm_sizes]
    exact h
  exact aux.trans (Scale.left c.hc.bounded (Scale.refl _))

theorem small_rem : c.Small c.remainder :=
  c.small_K (m := 1) (by decide) fun x hx => by
    rw [norm_iteratedFDeriv_one, c.b.diff_fit x (c.sub hx)]
    rfl

theorem small_dk₂ : c.Small (fderiv ℝ c.dk) :=
  c.small_K (m := 2) (by decide) fun x hx => (c.b.norm_two_fit x (c.sub hx)).symm

theorem band_dk (hs : c.s =O[atTop] g) (X : VF) (hx : c.Smooth X) : c.Band g (D X c.dk) := by
  refine (c.band_of_diff hs (c.sdk.fderiv_of_isOpen c.op (by simp)) c.small_dk₂ ?_).eval hs hx
  refine c.small_K (m := 3) (by decide) fun x hx => ?_
  have he : EqOn (fderiv ℝ (c.b.K - fit c.b.K x))
      (fun y => c.dk y - crossLeftCLM (c.axis x)) c.patch := fun _ hy => c.b.diff_fit x (c.sub hy)
  have he' : fderiv ℝ (fderiv ℝ (c.b.K - fit c.b.K x)) =ᶠ[𝓝 x] fderiv ℝ c.dk := by
    filter_upwards [c.op.mem_nhds hx] with y hy
    rw [(he.eventuallyEq_of_mem (c.op.mem_nhds hy)).fderiv_eq, fderiv_sub_const]
  rw [← norm_iteratedFDeriv_fderiv (n := 2), ← norm_iteratedFDeriv_fderiv (n := 1),
    norm_iteratedFDeriv_one, he'.fderiv_eq]

theorem small_dΨ : c.Small (fderiv ℝ c.b.Ψ) := by
  refine IsBigO.of_bound' (Eventually.of_forall fun j => ?_)
  rw [s, norm_sizes]
  exact le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ c.b.Ψ) (c.p j)))

theorem small_dΨ₂ : c.Small (fderiv ℝ (fderiv ℝ c.b.Ψ)) := by
  refine IsBigO.of_bound' (Eventually.of_forall fun j => ?_)
  rw [s, norm_sizes]
  exact le_add_of_nonneg_left (norm_nonneg (fderiv ℝ c.b.Ψ (c.p j)))

theorem small_prim (X : VF) (hx : c.Smooth X) : c.Small (D X c.b.Ψ) :=
  c.apply_bound (g := c.s) c.small_dΨ hx

theorem small_twice {Y : VF} (X : VF) (hx : c.Smooth X) (hy : c.Smooth Y) :
    c.Small (D X (D Y c.b.Ψ)) := by
  have h : c.Small (fun x => fderiv ℝ (fderiv ℝ c.b.Ψ) x (X x) (Y x)) :=
    c.apply_bound (g := c.s) (c.apply_bound (g := c.s) c.small_dΨ₂ hx) hy
  exact (h.add (c.small_prim _ (c.dir hy hx))).congr fun _ hz => (c.d_D X hy c.sΨ hz).symm

end

end QS.CoreZero.Frame
