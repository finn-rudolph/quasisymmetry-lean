module

public import QS.Lib.Vector3
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! Local forms of the weighted estimates for `NonzeroPairingJoin`.

We work with s = 1/t. A flux V contributes s div V + 2 dφ(V), the divergence
after multiplying by exp(2φ/s) and scaling by s. Keeping these terms until
the final integration allows a single cutoff on the flux alone. -/

@[expose] public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff

abbrev Scalar := E3 → ℝ
abbrev Field := E3 → E3

def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

def along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Field) (f : E3 → E) (x : E3) : E := fderiv ℝ f x (B x)

def col {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E3 → E) (i : Fin 3) (x : E3) : E := fderiv ℝ f x (e i)

def lap (u : Scalar) := divergence (gradient u)

def hessSq (u : Scalar) (x : E3) := ∑ i, ‖col (gradient u) i x‖ ^ 2

def energy (u : Scalar) (x : E3) := ‖gradient u x‖ ^ 2 + hessSq u x

def jet (U : Field) : Option (Fin 3) → Field
  | none => U
  | some i => col U i

def mass {ι : Type} [Fintype ι] (f : ι → Field) (x : E3) := ∑ i, ‖f i x‖ ^ 2

def cost {ι : Type} [Fintype ι] (B : Field) (f : ι → Field) := mass (fun i => along B (f i))

def cost₂ {ι : Type} [Fintype ι] (B : Field) (f : ι → Field) :=
  mass (fun i => along B (along B (f i)))

theorem energy_nonneg (u : Scalar) (x : E3) : 0 ≤ energy u x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mass_nonneg {ι : Type} [Fintype ι] (f : ι → Field) (x : E3) : 0 ≤ mass f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_le {ι : Type} [Fintype ι] (f : ι → Field) (x : E3) (i : ι) :
    ‖f i x‖ ^ 2 ≤ mass f x :=
  Finset.single_le_sum (f := fun j => ‖f j x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E3} {B : Field} {f : E3 → E}

theorem smooth_along (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) (hf : ContDiffOn ℝ ∞ f W) :
    ContDiffOn ℝ ∞ (along B f) W :=
  (hf.fderiv_of_isOpen hW (by simp)).clm_apply hB

theorem smooth_col (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (i : Fin 3) :
    ContDiffOn ℝ ∞ (col f i) W :=
  (hf.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem smooth_div (hW : IsOpen W) (hB : ContDiffOn ℝ ∞ B W) :
    ContDiffOn ℝ ∞ (divergence B) W :=
  ContDiffOn.sum fun i _ => contDiffOn_partialDeriv hB hW i i

theorem diff {x : E3} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hx : x ∈ W) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)

/-- The same convention for all fields, regardless of the orientation of the original label. -/
def Vanishes (r : Scalar) (o : E3) (f : E3 → E) : Prop :=
  ∀ᶠ x in 𝓝 o, r x < 0 → f x = 0

theorem Vanishes.deriv_zero {r : Scalar} {o : E3} (hf : Vanishes r o f)
    (hr : ContDiffOn ℝ ∞ r W) (hW : IsOpen W) (ho : o ∈ W) :
    ∀ᶠ x in 𝓝 o, r x < 0 → fderiv ℝ f x = 0 := by
  filter_upwards [eventually_eventually_nhds.2 hf, hW.mem_nhds ho] with x hx hxW hrx
  have h : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hx, (hr.continuousOn.continuousAt (hW.mem_nhds hxW)).eventually
      (gt_mem_nhds hrx)] with y hy hy'
    exact hy hy'
  rw [h.fderiv_eq]
  exact fderiv_const_apply 0

/-- Regularity for one flux family. Only a bound near (0,o) and spatial C¹ are needed. -/
structure Safe (r : Scalar) (o : E3) (V : ℝ → Field) : Prop where
  cont : ContinuousAt (fun p : ℝ × E3 => V p.1 p.2) (0, o)
  smooth : ∀ᶠ x in 𝓝 o, ∀ s, ContDiffAt ℝ 1 (V s) x
  zero : ∀ᶠ x in 𝓝 o, r x < 0 → ∀ s, V s x = 0

def wd (φ : Scalar) (s : ℝ) (V : Field) (x : E3) :=
  s * divergence V x + 2 * fderiv ℝ φ x (V x)

/-- Local inequality F ≤ s div V + 2 dφ(V), uniform for small positive s. -/
def Gain (r φ : Scalar) (o : E3) (F : ℝ → Scalar) : Prop :=
  ∃ V : ℝ → Field, Safe r o V ∧
    ∀ᶠ p : ℝ × E3 in 𝓝 (0, o), 0 < p.1 → F p.1 p.2 ≤ wd φ p.1 (V p.1) p.2

variable {o : E3} {r φ : Scalar} {F G : ℝ → Scalar} {V Z : ℝ → Field}

theorem Safe.add (hV : Safe r o V) (hZ : Safe r o Z) :
    Safe r o (fun s x => V s x + Z s x) where
  cont := hV.cont.add hZ.cont
  smooth := by
    filter_upwards [hV.smooth, hZ.smooth] with x h k s
    exact (h s).add (k s)
  zero := by
    filter_upwards [hV.zero, hZ.zero] with x h k hx s
    rw [h hx s, k hx s, add_zero]

theorem Safe.scale (hV : Safe r o V) {a : ℝ → ℝ} (ha : ContinuousAt a 0) :
    Safe r o (fun s x => a s • V s x) where
  cont := (ha.comp (x := ((0 : ℝ), o)) continuousAt_fst).smul hV.cont
  smooth := by
    filter_upwards [hV.smooth] with x h s
    exact (show ContDiffAt ℝ 1 (fun _ : E3 => a s) x from contDiffAt_const).smul (h s)
  zero := by
    filter_upwards [hV.zero] with x h hx s
    rw [h hx s, smul_zero]

theorem wd_add {x : E3} {A D : Field} (hA : DifferentiableAt ℝ A x)
    (hD : DifferentiableAt ℝ D x) (φ : Scalar) (s : ℝ) :
    wd φ s (fun y => A y + D y) x = wd φ s A x + wd φ s D x := by
  simp only [wd, divergence_add hA hD, map_add]
  ring

theorem wd_scale {x : E3} {A : Field} (hA : DifferentiableAt ℝ A x)
    (φ : Scalar) (s a : ℝ) :
    wd φ s (fun y => a • A y) x = a * wd φ s A x := by
  simp only [wd, divergence_smul (differentiableAt_const a) hA, fderiv_const_apply, zero_apply,
    map_smul, smul_eq_mul]
  ring

theorem Gain.mono (h : Gain r φ o F)
    (hle : ∀ᶠ p : ℝ × E3 in 𝓝 (0, o), 0 < p.1 → G p.1 p.2 ≤ F p.1 p.2) : Gain r φ o G := by
  obtain ⟨V, hV, h⟩ := h
  refine ⟨V, hV, ?_⟩
  filter_upwards [h, hle] with p hp hp' hs
  exact (hp' hs).trans (hp hs)

theorem Gain.add (h : Gain r φ o F) (k : Gain r φ o G) :
    Gain r φ o (fun s x => F s x + G s x) := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨Z, hZ, k⟩ := k
  refine ⟨_, hV.add hZ, ?_⟩
  filter_upwards [h, k, continuousAt_snd.eventually hV.smooth,
    continuousAt_snd.eventually hZ.smooth] with p hp kp hv hz hs
  rw [wd_add ((hv p.1).differentiableAt (by simp)) ((hz p.1).differentiableAt (by simp))]
  exact add_le_add (hp hs) (kp hs)

theorem Gain.scale (h : Gain r φ o F) (a : ℝ → ℝ) (ha : ContinuousAt a 0)
    (hpos : ∀ s, 0 < s → 0 ≤ a s) : Gain r φ o (fun s x => a s * F s x) := by
  obtain ⟨V, hV, h⟩ := h
  refine ⟨_, hV.scale ha, ?_⟩
  filter_upwards [h, continuousAt_snd.eventually hV.smooth] with p hp hv hs
  rw [wd_scale ((hv p.1).differentiableAt (by simp))]
  exact mul_le_mul_of_nonneg_left (hp hs) (hpos _ hs)

theorem Gain.sum {ι : Type} [Fintype ι] {f : ι → ℝ → Scalar}
    (h : ∀ i, Gain r φ o (f i)) : Gain r φ o (fun s x => ∑ i, f i s x) := by
  classical
  suffices ∀ S : Finset ι, Gain r φ o (fun s x => ∑ i ∈ S, f i s x) from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, ⟨continuousAt_const, Eventually.of_forall fun _ _ =>
      contDiffAt_const, Eventually.of_forall fun _ _ _ => rfl⟩, ?_⟩
    exact Eventually.of_forall fun p _ => by simp [wd, divergence, partialDeriv]
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end QS.JoinCarleman
