module

public import QS.Proofs.CoreZeroGainVector
public import QS.Proofs.CoreZeroGainPull
import QS.Proofs.AngularDefectFlow
import QS.Lib.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A normalized o(1) estimate for every phase of the orbit is
preserved by averaging with smooth kernels and by starting the
average at any other phase. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch.Travel

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

variable {c : Patch} (a : c.Travel) {ι : Type} {n : ℕ}

def args (i : ℕ) (u t : ℝ) : Args := (a.z i,c.b.Φ u (a.z i),t)

def Uniform (f : Args → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ u ∈ times, ∀ t ∈ Icc (0:ℝ) 1,
    |a.scale i * f (a.args i u t)| ≤ ε

theorem within : ∀ᶠ i in atTop, a.z i ∈ c.W ∧ ∀ u, c.b.Φ u (a.z i) ∈ c.W := by
  obtain ⟨V,T,v,_,inc,sub,r⟩ := c.hw.orbit_compact
  filter_upwards [a.conv.eventually (v.open_fit.mem_nhds (v.around a.onCore))] with i hi
  exact ⟨inc (sub hi), fun u => inc (r _ hi u)⟩

theorem coef {f : Args → ℝ} (s : ContDiffOn ℝ ∞ f (domain c.W)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ u, ∀ t ∈ Icc (0:ℝ) 1, |f (a.args i u t)| ≤ C := by
  obtain ⟨V,T,v,ct,inc,sub,r⟩ := c.hw.orbit_compact
  obtain ⟨C,p⟩ := (ct.prod (ct.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).exists_bound_of_continuousOn
    (s.continuousOn.mono (fun _ hp => ⟨inc hp.1,inc hp.2.1,trivial⟩))
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [a.conv.eventually (v.open_fit.mem_nhds (v.around a.onCore))] with i hi u t ht
  exact (p _ ⟨sub hi,r _ hi u,ht⟩).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem shift {f : Field} (h : a.Van f) :
    a.Uniform (fun p => f (p.1,c.b.path p.2.1 p.2.2)) := by
  intro ε he
  filter_upwards [a.within,Small.event h he] with i hi b u _ t _
  have z := (c.hw.within hi.1).1
  have p : Function.Periodic (fun v => c.b.Φ v (a.z i)) period :=
    c.b.core.extended.action.add_period z
  obtain ⟨v,hv,e⟩ := p.exists_mem_Ico₀ period_pos (t*period+u)
  change c.b.Φ _ _ = c.b.Φ _ _ at e
  change |a.scale i * f (a.z i,c.b.Φ (t*period) (c.b.Φ u (a.z i)))| ≤ ε
  rw [← c.b.core.extended.action.add _ z,e]
  exact b v (Ico_subset_Icc_self hv)

theorem lifted {F : ArrayField c.b ι} (p : ∀ k, a.tiny.Jets n
    (fun y => F.val k y.1 y.2)) {f : Args → ℝ} (h : F.Pull c.W n f) :
    a.Uniform f := by
  induction h with
  | input k l hl =>
    apply a.shift (f := fun p => pds l (F.val k p.1) p.2)
    exact a.tiny.change ((p k).val _ hl) fun _ hp => c.frozen_carts (p k).sm l hp
  | add _ _ x y =>
    intro ε he
    filter_upwards [x _ (half_pos he),y _ (half_pos he)] with i hi hj u hu t ht
    rw [mul_add]
    exact (abs_add_le _ _).trans ((add_le_add (hi u hu t ht) (hj u hu t ht)).trans_eq
      (add_halves ε))
  | mul s _ x =>
    intro ε he
    obtain ⟨C,hc,b⟩ := a.coef s
    filter_upwards [b,x _ (div_pos he hc)] with i hi hj u hu t ht
    rw [mul_left_comm,abs_mul]
    exact (mul_le_mul (hi u t ht) (hj u hu t ht) (abs_nonneg _) hc.le).trans_eq
      (mul_div_cancel₀ _ hc.ne')
  | congr _ e x =>
    intro ε he
    filter_upwards [a.within,x ε he] with i hi hj u hu t ht
    rw [← e (show a.args i u t ∈ domain c.W from ⟨hi.1,hi.2 u,trivial⟩)]
    exact hj u hu t ht

theorem average_small {F : ArrayField c.b ι} (p : ∀ k, a.tiny.Jets n
    (fun y => F.val k y.1 y.2)) {f : Args → ℝ} (h : F.Pull c.W n f) :
    a.Van (fun y => averaged f y.1 y.2) := by
  apply small_of_event
  intro ε he
  filter_upwards [a.within,a.lifted p h ε he] with i hi hj u hu
  let g := fun t => a.scale i * f (a.args i u t)
  have s : Continuous g := continuous_const.mul (h.cont_time c.hw hi.1 (hi.2 u))
  change |a.scale i * ∫ t in (0:ℝ)..1, f (a.args i u t)| ≤ ε
  rw [← intervalIntegral.integral_const_mul]
  have b := intervalIntegral.abs_integral_le_integral_abs (f := g) (μ := MeasureTheory.volume)
    (show (0:ℝ) ≤ 1 from zero_le_one)
  have k := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (s.abs.intervalIntegrable _ _) (intervalIntegrable_const (c := ε)) (hj u hu)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at k
  exact b.trans k


theorem transmit {F : ArrayField c.b ι} (p : ∀ k, a.tiny.Jets n
    (fun y => F.val k y.1 y.2)) {f : Args → ℝ} (h : F.Pull c.W 0 f)
    {g : Field} (s : c.Sm g) (e : ∀ z ∈ c.W, EqOn (fun x => g (z,x)) (averaged f z) c.W) :
    a.tiny.Jets n g := by
  refine ⟨s,fun l hl => ?_⟩
  obtain ⟨d,k,b⟩ := h.rows c.hw l
  rw [zero_add] at k
  have u := a.average_small p (k.higher hl)
  have eq (z) (hz : z ∈ c.W) (l : List (Fin 3)) :
      EqOn (pds l (fun x => g (z,x))) (pds l (averaged f z)) c.W := by
    induction l with
    | nil => exact e z hz
    | cons j l ih => exact fun _ hx => pd_congr c.hw.open_fit ih j hx
  apply Small.congr u
  apply whole_period.mpr
  filter_upwards [whole_period.mp a.track.mem,a.within] with i hi w t ht
  have z := (b _ w.1 (w.2 t)).symm.trans (eq _ w.1 l (w.2 t)).symm
  exact congrArg (a.scale i * ·) (z.trans (c.frozen_carts s l (hi t ht)).symm)

end
end QS.CoreZero.Cylinder.Patch.Travel
