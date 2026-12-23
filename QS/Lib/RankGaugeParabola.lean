module

public import QS.Lib.RankGaugeMinimum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The sharp fourth-order condition in the binormal kernel orientation. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Topology
open scoped ContDiff

noncomputable section

theorem times_id {f : ℝ → ℝ} (hf : Smooth f) (n : ℕ) :
    iteratedDeriv (n+1) (fun t => t * f t) 0 = (n+1 : ℝ) * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_one]
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul hf.diff.hasDerivAt).deriv
  | succ n ih =>
    have hd : Smooth (deriv f) :=
      Filter.Eventually.mono hf fun _ hz => hz.derivWithin (by simp)
    have he : deriv (fun t => t * f t) =ᶠ[𝓝 0] fun t => f t + t * deriv f t := by
      filter_upwards [hf] with t h
      simpa only [one_mul] using! ((hasDerivAt_id' t).mul
        (h.differentiableAt (by simp)).hasDerivAt).deriv
    rw [iteratedDeriv_succ' (n := n+1), he.iteratedDeriv_eq (n+1),
      iteratedDeriv_fun_add (n := n+1) (g := fun x => x * deriv f x) (hf.zero.of_le (by simp))
        ((contDiffAt_id.mul hd.zero).of_le (by simp)), ih hd, ← iteratedDeriv_succ']
    push_cast
    ring

def parabola (c t : ℝ) : Plane := (c/2 * t^2, t)

theorem parabola_zero (c : ℝ) : parabola c 0 = 0 := by simp [parabola]

theorem parabola_smooth (c : ℝ) : Smooth (parabola c) :=
  Eventually.of_forall fun _ => by unfold parabola; fun_prop

variable {f : Plane → ℝ}

theorem parabola_deriv (h : Smooth f) (c : ℝ) :
    deriv (f ∘ parabola c) =ᶠ[𝓝 0] fun t =>
      c * (t * part X f (parabola c t)) + part Y f (parabola c t) := by
  filter_upwards [((parabola_smooth c).tend (parabola_zero c)).eventually h] with t ht
  have hp : HasDerivAt (parabola c) (c*t,1) t := by
    have he := (((hasDerivAt_id' t).pow 2).const_mul (c/2)).prodMk (hasDerivAt_id' t)
    convert he using 1
    all_goals ext <;> simp [parabola]
    ring
  rw [((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp).deriv, lin]
  simp [part,mul_assoc]

theorem parabola_one (h : Smooth f) (c : ℝ) :
    deriv (f ∘ parabola c) 0 = part Y f 0 := by
  rw [(parabola_deriv h c).eq_of_nhds]
  simp [parabola_zero]

theorem parabola_step (h : Smooth f) (c : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (f ∘ parabola c) 0 =
      c * ((n+1 : ℝ) * iteratedDeriv n (part X f ∘ parabola c) 0) +
      iteratedDeriv (n+1) (part Y f ∘ parabola c) 0 := by
  have hx := (h.dp X).comp (parabola_smooth c) (parabola_zero c)
  have hy := (h.dp Y).comp (parabola_smooth c) (parabola_zero c)
  rw [iteratedDeriv_succ' (n := n+1), (parabola_deriv h c).iteratedDeriv_eq (n+1)]
  change iteratedDeriv (n+1) (fun t => c * (t * (part X f ∘ parabola c) t) +
    (part Y f ∘ parabola c) t) 0 = _
  rw [iteratedDeriv_fun_add (n := n+1) (f := fun x => c * (x * (part X f ∘ parabola c) x)) ((contDiffAt_const.mul
    (contDiffAt_id.mul hx.zero)).of_le (by simp)) (hy.zero.of_le (by simp)),
    iteratedDeriv_const_mul_field, times_id hx]

theorem parabola_two (h : Smooth f) (c : ℝ) :
    iteratedDeriv 2 (f ∘ parabola c) 0 =
      c * part X f 0 + part Y (part Y f) 0 := by
  rw [parabola_step h c 0, iteratedDeriv_one, parabola_one (h.dp Y)]
  simp [parabola_zero]

theorem parabola_three (h : Smooth f) (c : ℝ) :
    iteratedDeriv 3 (f ∘ parabola c) 0 =
      3*c * part X (part Y f) 0 + part Y (part Y (part Y f)) 0 := by
  rw [parabola_step h c 1, iteratedDeriv_one, parabola_one (h.dp X),
    parabola_two (h.dp Y), commute h.zero Y X]
  norm_num
  ring

theorem swap_three (h : Smooth f) : part Y (part Y (part X f)) 0 =
    part X (part Y (part Y f)) 0 := by
  have he : part Y (part X f) =ᶠ[𝓝 0] part X (part Y f) :=
    Filter.Eventually.mono h fun _ hz => commute hz Y X
  rw [commute (h.dp Y).zero X Y]
  exact DFunLike.congr_fun he.fderiv_eq Y

theorem parabola_four (h : Smooth f) (c : ℝ) :
    iteratedDeriv 4 (f ∘ parabola c) 0 =
      3*c^2 * part X (part X f) 0 + 6*c * part X (part Y (part Y f)) 0 +
      iteratedDeriv 4 (along Y f) 0 := by
  rw [parabola_step h c 2, parabola_two (h.dp X), parabola_three (h.dp Y), swap_three h,
    along_iter h Y 3, along_iter (h.dp Y) Y 2, along_two ((h.dp Y).dp Y)]
  norm_num
  ring

theorem quartic (h : Smooth f) (hp : ∀ᶠ z in 𝓝 0, 0 ≤ f z)
    (h0 : f 0 = 0) (hc : fderiv ℝ f 0 = 0)
    (hxx : part X (part X f) 0 = 1) (hyy : part Y (part Y f) 0 = 0) :
    (2 * BoozerDisk.jet f 1 2)^2 / 8 ≤ BoozerDisk.jet f 0 4 := by
  let c := -part X (part Y (part Y f)) 0
  have hk := kernel (h.comp (parabola_smooth c) (parabola_zero c))
    (((parabola_smooth c).tend (parabola_zero c)).eventually hp)
    (by simp [parabola_zero, h0]) (by rw [parabola_one h,part,hc]; rfl)
    (by rw [parabola_two h,hyy,part,hc]; simp)
  have hh := hk.2.1
  rw [parabola_four h,hxx] at hh
  rw [jet_xyy h,jet_y]
  unfold c at hh
  norm_num [Nat.factorial]
  linarith

end
end QS.RankDisk.Gauge
