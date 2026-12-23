module

public import QS.Proofs.FlatFrontierJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! The two successive equations at a fixed level. A bounded function cannot have a nonzero
constant derivative on a line. Applied along the straight flow, this handles all pitches in
one argument. -/

public section

namespace QS.FrontierJets

open Set Filter Topology
open scoped ContDiff

variable {f g : Field} {t : ℝ} {v w : ℝ × ℝ}

theorem line_derivative (hf : ∀ u, ContDiffAt ℝ ∞ f (t,u)) (u v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun a : ℝ => f (t,u+a • v)) (D (0,v) f (t,u+s • v)) s := by
  have he : (fun a : ℝ => f (t,u + s • v + (a-s) • v)) = (fun a => f (t,u+a • v)) := by
    funext a
    rw [sub_smul, add_assoc, add_sub_cancel]
  rw [← he]
  exact line_deriv (hf _) v s

theorem affine_line (hf : ∀ u, ContDiffAt ℝ ∞ f (t,u)) {u : ℝ × ℝ} {c : ℝ}
    (hd : ∀ a : ℝ, D (0,v) f (t,u + a • v) = c) (a : ℝ) :
    f (t,u + a • v) = f (t,u) + a * c := by
  have he (s : ℝ) : HasDerivAt (fun z : ℝ => f (t,u + z • v) - z * c) 0 s := by
    have h := (line_derivative hf u v s).sub ((hasDerivAt_id s).mul_const c)
    simpa [hd] using! h
  have h := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) a 0
  simpa using sub_eq_iff_eq_add.mp h

theorem zero_of_bounded (hf : ∀ u, ContDiffAt ℝ ∞ f (t,u))
    (hb : ∃ C : ℝ, ∀ u, f (t,u) ≤ C) {u : ℝ × ℝ} {c : ℝ}
    (hd : ∀ a : ℝ, D (0,v) f (t,u + a • v) = c) : c = 0 := by
  by_contra hn
  obtain ⟨C,hC⟩ := hb
  have he := hC (u + ((C+1-f (t,u))/c) • v)
  rw [affine_line hf hd, div_mul_cancel₀ _ hn] at he
  linarith

theorem D_linear (f : Field) (p : Coord) (v : ℝ × ℝ) :
    D (0,v) f p = v.1 * D (0,1,0) f p + v.2 * D (0,0,1) f p := by
  have he : ((0,v) : Coord) = v.1 • ((0,1,0) : Coord) + v.2 • ((0,0,1) : Coord) := by
    ext <;> simp
  unfold D
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem shear_kills (hf : ∀ u, ContDiffAt ℝ ∞ f (t,u))
    (hg : ∀ u, ContDiffAt ℝ ∞ g (t,u)) (hb : ∃ C : ℝ, ∀ u, g (t,u) ≤ C)
    (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (h1 : ∀ u, D (0,v) f (t,u) = 0)
    (h2 : ∀ u, D (0,v) g (t,u) = c * D (0,w) f (t,u)) :
    ∀ u z, D (0,z) f (t,u) = 0 := by
  intro u z
  have hw (s) : D (0,v) (D (0,w) f) (t,s) = 0 := by
    rw [D_comm (hf s)]
    exact D_zero_of_constant (smooth_D (hf s) _) (fun _ => (h1 _).trans (h1 _).symm)
  have he : c * D (0,w) f (t,u) = 0 := by
    apply zero_of_bounded hg hb (u := u) (v := v)
    intro a
    rw [h2, affine_line (fun p => smooth_D (hf p) (0,w)) (fun b => hw _) a, mul_zero, add_zero]
  have hw0 := (mul_eq_zero.mp he).resolve_left hc
  have hv0 := h1 u
  rw [D_linear _ _ v] at hv0
  rw [D_linear _ _ w] at hw0
  rw [D_linear _ _ z]
  apply mul_left_cancel₀ hdet
  linear_combination (z.1*w.2-z.2*w.1) * hv0 + (z.2*v.1-z.1*v.2) * hw0

end QS.FrontierJets
