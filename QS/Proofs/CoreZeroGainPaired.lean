module

public import QS.Proofs.CoreZeroGainReadout
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Complex form of the harmonic symbol. Only the coefficient 2c is
inverted. It has a smooth inverse on the curved patch. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def asComplex (a : Sig) : CSig := fun x => (a x : ℂ)

theorem asComplex_size (a) : asComplex a =Θ[sweep] a :=
  IsTheta.of_norm_eventuallyEq_norm (Eventually.of_forall fun _ => Complex.norm_real _)

theorem invert_column {p x y : CSig} {a : Sig} (h : p =Θ[sweep] (1:Sig))
    (k : (p*x-y) =O[sweep] a) :
    (x-p⁻¹*y) =O[sweep] a := by
  have t : p⁻¹ =Θ[sweep] (1:Sig) := by
    have t : p⁻¹ =Θ[sweep] ((1:Sig)⁻¹) := h.inv
    rwa [inv_one] at t
  have b : (p⁻¹*(p*x-y)) =O[sweep] ((1:Sig)*a) := t.1.mul k
  rw [one_mul] at b
  refine b.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [h.eq_zero_iff] with i hi
  have e : p i ≠ 0 := fun a => one_ne_zero (hi.mp a)
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,mul_sub,inv_mul_cancel_left₀ e]

theorem paired {P D u w : CSig} {A : Sig}
    (p : P =Θ[sweep] (1:Sig)) (d : D =Θ[sweep] (1:Sig))
    (k : (D*u-P*w) =O[sweep] A) :
    ∃ L : CSig, L =Θ[sweep] (1:Sig) ∧ (L*u-w) =O[sweep] A := by
  have t : P⁻¹ =Θ[sweep] (1:Sig) := by
    have t : P⁻¹ =Θ[sweep] ((1:Sig)⁻¹) := p.inv
    rwa [inv_one] at t
  have m := prodC t d
  rw [one_mul] at m
  refine ⟨_,m,?_⟩
  have s : (P*w - D*u) =O[sweep] A := by rw [← neg_sub]; exact k.neg_left
  rw [← neg_sub,mul_assoc]
  exact (invert_column p s).neg_left

namespace Run

variable (r : Run) {j m : ℕ}

theorem twoC : (2*r.C) =Θ[sweep] (1:Sig) := by
  have b : (2:Sig) =Θ[sweep] (1:Sig) := by
    refine ⟨IsBigO.of_bound 2 (Eventually.of_forall fun _ => ?_), smaller fun _ => ?_⟩
    · change ‖(2:ℝ)‖ ≤ 2*‖(1:ℝ)‖
      norm_num
    · change |(1:ℝ)| ≤ 2
      norm_num
  have k : (2*r.C) =Θ[sweep] ((1:Sig)*1) := b.mul r.force_unit
  rwa [one_mul] at k

def combo (j : ℕ) (a b : Sig) :=
  pack a (-b)*r.input j - asComplex (2*r.C)*(r.localShear*r.output j)

theorem combo_re (a b : Sig) : re (r.combo j a b) =
    a*r.u' j 2+b*r.u' j 3 - 2*r.C*r.strain (r.v' j) 2 := by
  funext v
  rw [combo,r.shear_pack]
  simp [re,input,output,asComplex,pack,strain,u',v']

theorem combo_im (a b : Sig) : im (r.combo j a b) =
    b*Δ (r.u' j) 2 - 2*r.C*r.ai*Δ (r.v' j) 2 -
      (a*r.u' j 3+b*r.u' j 4 - 2*r.C*r.strain (r.v' j) 3) := by
  funext v
  rw [combo,r.shear_pack]
  simp [im,input,output,asComplex,pack,strain,Δ,u',v']
  ring

variable {r} {a b q : Sig}

theorem Symbol.response (s : r.Symbol j a b q) (h : r.Harmonic j)
    (t : r.Tested j) : r.Response j := by
  have e : 2+2 ≤ j := by have := t.high; omega
  have k : r.combo j a b =Θ[sweep] sizeC (r.combo j a b) :=
    IsTheta.of_norm_eventuallyEq (EventuallyEq.refl _ _)
  refine ⟨paired ((asComplex_size _).trans r.twoC) s.diag (k.1.trans (complex_cost ?_ ?_)),
    t.high_row⟩
  · rw [r.combo_re]
    exact s.pair h t (by decide : 2 ≤ 2) (by decide)
  rw [r.combo_im]
  have u := times (h.pressure 2 e) s.boundB
  have v := times (h.zeroV (by decide : 1 ≤ 2) e) (times r.boundedAi r.twoC.1)
  exact (u.sub v).sub (s.pair h t (by decide : 2 ≤ 3) (by decide))

end Run

end
end QS.CoreZero.Orbit
