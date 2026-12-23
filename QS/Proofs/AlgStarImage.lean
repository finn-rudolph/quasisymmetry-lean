module

public import QS.Proofs.AlgStarPole
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The pole term and the full signed third row in the horizon.
The coefficient of X in the remainder is retained through weight
three before specialization to the stable section. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open Cert PressurePlace

noncomputable section

variable {w : Polar} {u : Signed w} (f : u.Regular) (v : ℕ → ℂ)

theorem mixed_remainder (hn : w.n*algebraMap ℂ Germ (v 3) = 1) (ha : v 19 = 0)
    (h : Cert.eval (w.input v) Rows.Mrow = 0)
    (W : u.horizon) (hW : W.val = w.W v) :
    ∃ i j : u.horizon,
      4*W+4*f.remainder+u.x₀*u.y₀*product f v = u.c₀*i+u.ℓ*j := by
  let t := w.c^3*(Cert.eval (w.input v) MTest.tail+Cert.eval (w.input v) MTest.both)
  let e := w.c^4*Cert.eval (w.input v) MTest.inv
  let x := w.c^2*Cert.eval (w.input v) rest
  have ht : t ∈ u.horizon := by
    unfold t
    rw [mul_add]
    exact add_mem (f.low_mem v MTest.tail_ok) (f.low_mem v MTest.both_ok)
  have he : e ∈ u.horizon := f.low_mem v MTest.inv_ok
  have hx : x ∈ u.horizon := f.low_mem v low_ok
  let V := Formula.val (w.params v) MTest.fifth
  let i : u.horizon := -4*(⟨V,f.fifth_mem v⟩+u.y₀*⟨t,ht⟩+u.x₀*u.y₀*⟨x,hx⟩)
  let j : u.horizon := -4*u.y₀*⟨e,he⟩
  refine ⟨i,j,Subtype.ext ?_⟩
  change 4*W.val+4*((six u.x₀ u.t₀ u.a₀ u.b₀ f.H (Regular.N u) f.R f.O).val+
    w.Y*(four u.t₀ u.a₀ u.b₀ u.y₀ f.H).val)+w.x*w.Y*(product f v).val =
    w.c*(-4*(V+w.Y*t+w.x*w.Y*x))+w.ell*(-4*w.Y*e)
  rw [hW,f.six_val v,← f.four_val v,← product_val f v hn ha]
  have eq := MTest.split h
  change _ + w.k⁻¹^2*_ + w.k⁻¹^2*_ + w.X*_ + _ = 0 at eq
  have hi : w.k⁻¹^2*Cert.eval (w.input v) MTest.invRaw =
      w.k⁻¹^2*Cert.eval (w.input v) MTest.inv+Cert.eval (w.input v) MTest.both := by
    rw [MTest.inv_eq,mul_add,← mul_assoc _ ((w.input v 0)^2),← mul_pow]
    change _ + (w.k⁻¹*w.k)^2*_ = _
    rw [inv_mul_cancel₀ w.hk.ne_zero,one_pow,one_mul]
  rw [hi] at eq
  dsimp only [V,t,e,x,Polar.ell,rest]
  rw [eval_addP,eval_negP]
  have hx' : w.x - w.c*w.X = 0 := by unfold Polar.x; ring
  linear_combination 4*w.Y*w.c^4*eq - 4*w.W_head v - 4*w.W_bands u.hp v +
    4*w.Y*w.c^3*Cert.eval (w.input v) MTest.tilt*hx'

theorem cW (W : u.horizon) (hW : W.val = w.W v) :
    u.c₀*W = algebraMap ℂ _ (Symbols.Form.value v MTest.sigma) *
      u.x₀^3*u.y₀^2*(1-u.t₀^2) := by
  apply Subtype.ext
  change w.c*W.val = algebraMap ℂ Germ _ * w.x^3*w.Y^2*(1-u.t^2)
  rw [hW,Polar.W,← w.coeff_const]
  have hh : w.c^2*w.k^2 = w.Y*(1-u.t^2) := by
    rw [w.coefficient u.hp,Polar.coef,t,mul_pow,u.sign]
    ring
  linear_combination w.coeffW v*w.x^3*w.Y*hh

theorem pole_exists (h : Cert.eval (w.input v) Rows.Mrow = 0) :
    ∃ W l : u.horizon, W.val = w.W v ∧
      f.δ W = (4-2*u.a₀-4*u.rate₀-u.x₀)*W+u.c₀*l := by
  obtain ⟨i,j,k,hh⟩ := f.W_eq v h
  let W := -f.remainder + u.c₀*i + u.ℓ*j + u.x₀*u.y₀*k
  change w.W v = W.val at hh
  have hn := f.n
  have hk : w.kick ∈ u.horizon := add_mem
    (mul_mem (mul_mem (mul_mem u.y₀.property u.hU) (pow_mem hn 2))
      (sub_mem (one_mem _) (pow_mem u.ℓ.property 2)))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) hn) u.c₀.property) u.hv)
  have hc : w.coeffW v ∈ u.horizon := by rw [w.coeff_const]; exact u.horizon.algebraMap_mem _
  have hl : 3*w.coeffW v*w.x^2*w.Y*w.kick ∈ u.horizon :=
    mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 3) hc) (pow_mem u.x₀.property 2))
      u.y₀.property) hk
  refine ⟨W,⟨_,hl⟩,hh.symm,Subtype.ext ?_⟩
  change w.D W.val = (4-2*w.a-4*u.rate₀.val-w.x)*W.val+w.c*_
  rw [← hh,← Regular.L_val]
  exact w.DW u.hp v

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
