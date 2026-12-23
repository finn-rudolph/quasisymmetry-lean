module

public import QS.Proofs.AngularHOneLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Extract the signed M comparison on the horizon, retaining the
regular pole value without making any assumption on its multiplier. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Regular

open Cert RowLift PressurePlace AngularHOne Symbols MTest

noncomputable section

variable {w : Polar} {u : Signed w} (f : u.Regular) (d : ℕ → ℂ)

theorem valFormula (a : ℕ → u.horizon) (e : Formula) :
    (e.val a).val = e.val (fun i => (a i).val) := by
  induction e with
  | c z => exact map_intCast u.horizon.val z
  | x i => rfl
  | add b c hb hc => rw [Formula.val,Formula.val,Subalgebra.coe_add,hb,hc]
  | mul b c hb hc => rw [Formula.val,Formula.val,Subalgebra.coe_mul,hb,hc]

theorem cm_val :
    (Bands.cm u.frame f.δ u.signI f.num (data (u := u) d)).val =
      Formula.val (w.params d) fifth := by
  rw [Bands.cm,valFormula]
  let a := Bands.args u.frame f.δ u.signI f.num (data (u := u) d)
  have he : (a 1).val = w.params d 1 * w.params d 1 := pow_two _
  have hn : (a 2).val = w.params d 2 := rfl
  have hx : (a 4).val = w.params d 4 := rfl
  have hA : (a 5).val = w.params d 5 := rfl
  have hB : (a 6).val = w.params d 6 := u.b_sign.symm
  have hH : (a 7).val = w.params d 7 := f.H_val
  have hN : (a 8).val = w.params d 8 := u.n_sign.symm
  have hT : (a 12).val = w.params d 12 := u.v_sign.symm
  change Formula.val (fun i => (a i).val) (fiveExpr (.x 1)) = _
  have h3 : (a 3).val = w.params d 3 := rfl
  have h27 : (a 27).val = w.params d 27 := rfl
  have h35 : (a 35).val = w.params d 35 := rfl
  have h37 : (a 37).val = w.params d 37 := rfl
  simp only [fifth,fiveExpr,MTest.sc,MTest.sq,Formula.val,he,hn,hx,hA,hB,hH,hN,hT,h3,h27,h35,h37]

theorem rawMag (h : eval (w.input d) Rows.Mrow = 0) :
    ∃ b : u.horizon, w.W d = -f.remainder.val -
      w.c*Formula.val (w.params d) fifth -
      w.ell*w.Y*(w.c^4*eval (w.input d) MTest.inv) -
      w.x*w.Y*(w.c^3*eval (w.input d) MTest.tilt) - w.c*w.Y*b.val := by
  let t := w.c^3*(eval (w.input d) MTest.tail+eval (w.input d) both)
  have ht : t ∈ u.horizon := by
    unfold t
    rw [mul_add]
    exact add_mem (f.low_mem d tail_ok) (f.low_mem d both_ok)
  refine ⟨⟨_,ht⟩,?_⟩
  rw [remainder,Subalgebra.coe_add,Subalgebra.coe_mul,f.six_val d,← f.four_val d]
  have eq := MTest.split h
  change _ + w.k⁻¹^2*_ + w.k⁻¹^2*_ + w.X*_ + _ = 0 at eq
  have hi : w.k⁻¹^2*eval (w.input d) invRaw =
      w.k⁻¹^2*eval (w.input d) MTest.inv+eval (w.input d) both := by
    rw [inv_eq,mul_add,← mul_assoc _ ((w.input d 0)^2),← mul_pow]
    change _ + (w.k⁻¹*w.k)^2*_ = _
    rw [inv_mul_cancel₀ w.hk.ne_zero,one_pow,one_mul]
  rw [hi] at eq
  have hX : w.x - w.c*w.X = 0 := by unfold Polar.x; ring
  rw [show u.y₀.val = w.Y from rfl]
  dsimp only [t,Polar.ell]
  linear_combination w.Y*w.c^4*eq - w.W_head d - w.W_bands u.hp d +
    w.Y*w.c^3*eval (w.input d) MTest.tilt*hX

theorem frame_rem : u.frame.rem f.δ = f.remainder := by
  rw [AngularHOne.Frame.rem,show u.frame.H f.δ = f.H from rfl,show u.frame.N = N u from rfl,
    show u.frame.R f.δ = f.R from rfl,show u.frame.O f.δ = f.O from rfl]
  rfl

theorem magCompare (h : eval (w.input d) Rows.Mrow = 0) {W : u.horizon}
    (hw : W.val = w.W d) :
    u.frame.Compare (-(W+u.frame.rem f.δ+u.y₀*(u.x₀*f.upper d 2 MTest.tilt)))
      (Bands.cm u.frame f.δ u.signI f.num (data (u := u) d)) (f.upper d 3 MTest.inv) := by
  obtain ⟨b,hb⟩ := f.rawMag d h
  obtain ⟨m,hm⟩ := f.one_more d Bands.inv_ok
  obtain ⟨a,ha⟩ := f.one_more d Bands.tilt_ok
  rw [f.frame_rem]
  refine ⟨0,u.ℓ*m+u.x₀*a+b,Subtype.ext ?_⟩
  simp only [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_neg,Subalgebra.coe_zero]
  rw [show u.frame.c.val = w.c from rfl,show u.frame.l.val = w.ell from rfl,
    show u.frame.y.val = w.Y from rfl,show u.x₀.val = w.x from rfl,
    show u.y₀.val = w.Y from rfl,show u.ℓ.val = w.ell from rfl]
  change w.c^4*_ = _ at hm
  change w.c^3*_ = _ at ha
  rw [hw,hb,f.cm_val,hm,ha]
  ring

theorem pole (h : eval (w.input d) Rows.Mrow = 0) :
    ∃ W v : u.horizon, W.val = w.W d ∧
      f.δ W = (4-2*u.a₀-4*u.rate₀-u.x₀)*W + u.c₀*u.y₀*v := by
  obtain ⟨i,j,k,hh⟩ := f.W_eq d h
  let W := -f.remainder+u.c₀*i+u.ℓ*j+u.x₀*u.y₀*k
  have hk : w.kick ∈ u.horizon := add_mem
    (mul_mem (mul_mem (mul_mem u.y₀.property u.hU) (pow_mem f.n 2))
      (sub_mem (one_mem _) (pow_mem u.ℓ.property 2)))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) f.n) u.c₀.property) u.hv)
  have hc : w.coeffW d ∈ u.horizon := by rw [w.coeff_const]; exact u.horizon.algebraMap_mem _
  have hl : 3*w.coeffW d*w.x^2*w.kick ∈ u.horizon :=
    mul_mem (mul_mem (mul_mem (ofNat_mem _ 3) hc) (pow_mem u.x₀.property 2)) hk
  refine ⟨W,⟨_,hl⟩,hh.symm,Subtype.ext ?_⟩
  change w.D W.val = (4-2*w.a-4*u.rate₀.val-w.x)*W.val+w.c*w.Y*(3*w.coeffW d*w.x^2*w.kick)
  change w.W d = W.val at hh
  rw [← hh,← L_val u,w.DW u.hp]
  ring

end
end QS.ParticularAlg.Fast.Branch.Signed.Regular
