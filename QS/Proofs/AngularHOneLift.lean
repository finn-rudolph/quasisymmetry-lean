module

public import QS.Proofs.AngularHOneNormal
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Extract the signed radial and angular errors, including the terms in
ℓY that are invisible when restricting to ℓ=0. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Cert RowLift PressurePlace AngularHOne Symbols

noncomputable section

namespace Signed

def profileH (d : ℕ → ℂ) (j n : ℂ) : Profile :=
  ⟨Form.value d Symbols.profile,j*n,j*d 35,(d 35)^2-j*(3*d 26)⟩

namespace Regular

variable {w : Polar} {u : Signed w} (f : u.Regular) (d : ℕ → ℂ)

theorem lowPart {r : CPoly} {b : Form} {n : ℕ} {L : List ℕ}
    (ho : High.ok r b L n = true) (h : Bands.ok n (High.low r b) = true)
    (hs : ∀ i ∈ L, LowRow.slots u.horizon w.c (w.input d) i)
    (hr : eval (w.input d) r = 0)
    {e : Germ} (he : w.c^(n+3)*Form.value (w.input d) b = (1+w.v^2)*e) :
    ∃ a : u.horizon, e = -w.ell*w.Y*(f.upper d n (High.low r b)).val-w.c*w.Y*a.val := by
  simp only [High.ok,Bool.and_eq_true] at ho
  have hk := LowRow.regular (A := u.horizon) (c := w.c)
    u.c₀.property ho.1.1.1.2 ho.1.1.2 hs
  obtain ⟨v,hv⟩ := f.one_more d h
  let x := w.input d
  have eq : eval x (High.low r b) = -Form.value x b-w.k^2*eval x (High.lowK r b) := by
    rw [High.low,eval_addP,eval_addP,eval_negP,eval_negP,eval_mulP _ _ _ ho.1.1.1.1.2,
      Form.sound _ _ ho.1.1.1.1.1,Form.sound High.k₂ _ (by decide +kernel),hr]
    change 0 + -Form.value x b + -(w.k*w.k*_) = _
    rw [zero_add,← pow_two,sub_eq_add_neg]
  have hu : 1+w.v^2 ≠ 0 := by
    intro hz
    have hh := w.rq u.hp
    rw [hz,mul_zero,mul_zero] at hh
    exact zero_ne_one hh
  have hk' : w.c^2*w.k^2 = w.Y*(1+w.v^2) := w.coefficient u.hp
  have hc : w.ell*(w.Y*(1+w.v^2)) = w.c^2 := by
    rw [← hk',Polar.ell]
    have hn := w.hk.ne_zero
    field_simp
  have hl : e = w.c * -(w.Y*(w.c^n*eval x (High.lowK r b))) +
      w.ell * -(w.Y*(w.c^(n+1)*eval x (High.low r b))) := by
    apply mul_left_cancel₀ hu
    rw [eq]
    linear_combination -he - w.c^(n+1)*eval x (High.lowK r b)*hk' -
      w.c^(n+1)*(Form.value x b+w.k^2*eval x (High.lowK r b))*hc
  refine ⟨⟨_,hk⟩+u.ℓ*v,?_⟩
  change _ = _ - w.c*w.Y*(w.c^n*eval x (High.lowK r b) + w.ell*v.val)
  rw [hl,hv]
  ring

theorem qCompare (n : ℂ) (h : eval (w.input d) jet_Q2_0 = 0) :
    u.frame.Compare (u.frame.radial f.δ (profileH d u.j n))
      (Bands.ca u.frame u.signI f.num) (-(f.upper d 1 Bands.q)) := by
  obtain ⟨a,ha⟩ := f.lowPart d High.q_ok Bands.q_ok (u.q_low f.n d) h (w.q_high u.hp d)
  refine ⟨0,-a,Subtype.ext ?_⟩
  change 8*w.D w.a + (qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ (u.d₀ d)).val =
    w.c*(4*w.ell*w.n*(u.J*u.b+3*(-u.J*u.t)))+w.ell*w.Y*(-(f.upper d 1 Bands.q).val) +
    w.c*w.c*0 + w.c*w.Y*(-a.val)
  rw [u.q_form,ha,u.b_sign,u.v_sign,Bands.q]
  ring

theorem shape_val : (Bands.shape u.frame f.δ).val = w.shapeVal := by
  change 8*(w.D w.a+u.rate₀.val*w.a+2*w.a^2)-16*w.a-4*w.x*(w.a+1) = _
  rw [w.da u.hp,← L_val u,Polar.shapeVal,sub_add_cancel]

theorem cs_val : (Bands.cs u.frame f.δ u.signI f.num (data (u := u) d)).val =
    -u.J*(w.iVal+w.pVal d) := by
  change -u.J*(w.ell*w.n*(92*(w.a^2+(u.J*u.b)^2)+116*f.H.val+84*u.rate₀.val-568*w.a+
    764*w.x*w.a+(312-264*(-u.J*u.t)^2+648*w.x^2-676*w.x))+
    ((6*w.input d 35+w.input d 3*(6*w.input d 27+3*w.input d 37))*(Bands.shape u.frame f.δ).val-
    w.input d 35*(192*w.a*w.x+120*w.x^2))) = _
  rw [f.H_val,f.shape_val,← L_val u,← u.v_sign,← u.b_sign]
  rfl

theorem sCompare (n : ℂ) (h : eval (w.input d) Symbols.angularRow = 0) :
    u.frame.Compare (u.frame.angular f.δ (profileH d u.j n))
      (Bands.cs u.frame f.δ u.signI f.num (data (u := u) d))
      (-u.signI*f.upper d 2 Bands.spin) := by
  obtain ⟨a,ha⟩ := f.lowPart d High.c_ok Bands.spin_ok (f.low d) h (w.spin_high u.hp d)
  refine ⟨0,-u.signI*a,Subtype.ext ?_⟩
  change 24*w.D u.s + (sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (u.d₀ d) (f.δ u.a₀)).val =
    w.c*(Bands.cs u.frame f.δ u.signI f.num (data (u := u) d)).val +
    w.ell*w.Y*(-u.J*(f.upper d 2 Bands.spin).val)+w.c*w.c*0+w.c*w.Y*(-u.J*a.val)
  rw [u.s_form d (a' := f.δ u.a₀) rfl,ha,f.cs_val,Bands.spin]
  ring

end Regular
end Signed
end
end QS.ParticularAlg.Fast.Branch
