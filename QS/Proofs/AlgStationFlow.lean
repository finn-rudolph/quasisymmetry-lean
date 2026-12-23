module

public import QS.Proofs.AlgFastBranchRestrict
public import QS.Proofs.AlgFastBranchFaces
import QS.Lib.CertSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Stationary directions over generic curvature in `ParticularAlgebraicity`.
Keep the factor Y = k²/G in both low parts of the polar equations.
It vanishes at the pole even though ℓ = 1/k² is a unit. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Station

open Signed Cert RowLift Symbols

noncomputable section

variable {w : Polar} {u : Signed w}

/-- Strengthen High.reduce before discarding the common factor Y. -/
theorem low_factor (u : Signed w) {r : CPoly} {h : Form} {d : ℕ → ℂ}
    {n : ℕ} {L : List ℕ} (ho : High.ok r h L n = true)
    (hs : ∀ i ∈ L, LowRow.slots u.horizon w.c (w.input d) i)
    (hr : Cert.eval (w.input d) r = 0)
    {e : Germ} (he : w.c^(n+3) * Form.value (w.input d) h = (1+w.v^2)*e) :
    ∃ a : u.horizon, e = w.Y*a.val := by
  simp only [High.ok,Bool.and_eq_true] at ho
  have hk := LowRow.regular u.c₀.property ho.1.1.1.2 ho.1.1.2 hs
  have hl := LowRow.regular u.c₀.property ho.1.2 ho.2 hs
  let x := w.input d
  have eq : Cert.eval x (High.low r h) =
      -Form.value x h-w.k^2*Cert.eval x (High.lowK r h) := by
    rw [High.low,eval_addP,eval_addP,eval_negP,eval_negP,eval_mulP _ _ _ ho.1.1.1.1.2,
      Form.sound _ _ ho.1.1.1.1.1,Form.sound High.k₂ _ (by decide +kernel),hr]
    change 0 + -Form.value x h + -(w.k*w.k*_) = _
    rw [zero_add,← pow_two,sub_eq_add_neg]
  refine ⟨-(u.c₀ * ⟨_,hk⟩ + u.ℓ * ⟨_,hl⟩),?_⟩
  have hu : 1+w.v^2 ≠ 0 := by
    intro hz
    have hh := w.rq u.hp
    rw [hz,mul_zero,mul_zero] at hh
    exact zero_ne_one hh
  have hc : w.ell * (w.Y*(1+w.v^2)) = w.c^2 := by
    change w.ell * w.coef = _
    rw [← w.coefficient u.hp,Polar.ell]
    have hn := w.hk.ne_zero
    field_simp
  have hv : w.c^2*w.k^2 = w.Y*(1+w.v^2) := w.coefficient u.hp
  apply mul_left_cancel₀ hu
  change _ = _ * (w.Y * -(w.c*(w.c^n*Cert.eval x (High.lowK r h)) +
    w.ell*(w.c^(n+1)*Cert.eval x (High.low r h))))
  rw [eq]
  linear_combination -he - w.c^(n+1)*Cert.eval x (High.lowK r h)*hv -
    w.c^(n+1)*(Form.value x h+w.k^2*Cert.eval x (High.lowK r h))*hc

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}

/-- The two polar accelerations modulo (c,Y), keeping ℓ arbitrary. -/
theorem equations (f : u.Regular) (z : ℕ → ℂ)
    (hq : Cert.eval (w.input z) jet_Q2_0 = 0) (hc : Cert.eval (w.input z) angularRow = 0) :
    ∃ D i j k l : u.horizon,
      8*f.δ u.a₀ + qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ D = u.c₀*i+u.y₀*j ∧
      24*f.δ u.s₀ + sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ D (f.δ u.a₀) = u.c₀*k+u.y₀*l := by
  have he := u.e_regular (a' := f.δ u.a₀) rfl
  obtain ⟨j,hj⟩ := low_factor u High.q_ok (u.q_low f.n z) hq (w.q_high u.hp z)
  obtain ⟨l,hl⟩ := low_factor u High.c_ok (u.c_low f.n z he) hc (w.spin_high u.hp z)
  let i : u.horizon := ⟨4*w.ell*w.n*(w.B+3*w.v),mul_mem
    (mul_mem (mul_mem (ofNat_mem _ _) u.ℓ.property) f.n)
    (add_mem u.hB (mul_mem (ofNat_mem _ _) u.hv))⟩
  let k : u.horizon := ⟨w.iVal+w.pVal z,u.tail_regular f.n z he⟩
  let g : u.horizon := algebraMap ℂ _ u.j
  refine ⟨u.d₀ z,i,j,-g*k,g*l,Subtype.ext ?_,Subtype.ext ?_⟩
  · change 8*w.D w.a + (qForm u.x₀ u.t₀ u.a₀ u.b₀ u.y₀ (u.d₀ z)).val =
      w.c*(4*w.ell*w.n*(w.B+3*w.v))+w.Y*j.val
    rw [u.q_form z,hj,add_comm]
  change 24*w.D u.s +
    (sForm u.x₀ u.t₀ u.a₀ u.b₀ u.s₀ u.y₀ (u.d₀ z) (f.δ u.a₀)).val =
    w.c*(-u.J*(w.iVal+w.pVal z))+w.Y*(u.J*l.val)
  rw [u.s_form z (a' := f.δ u.a₀) rfl,hl]
  ring

/-- Numerical conditions independent of the choice of sign. Here z is T/p.
They include exactly the equations needed for the normalized velocities. -/
structure Rates (x a z : ℂ) : Prop where
  dx : x^2-a*x = 0
  da : 24*a^2-16*a-4*x*(a+1) = 0
  spin : x*z = 0

section Reduction

variable {A : Type} [CommRing A] [Algebra ℂ A] {x a z : ℂ}

/-- The stationary variables have specified images, but the inverse
curvature need not have constant image, nor have zero velocity. -/
structure Values (u : Signed w) (π : u.horizon →ₐ[ℂ] A) (x a z : ℂ) : Prop where
  hx : π u.x₀ = algebraMap ℂ A x
  ht : π u.t₀ = algebraMap ℂ A (u.j*z)
  ha : π u.a₀ = algebraMap ℂ A a
  hb : π u.b₀ = 0
  hs : π u.s₀ = 0
  hy : π u.y₀ = 0
  hc : π u.c₀ = 0

private theorem cancel_num (n : ℕ) (hn : (n:ℂ) ≠ 0) {b : A} (h : (n:A)*b = 0) :
    b = 0 := by
  have he := congrArg (fun y => algebraMap ℂ A (n:ℂ)⁻¹ * y) h
  rwa [← mul_assoc,← map_natCast (algebraMap ℂ A) n,← map_mul,
    inv_mul_cancel₀ hn,map_one,one_mul,mul_zero] at he

theorem velocities {u : Signed (polar h)} (f : u.Regular) {π : u.horizon →ₐ[ℂ] A}
    (b : Values u π x a z) (r : Rates x a z) :
    π (f.δ u.x₀) = 0 ∧ π (f.δ u.a₀) = 0 ∧ π (f.δ u.s₀) = 0 := by
  have hx : (π u.x₀)^2 - π u.a₀ * π u.x₀ = 0 := by
    rw [b.hx,b.ha,← map_pow,← map_mul,← map_sub,r.dx,map_zero]
  have ha : 24*(π u.a₀)^2-16*π u.a₀-4*π u.x₀*(π u.a₀+1) = 0 := by
    simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,map_zero,b.hx,b.ha]
      using congrArg (algebraMap ℂ A) r.da
  have hp : π u.x₀ * π u.t₀ = 0 := by
    rw [b.hx,b.ht,← map_mul,mul_left_comm,r.spin,mul_zero,map_zero]
  refine ⟨?_,?_⟩
  · simp only [f.dx,xRate,rate₀,sub_image,neg_image,map_add,map_mul,map_pow,b.hc,b.hb]
    linear_combination hx
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  obtain ⟨D,i,j,k,l,H,G⟩ := equations f (constants d s) hq hc
  have q := congrArg π H
  have t := congrArg π G
  have hda : π (f.δ u.a₀) = 0 := by
    simp only [qForm,map_add,sub_image,map_mul,map_pow,map_ofNat,map_one,b.hc,b.hy,b.hb,
      zero_mul,add_zero,sub_zero] at q
    apply cancel_num 8 (by norm_num)
    push_cast
    linear_combination q-ha
  refine ⟨hda,?_⟩
  simp only [sForm,map_add,sub_image,map_mul,map_pow,map_ofNat,map_one,b.hc,b.hy,b.hb,b.hs,
    hda,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at t
  apply cancel_num 24 (by norm_num)
  push_cast
  linear_combination t - 12*π u.t₀*ha + (156*π u.a₀+60*π u.x₀)*hp

end Reduction

end

end QS.ParticularAlg.Fast.Branch.Station
