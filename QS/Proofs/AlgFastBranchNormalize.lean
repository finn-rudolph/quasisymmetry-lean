module

public import QS.Proofs.AlgFastBranchHigh
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polar substitution in the high terms. Use dot and determinant
pairs before scaling so that the common factor 1+v² is visible. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Polar

open LaurentSeries High Symbols Symbols.Form

noncomputable section

variable (w : Polar) (hp : w.p ≠ 0) (d : ℕ → ℂ)

def mag := 1+w.v^2
def shapeVal := 8*(w.e+2*w.a^2)-16*w.a-4*w.x*(w.a+1)
def profileVal := Form.value (w.input d) Symbols.profile

def qVal := w.shapeVal+w.Y*(2*w.L-6*w.x+w.profileVal d*w.x^2)-
  w.c*4*w.ell*w.n*(w.B+3*w.v)

include hp

theorem dot_scaled :
    w.c^3*Form.value (w.input d) dotF = w.mag*w.a ∧
    w.c^3*Form.value (w.input d) crossF = w.mag*w.B := by
  have he : w.c^3*Form.value (w.input d) dotF =
      (w.c*w.p)*(w.c^2*derivative ℂ w.p)+w.v*(w.c^2*derivative ℂ w.T) := by
    simp only [dotF,Form.value,input,Tilt.initial,Tilt.input,v]
    ring
  have hf : w.c^3*Form.value (w.input d) crossF =
      (w.c*w.p)*(w.c^2*derivative ℂ w.T)-w.v*(w.c^2*derivative ℂ w.p) := by
    simp only [crossF,Form.value,input,Tilt.initial,Tilt.input,v]
    ring
  rw [he,hf,w.cp hp,w.p1 hp,w.t1 hp,M,L,mag]
  constructor <;> ring

theorem norm_scaled : w.c^2*Form.value (w.input d) normF = w.mag := by
  have he : w.c^2*Form.value (w.input d) normF = (w.c*w.p)^2+w.v^2 := by
    simp only [normF,Form.value,Form.sq,input,Tilt.initial,Tilt.input,v]
    ring
  rw [he,w.cp hp,one_pow]; rfl

theorem speed_scaled :
    w.c^4*Form.value (w.input d) speedF = w.mag*(w.a^2+w.B^2) := by
  have he : w.c^4*Form.value (w.input d) speedF =
      (w.c^2*derivative ℂ w.p)^2+(w.c^2*derivative ℂ w.T)^2 := by
    simp only [speedF,Form.value,Form.sq,input,Tilt.initial,Tilt.input]
    ring
  rw [he,w.p1 hp,w.t1 hp,M,L,mag]
  ring

theorem second_scaled :
    w.c^4*Form.value (w.input d) secondF = w.mag*w.H ∧
    w.c^4*Form.value (w.input d) skewF = w.mag*w.N := by
  have he : w.c^4*Form.value (w.input d) secondF =
      (w.c*w.p)*(w.c^3*derivative ℂ (derivative ℂ w.p))+
      w.v*(w.c^3*derivative ℂ (derivative ℂ w.T)) := by
    simp only [secondF,Form.value,input,Tilt.initial,Tilt.input,v]
    ring
  have hf : w.c^4*Form.value (w.input d) skewF =
      (w.c*w.p)*(w.c^3*derivative ℂ (derivative ℂ w.T))-
      w.v*(w.c^3*derivative ℂ (derivative ℂ w.p)) := by
    simp only [skewF,Form.value,input,Tilt.initial,Tilt.input,v]
    ring
  rw [he,hf,w.cp hp,w.p2 hp,w.t2 hp,P,U,mag]
  constructor <;> ring

theorem shape_scaled : w.c^4*Form.value (w.input d) shape = w.mag*w.shapeVal := by
  let z := Form.value (w.input d)
  have he : w.c^4*z shape =
      8*(w.c^4*z speedF+w.c^4*z secondF)-16*(w.c*w.p)*(w.c^3*z dotF)-
      4*w.x*(w.c^3*z dotF+(w.c*w.p)*(w.c^2*z normF)) := by
    simp only [z,shape,Form.value,Form.scale,input,Tilt.initial,Tilt.input,x]
    push_cast
    ring
  unfold z at he
  rw [he,w.speed_scaled hp d,(w.second_scaled hp d).1,w.cp hp,(w.dot_scaled hp d).1,
    w.norm_scaled hp d,H,shapeVal]
  ring

theorem q_high : w.c^4*Form.value (w.input d) q = w.mag*w.qVal d := by
  let z := Form.value (w.input d)
  have he : w.c^4*z q = w.c^4*z shape +
      ((w.c^2*w.k^2)*(2*(w.c^2*derivative ℂ w.p) - 6*(w.c*w.p)*w.x+w.profileVal d*w.x^2) -
      w.c*4*w.ell*w.n*(w.c^3*z crossF+3*w.v*(w.c^2*z normF))) := by
    simp only [z,q,Form.value,Form.scale,Form.sq,input,Tilt.initial,Tilt.input,
      x,v,profileVal,ell]
    push_cast
    ring
  unfold z at he
  rw [he,w.shape_scaled hp d,w.coefficient hp,w.cp hp,w.p1 hp,(w.dot_scaled hp d).2,
    w.norm_scaled hp d,coef,qVal,mag]
  ring

omit hp in
theorem cut (u : Signed w) (hn : w.n ∈ u.horizon)
    (hq : Cert.eval (w.input d) RowLift.jet_Q2_0 = 0) :
    ∃ a ∈ u.horizon, ∃ b ∈ u.horizon, w.qVal d = w.c*a+w.ell*b :=
  High.reduce u q_ok (u.q_low hn d) hq (w.q_high u.hp d)

def kVal := w.Y * (18*w.profileVal d*w.v*w.x^2 + 48*w.v*(1+w.L) + 12*w.M -
  6*w.x*w.M-6*w.U-132*w.v*w.x)

def cVal := -24*w.crossTerm+24*(w.B*w.H-w.a*w.N)+
  96*w.v*(w.e+2*w.a^2)-48*(w.L*w.B+w.N)-
  (192*w.v*w.a+w.x*(120*w.v*w.a+84*w.M)+60*(w.B*w.x^2+w.N*w.x)+w.v*(48*w.x+60*w.x^2))

def iVal := w.ell*w.n * (92*(w.a^2+w.B^2)+116*w.H+84*w.L-568*w.a+
  764*w.x*w.a+(312-264*w.v^2+648*w.x^2-676*w.x))

def pVal := (6*w.input d 35+w.input d 3*(6*w.input d 27+3*w.input d 37))*w.shapeVal-
  w.input d 35*(192*w.a*w.x+120*w.x^2)

def spinVal := w.kVal d + w.cVal + w.c*(w.iVal+w.pVal d)

theorem k_high : w.c^5*Form.value (w.input d) kPart = w.mag*w.kVal d := by
  have he : w.c^5*Form.value (w.input d) kPart =
      (w.c^2*w.k^2)*(18*w.profileVal d*w.v*w.x^2+
        48*w.v*((w.c*w.p)^2+w.c^2*derivative ℂ w.p) +
        (12*(w.c*w.p)*(w.c^2*derivative ℂ w.T)-6*w.x*(w.c^2*derivative ℂ w.T)-
          6*(w.c^3*derivative ℂ (derivative ℂ w.T))-132*(w.c*w.p)*w.v*w.x)) := by
    simp only [kPart,Form.value,Form.scale,Form.sq,input,Tilt.initial,Tilt.input,
      x,v,profileVal]
    push_cast
    ring
  rw [he,w.coefficient hp,w.cp hp,w.p1 hp,w.t1 hp,w.t2 hp,coef,kVal,mag]
  ring

theorem cross_high :
    w.c^5 * (derivative ℂ w.T * derivative ℂ (derivative ℂ w.p) -
      derivative ℂ w.p * derivative ℂ (derivative ℂ w.T)) =
    w.mag*(w.B*w.H-w.a*w.N) := by
  have he : w.M*w.P-w.L*w.U = w.mag*(w.B*w.H-w.a*w.N) := by
    unfold M P L U mag
    ring
  rw [← he,← w.p1 hp,← w.t1 hp,← w.p2 hp,← w.t2 hp]
  ring

theorem c_high : w.c^5*Form.value (w.input d) cPart = w.mag*w.cVal := by
  let z := Form.value (w.input d)
  have he : w.c^5*z cPart =
      24*(w.c^5*(w.T*derivative ℂ (derivative ℂ (derivative ℂ w.p))-
        w.p*derivative ℂ (derivative ℂ (derivative ℂ w.T))))+
      24*(w.c^5*(derivative ℂ w.T*derivative ℂ (derivative ℂ w.p)-
        derivative ℂ w.p*derivative ℂ (derivative ℂ w.T)))+
      (96*w.v*(w.c^4*z speedF+w.c^4*z secondF)-
        48*((w.c^2*derivative ℂ w.p)*(w.c^3*z crossF)+(w.c*w.p)*(w.c^4*z skewF)))-
      (192*(w.c*w.p)*w.v*(w.c^3*z dotF)+
        w.x*(120*w.v*(w.c^3*z dotF)+84*(w.c^2*z normF)*(w.c^2*derivative ℂ w.T))+
        60*((w.c^3*z crossF)*w.x^2+(w.c^4*z skewF)*w.x)+
        (w.c^2*z normF)*w.v*(48*(w.c*w.p)*w.x+60*w.x^2)) := by
    simp only [z,cPart,Form.value,Form.scale,Form.sq,input,Tilt.initial,Tilt.input,x,v]
    push_cast
    ring
  unfold z at he
  rw [he,w.pivot hp,w.cross_high hp,w.speed_scaled hp d,(w.second_scaled hp d).1,
    w.p1 hp,(w.dot_scaled hp d).2,w.cp hp,(w.second_scaled hp d).2,(w.dot_scaled hp d).1,
    w.norm_scaled hp d,w.t1 hp,cVal,H,crossTerm,mag]
  ring

theorem i_high : w.c^4*Form.value (w.input d) iPart = w.mag*w.iVal := by
  let z := Form.value (w.input d)
  have he : w.c^4*z iPart = w.ell*w.n*
      (92*(w.c^4*z speedF)+116*(w.c^4*z secondF)+
        (84*(w.c^2*z normF)*(w.c^2*derivative ℂ w.p)-568*(w.c*w.p)*(w.c^3*z dotF))+
        (764*w.x*(w.c^3*z dotF)+(312*(w.c*w.p)^2-264*w.v^2+648*w.x^2-
        676*(w.c*w.p)*w.x)*(w.c^2*z normF))) := by
    simp only [z,iPart,Form.value,Form.scale,Form.sq,input,Tilt.initial,Tilt.input,x,v,ell]
    push_cast
    ring
  unfold z at he
  rw [he,w.speed_scaled hp d,(w.second_scaled hp d).1,w.norm_scaled hp d,w.p1 hp,
    w.cp hp,(w.dot_scaled hp d).1,iVal]
  ring

theorem p_high : w.c^4*Form.value (w.input d) pPart = w.mag*w.pVal d := by
  let z := Form.value (w.input d)
  have he : w.c^4*z pPart = (6*w.input d 35+w.input d 3*(6*w.input d 27+3*w.input d 37))*
      (w.c^4*z shape)-w.input d 35*(192*(w.c^3*z dotF)*w.x+120*(w.c^2*z normF)*w.x^2) := by
    simp only [z,pPart,Form.value,Form.scale,Form.sq,input,Tilt.initial,Tilt.input,x]
    push_cast
    ring
  unfold z at he
  rw [he,w.shape_scaled hp d,(w.dot_scaled hp d).1,w.norm_scaled hp d,pVal]
  ring

theorem spin_high : w.c^5*Form.value (w.input d) High.c = w.mag*w.spinVal d := by
  simp only [High.c,Form.value,spinVal]
  linear_combination w.k_high hp d + w.c_high hp d + w.c*(w.i_high hp d + w.p_high hp d)

omit hp in
theorem spin_cut (u : Signed w) (hn : w.n ∈ u.horizon) (he : w.e ∈ u.horizon)
    (hc : Cert.eval (w.input d) Symbols.angularRow = 0) :
    ∃ a ∈ u.horizon, ∃ b ∈ u.horizon, w.spinVal d = w.c*a+w.ell*b :=
  High.reduce u c_ok (u.c_low hn d he) hc (w.spin_high u.hp d)

end

end QS.ParticularAlg.Fast.Branch.Polar
