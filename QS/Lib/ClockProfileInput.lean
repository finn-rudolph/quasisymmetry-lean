module

public import QS.Lib.ClockProfileSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Decode the fixed profile and all its parameters in the quadratic
basis. Only the six displayed inputs survive as polynomial variables. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

namespace Kind

variable (s : Kind)

def g : s.K := ⟨0, 1/(s.c : ℚ)⟩
def a₀ : s.K := ⟨match s with | fast => -(1/2) | linear => 20/583,0⟩
def b₀ : s.K := match s with | fast => 1 | linear => 0
def d₀ : s.K := match s with
  | fast => 1-36*fast.g
  | linear => ⟨8+400/583,0⟩

def recip (u : s.K) : s.K :=
  let v := u.re + s.b*u.im
  let d := u.re*v - s.a*u.im^2
  ⟨v/d,-u.im/d⟩

def Δ := (⟨-(1/2),0⟩ : s.K) - 3*s.g
def D₀ := 2+4*s.Δ-s.d₀
def B := -s.g*((2*s.g-1)*s.D₀ + 6*s.g^2 - 4*s.g)*(⟨1/2,0⟩ : s.K)
def G := 2*s.g*s.B*(⟨1/3,0⟩ : s.K)
def top := s.g^2-s.a₀*s.g

open P

def D : P s := var { D := 1 }
def W : P s := var { W := 1 }
def E : P s := var { E := 1 }
def F : P s := var { F := 1 }
def R : P s := var { R := 1 }
def amp : P s := var { c := 1 }

def A := mul (con (2*s.g))
  (sub (mul (con (2*s.g+1)) s.D) (con (2*s.D₀+9*s.g+1)))

def pp := mul (con (⟨-(1/18),0⟩ : s.K))
  (sub (add (mul (con (6*(2*s.g-1)*(s.g+1))) s.D)
    (con ((45*s.g+9)*s.D₀+106*s.g^2-34*s.g+4))) (mul (con (36*(s.g+1))) s.W))

def b₀₂ := mul (sub (con s.D₀) s.pp) (con (⟨1/2,0⟩ : s.K))
def b₂₀ := sub s.b₀₂ (con s.Δ)
def c₃₀ := add s.amp (con ((58*s.g^2+8*s.g+1)*(⟨1/6,0⟩ : s.K)))

def next := neg (sub (sub (mul (con (4*s.g^2)) (sub s.D (num 1)))
  (mul (con (2*s.a₀*s.g)) s.D)) (con (2*s.b₀*s.g)))

variable {s} {z : ℂ}

namespace Root

variable (hz : s.Root z) (x : Point)

noncomputable def input : Jet.Input :=
  ⟨hz.rat s.g,hz.rat s.d₀,hz.rat s.a₀,hz.rat s.b₀,x.D,x.W,x.E,x.F,x.c⟩

@[simp] theorem scalar (q : ℚ) : hz.rat ⟨q,0⟩ = (q : ℂ) := by
  change (q : ℂ) + ((0 : ℚ) : ℂ)*z = _
  simp

theorem inverse {u : s.K} (h : u * s.recip u = 1) :
    hz.rat (s.recip u) = (hz.rat u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, ← map_mul,h,map_one]

@[simp] theorem ig : hz.rat (s.recip s.g) = (hz.rat s.g)⁻¹ :=
  hz.inverse (by cases s <;> decide +kernel)

@[simp] theorem D : val hz x s.D = x.D := by simp [Kind.D,Mon.val]
@[simp] theorem W : val hz x s.W = x.W := by simp [Kind.W,Mon.val]
@[simp] theorem E : val hz x s.E = x.E := by simp [Kind.E,Mon.val]
@[simp] theorem F : val hz x s.F = x.F := by simp [Kind.F,Mon.val]
@[simp] theorem R : val hz x s.R = x.R := by simp [Kind.R,Mon.val]
@[simp] theorem amp : val hz x s.amp = x.c := by simp [Kind.amp,Mon.val]

theorem Δ : hz.rat s.Δ = (hz.input x).params.Δ := by
  simp [map_ofNat,Kind.Δ,Scaled.Δ,Jet.Input.params,input]
  ring

theorem D₀ : hz.rat s.D₀ = (hz.input x).params.D₀ := by
  rw [Kind.D₀,map_sub,map_add,map_mul,hz.Δ x,map_ofNat,map_ofNat]
  rfl

theorem B : hz.rat s.B = (hz.input x).params.B := by
  simp [map_ofNat,Kind.B,hz.D₀ x,Scaled.B,Jet.Input.params,input]
  ring

theorem G : hz.rat s.G = (hz.input x).params.G := by
  simp [map_ofNat,Kind.G,hz.B x,Scaled.G,Jet.Input.params,input]
  ring

theorem top : hz.rat s.top = (hz.input x).params.top (hz.input x).a := by
  simp [Kind.top,Scaled.top,input,Jet.Input.params]

theorem A : val hz x s.A = (hz.input x).params.A := by
  simp [map_ofNat,Kind.A,hz.D₀ x,Scaled.A,Jet.Input.params,input]
  left
  ring

theorem pp : val hz x s.pp = (hz.input x).params.pp := by
  simp [map_ofNat,Kind.pp,hz.D₀ x,Scaled.pp,Jet.Input.params,input]
  ring

theorem b₀₂ : val hz x s.b₀₂ = (hz.input x).params.b₀₂ := by
  rw [Kind.b₀₂,val_mul,val_sub,val_con,val_con,hz.pp,hz.D₀ x,scalar,Scaled.b₀₂]
  push_cast
  ring

theorem b₂₀ : val hz x s.b₂₀ = (hz.input x).params.b₂₀ := by
  rw [Kind.b₂₀,val_sub,val_con,hz.b₀₂,hz.Δ x,Scaled.b₂₀]

theorem c₃₀ : val hz x s.c₃₀ = (hz.input x).params.c₃₀ := by
  simp [map_ofNat,Kind.c₃₀,Scaled.c₃₀,Jet.Input.params,input]
  ring

theorem next : val hz x s.next =
    (hz.input x).params.next (hz.input x).a (hz.input x).b := by
  simp [map_ofNat,Kind.next,Scaled.next,Jet.Input.params,input]

end Root

theorem fast_root {g : ℂ} (h : ClockCurve.Curve.fastEq g = 0) : fast.Root (1228*g) := by
  norm_num [Root,a,b]
  unfold ClockCurve.Curve.fastEq at h
  linear_combination 1228*h

theorem linear_root {g : ℂ} (h : ClockCurve.Curve.linearEq g = 0) : linear.Root (8497225*g) := by
  norm_num [Root,a,b]
  unfold ClockCurve.Curve.linearEq at h
  linear_combination 8497225*h

theorem fast_input {g : ℂ} (hz : fast.Root (1228*g)) (x : Point) :
    hz.input x = Jet.fast g x.D x.W x.E x.F x.c := by
  have h : hz.rat fast.g = g := by
    change ((0 : ℚ) : ℂ) + ((1 / (fast.c : ℚ) : ℚ) : ℂ)*(1228*g) = g
    norm_num [c]
    ring
  simp [map_ofNat,Root.input, Jet.fast, d₀, h, a₀, b₀]
  ring

theorem linear_input {g : ℂ} (hz : linear.Root (8497225*g)) (x : Point) :
    hz.input x = Jet.linear g x.D x.W x.E x.F x.c := by
  have h : hz.rat linear.g = g := by
    change ((0 : ℚ) : ℂ) + ((1 / (linear.c : ℚ) : ℚ) : ℂ)*(8497225*g) = g
    norm_num [c]
    ring
  simp [map_ofNat,Root.input, Jet.linear, d₀, h, a₀, b₀]

end Kind
end QS.ClockProfile
