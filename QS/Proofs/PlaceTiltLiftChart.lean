module

public import QS.Proofs.PlaceTiltLiftBase
public import QS.Proofs.PlaceTiltLiftCheck
import Mathlib.Tactic.Ring

/-! The three normalized unknowns are x/k, (p−x)/k and Y/k.
A chart keeps two earlier columns and a final error scale f.
The latter may have nonintegral order relative to z. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

structure Triple (α : Type) where
  X : α
  V : α
  U : α

def nil : Triple ℂ := ⟨0,0,0⟩

def Triple.atC (a : ℕ → ℂ) (b : Triple Formula) : Triple ℂ :=
  ⟨b.X.val a,b.V.val a,b.U.val a⟩

def shape (s : Spec) (A Z : Formula) (b c t : Triple Formula) (q : ℕ → Formula) : Model :=
  ⟨s,⟨A,b.X,c.X,t.X⟩,⟨A,b.V,c.V,t.V⟩,⟨Z,b.U,c.U,t.U⟩,1,q⟩

def spec (R d₁ d₂ d₃ : Formula) : Spec := ⟨d₂,d₃,R,⟨c 0,c 1,c 0,d₁⟩⟩

def hom := spec (x 8) (c 0) (c 0) (c 0)
def first := spec (c 1) (c 1) (c 0) (c 0)
def second := spec (c 2) (c 0) (c 1) (c 0)
def third := spec (c 3) (c 0) (c 0) (c 1)
def prev₁ : Triple Formula := ⟨x 4,x 5,x 12⟩
def prev₂ : Triple Formula := ⟨x 6,x 7,x 14⟩
def last : Triple Formula := ⟨x 10,x 11,x 13⟩
def alpha := x 19

def point (e : ℕ → ℂ) (A S r : ℂ) (b c t : Triple ℂ) (i : ℕ) :=
  match i with
  | 0 => (1:ℂ)/2
  | 1 => (1:ℂ)/3
  | 4 => b.X
  | 5 => b.V
  | 6 => c.X
  | 7 => c.V
  | 8 => r
  | 10 => t.X
  | 11 => t.V
  | 12 => b.U
  | 13 => t.U
  | 14 => c.U
  | 18 => S
  | 19 => A
  | i => e i

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e a : ℕ → ℂ}
  {A Z S r ζ μ ν : ℂ} {b c t : Triple ℂ}

structure Chart (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ)
    (u w f : F) (A Z : ℂ) (b c t : Triple ℂ) (r ζ μ ν : ℂ) : Prop where
  src : Base h v x p Y e A Z
  frame : Frame h v k⁻¹ u w f μ ν r
  short : v (k⁻¹^4) < v f
  z : Rep v u w f k⁻¹ ⟨0,1,0,ζ⟩
  tilt : Rep v u w f (k⁻¹*x) ⟨A,b.X,c.X,t.X⟩
  speed : Rep v u w f (k⁻¹*(p-x)) ⟨A,b.V,c.V,t.V⟩
  spin : Rep v u w f (k⁻¹*Y) ⟨Z,b.U,c.U,t.U⟩

def Parameters (e a : ℕ → ℂ) (q : ℕ → Formula) :=
  ∀ i, (i = 2 ∨ i = 3 ∨ 25 ≤ i) → (q i).val a = e i

theorem point_eq (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    point e A S r b c t i = e i := by
  unfold point
  split <;> first | omega | rfl

theorem Base.parameters (l : Base h v x p Y e A Z) :
    Parameters e (point e A S r b c t) I.param := by
  intro i hi
  unfold I.param
  split
  · subst i; simp [val,sqF,sq,point,l.slot]
  exact point_eq i hi

theorem Chart.fit (l : Chart h v x p Y e u w f A Z b c t r ζ μ ν)
    {R d₁ d₂ d₃ H T : Formula} {B C L : Triple Formula} {q : ℕ → Formula}
    (hR : R.val a = r) (hd₁ : d₁.val a = ζ) (hd₂ : d₂.val a = μ) (hd₃ : d₃.val a = ν)
    (hA : H.val a = A) (hZ : T.val a = Z)
    (hb : B.atC a = b) (hc : C.atC a = c) (ht : L.atC a = t)
    (hq : Parameters e a q) :
    Model.Fit h x p Y (shape (spec R d₁ d₂ d₃) H T B C L q) a e (Rep v u w f) := by
  refine ⟨l.src.motion,Spec.action ?_ ?_,Spec.short l.src.sz l.short,hq,?_,?_,?_⟩
  · simpa only [shape,spec,hR,hd₂,hd₃] using l.frame
  · simpa only [shape,spec,J.atC,hd₁,val,Int.cast_one,Int.cast_zero] using l.z
  all_goals
    subst b c t
    simp only [shape,pow_one,J.atC,hA,hZ]
    first | exact l.tilt | exact l.speed | exact l.spin

theorem Chart.ric (l : Chart h v x p Y e u w f A Z b c t r ζ μ ν) :
    A*(t.V-(r+1)*t.X) = μ*(b.X^2+e 2^2) +
      ν*(2*b.X*c.X + b.V*c.X + 2*e 2*Z) := by
  let a := point e A Z r b c t
  have hc : Model.Fit h x p Y
      (shape (spec (.x 8) (.x 9) (.x 15) (.x 16)) alpha (.x 18) prev₁ prev₂ last I.param)
      (fun i => if i = 9 then ζ else if i = 15 then μ else if i = 16 then ν else a i)
      e (Rep v u w f) := by
    refine l.fit rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro i hi
    unfold I.param
    split
    · subst i; norm_num [val,sqF,a,point,l.src.slot,sq]
    simp only [val,ite_eq_right (show i ≠ 9 by omega),ite_eq_right (show i ≠ 15 by omega),
      ite_eq_right (show i ≠ 16 by omega)]
    exact point_eq i hi
  have he := hc.riccati
  norm_num [Model.ric,shape,spec,alpha,prev₁,prev₂,last,Spec.diff,Spec.pow,Spec.mul,
    J.const,J.eul,J.plus,J.times,J.sum,J.prod,val,I.param,a,point] at he
  linear_combination he

end
end QS.PressurePlace.LiftJet.Line
