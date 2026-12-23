module

public import QS.Proofs.AlgFastBranchLocal
public import QS.Proofs.AlgFastBranchTangent
public import QS.Proofs.AlgFastBranchDimension
public import QS.Proofs.AlgFastBranchInfinity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Coordinates used to pass from the angular curve in the section
to the graded fast point. All the angular coordinates are signed.
The two extra generators are r = p/k and i = 1/(1-x). -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure LaurentSeries

noncomputable section

structure Coordinates (A : Type) [CommRing A] [Algebra ℂ A] where
  x : A
  t : A
  a : A
  b : A
  s : A
  Y : A
  c : A
  r : A
  i : A
  gen : Algebra.adjoin ℂ {x,t,a,b,s,Y,c,r,i} = ⊤
  inv : i*(1-x) = 1
  norm : r^2*(Y*(1-t^2)) = 1

variable {A : Type} [CommRing A] [Algebra ℂ A]

namespace Coordinates

variable (w : Coordinates A)

def J : Ideal A := Ideal.span {w.x,w.t,w.a-1,w.b,w.s,w.Y+4,w.c}

def rate := w.a - w.b*w.t

def F (χ : A →ₐ[ℂ] ℂ) : Prop := w.J ≤ RingHom.ker χ

structure Flow (δ : Derivation ℂ A A) : Prop where
  dx : δ w.x + w.x ∈ w.J^2
  dt : δ w.t = w.b*(w.t^2-1)
  da : 4*δ w.a + (8*w.x+12*(w.a-1)+(w.Y+4)) ∈ w.J^2
  db : δ w.b = w.s-w.rate*w.b
  ds : δ w.s + (-12*w.t+12*w.b+7*w.s) ∈ w.J^2
  dY : δ w.Y = 2*(1-w.x-w.a)*w.Y
  dc : δ w.c = -w.rate*w.c
  dr : δ w.r = (w.rate-(1-w.x))*w.r

/-- Data needed from a boundary component on the angular graph, including both possible lines.
Only the image of the nine generators and stability of the kernel are used. -/
structure Section (δ : Derivation ℂ A A) (K : Type) [Field K] [Algebra ℂ K] where
  g : Graph K
  φ : A →ₐ[ℂ] K
  stable : ∀ u, φ u = 0 → φ (δ u) = 0
  x : φ w.x = 0
  c : φ w.c = 0
  Y : φ w.Y = g.y
  t : φ w.t = g.t
  b : φ w.b = g.b
  a : 4*φ w.a = -g.y
  s : 16*φ w.s = (4*g.y-32)*g.b-g.t*(g.y^2+16*g.y)

/-- A complex centre with a prime curve in the section.
We retain the identities of the angular graph needed in the conormal
calculation and discard the choice of curve coordinates. -/
structure Center (δ : Derivation ℂ A A) where
  χ : A →ₐ[ℂ] ℂ
  atF : w.F χ
  P : Ideal A
  prime : P.IsPrime
  through : P ≤ RingHom.ker χ
  stable : ∀ u ∈ P, δ u ∈ P
  c : w.c ∈ P
  moves : w.t ∉ P
  s : 16*w.s - ((4*w.Y-32)*w.b-w.t*(w.Y^2+16*w.Y)) ∈ P

include w in
theorem finite : Algebra.FiniteType ℂ A :=
  ⟨Subalgebra.fg_def.mpr ⟨{w.x,w.t,w.a,w.b,w.s,w.Y,w.c,w.r,w.i},by simp,w.gen⟩⟩

theorem on_generators {P : A → Prop}
    (ha : ∀ x y, P x → P y → P (x+y)) (hm : ∀ x y, P x → P y → P (x*y))
    (hc : ∀ c : ℂ, P (algebraMap ℂ A c)) (hx : P w.x) (ht : P w.t)
    (h₁ : P w.a) (h₂ : P w.b) (h₃ : P w.s) (hy : P w.Y)
    (h₄ : P w.c) (hr : P w.r) (hi : P w.i) : ∀ z : A, P z := by
  intro z
  have hz : z ∈ Algebra.adjoin ℂ {w.x,w.t,w.a,w.b,w.s,w.Y,w.c,w.r,w.i} := by
    rw [w.gen]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with h|h|h|h|h|h|h|h|h <;> rw [h] <;> assumption
  | algebraMap c => exact hc c
  | add x y _ _ h h' => exact ha x y h h'
  | mul x y _ _ h h' => exact hm x y h h'

end Coordinates

end

end QS.ParticularAlg.Fast.Branch
