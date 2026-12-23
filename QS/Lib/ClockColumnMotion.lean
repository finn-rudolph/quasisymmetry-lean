module

public import QS.Lib.ClockColumnEquation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The diagonal rate is 1+(R−1)α. The shift acts on the entire
log polynomial before passing to its highest surviving degree. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (entry)

noncomputable section

variable {M : Type} [Field M]

def Axis.speed (d : Axis) (R : M) : M :=
  match d with
  | .free => R
  | .first => 2*R-1
  | .second => 3*R-2

def Base.x (z : Base M) (d : Axis) : M :=
  match d with
  | .free => z.tilt
  | _ => 0

structure Valid (z : Base M) : Prop where
  tilt : 2-z.R ≠ 0
  chi : z.E = 1/2-z.R+(1-4*z.R)*z.T^2
  cubic : z.R = 1 → z.F = (116*z.T^4+16*z.T^2+2)/12

structure Logs (z : Base M) (d : Axis) (L : M) (δ : ℕ → ℕ → M) : Prop where
  valid : Valid z
  finite : ∃ l, ∀ k ≥ l, δ k 5 = 0 ∧ δ k 12 = 0
  eq : ∀ k, Equation z d (δ k) (L * pulse M k)
  tilt : ∀ k, δ k 4 = z.x d * (L * pulse M k)
  du : ∀ k, δ k 6 = d.speed z.R * δ k 5 + δ (k+1) 5
  ddu : ∀ k, δ k 7 = d.speed z.R * δ k 6 + δ (k+1) 6
  v : ∀ k, δ k 13 = (d.speed z.R-z.R)*δ k 12 + δ (k+1) 12 + z.T*(δ k 5-δ k 4)
  a : ∀ k, δ k 14 = (d.speed z.R-z.R)*δ k 13 + δ (k+1) 13 + (-z.R*z.T)*(δ k 5-δ k 4)
  b : ∀ k, δ k 15 = (d.speed z.R-z.R)*δ k 14 + δ (k+1) 14 + (z.R^2*z.T)*(δ k 5-δ k 4)

variable [CharZero M]
variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {a : p.Pair M} {c : Chart a} {A B P Q : M}

theorem valid (g : Given c ep) : Valid (point a ep) := by
  refine ⟨tilt_pivot g,?_,?_⟩
  · change Support.shift a = _
    simp only [point]
    linear_combination g.chi/2
  intro hr
  have hh := g.mRem
  change incl a ep.speed = 1 at hr
  dsimp only at hh
  rw [hr] at hh
  change cubicProfile a = _
  simp only [point]
  linear_combination -hh/12

theorem speed_eq (a : p.Pair M) (ep : u.EndPoint) (d : Axis) :
    Support.freq a (incl a ep.speed) (d.deg*a.e) a.b = d.speed (point a ep).R := by
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have he : (a.e:M) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
  cases d <;> simp [Support.freq,Axis.deg,Axis.speed,point,he,hb] <;> ring

theorem Modes.logs (h : Modes c A B P Q) (g : Given c ep) (d : Axis)
    (hf : d = .free → (point a ep).R = 1) :
    Logs (point a ep) d (amp a d A P) (delta c (d.deg*a.e)) := by
  have hi := d.pos a.ep
  have hl := g.column hi
  have hd := hl.act hl.v
  rw [show c.D (c.y 5) = c.y 6 from c.equations.speed 0 (by decide)] at hd
  refine ⟨valid g,?_,h.equation g d hf,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨_,l,hs⟩ := Expansion.support (c.y 5) (d.deg*a.e)
    obtain ⟨_,r,ht⟩ := Expansion.support (c.y 12) (d.deg*a.e)
    exact ⟨max l r,fun k hk =>
      ⟨hs _ _ (.inr ((le_max_left _ _).trans hk)),ht _ _ (.inr ((le_max_right _ _).trans hk))⟩⟩
  · intro k
    rw [delta,g.tilt_one]
    have he := a.ep
    have hh : tiltResponse a ep = (point a ep).tilt * incl a u.N⁻¹ := by
      unfold tiltResponse
      change _ = (2*incl a ep.spin/(2-incl a ep.speed)) * _
      ring
    cases d <;> simp [Axis.deg,Base.x,amp,Axis.amp,pulse,hh,
      show 2*a.e ≠ a.e by omega,show 3*a.e ≠ a.e by omega]
  · intro k
    have hr := hl.read hl.v k
    rw [speed_eq,show c.D (c.y 5) = c.y 6 from c.equations.speed 0 (by decide)] at hr
    exact hr
  · intro k
    have hr := hl.read hd k
    rw [speed_eq,show c.D (c.y 6) = c.y 7 from c.equations.speed 1 (by decide)] at hr
    exact hr
  · intro k
    have hr := hl.spin_read hl.spin k
    rw [speed_eq,← c.equations.spin 0 (by decide)] at hr
    exact hr
  · intro k
    have hr := hl.spin_read hl.jet₁ k
    rw [speed_eq,← c.equations.spin 1 (by decide)] at hr
    exact hr
  intro k
  have hr := hl.spin_read hl.jet₂ k
  rw [speed_eq,← c.equations.spin 2 (by decide)] at hr
  exact hr

end
end QS.ClockExclusion.Column
