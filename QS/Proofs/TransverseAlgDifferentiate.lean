module

public import QS.Proofs.TransverseAlgInfinitesimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A jet of degree n acquires a term n Dp/p². The reference angular motion is exact in t and
changes in b by (s+2b)−ab. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F} {i : Fin 5}
variable {a : Data z J v} {l : Largest z v i}
variable {φ : regular a.germ →ₐ[ℝ] R} {τ : Reduction φ E}

namespace Direction

variable (s : Direction a l τ)
include s

def U := s.x 3+2*s.x 2
def H := s.y 1-s.t*s.b*s.x 1
def V := s.y 3+2*s.y 2-(2+2*s.t*s.b)*s.U-2*s.x 1*s.b
def L := E s.H + (s.k-2*s.t*s.b)*s.H

theorem speed : Image τ (1-(chart z z.p).x) 1 :=
  ((Image.one τ).sub (a.x τ)).replace rfl (sub_zero _)

theorem uImage : Image τ (((chart z z.p).s+2*(chart z z.p).b)/deviations z i) s.U := by
  refine ((s.px 3).add ((Image.num τ 2).mul (s.px 2))).replace ?_ rfl
  change ((chart z z.p).s+2*(chart z z.p).b-2*twistB z)/deviations z i +
    2*(twistB z/deviations z i) = _
  ring

def drift (z : Jet F) :=
  (chart z z.p).s + 2*(chart z z.p).b - (chart z z.p).a*(chart z z.p).b

theorem driftImage : Image τ (drift z/deviations z i) (s.U-s.x 1*s.b) := by
  refine (s.uImage.sub ((s.px 1).mul s.pb)).replace ?_ rfl
  change _ - ((chart z z.p).a/deviations z i)*(chart z z.p).b = _
  unfold drift
  ring

omit s in
theorem spin_eq (d : Data z J v) :
    (1-(chart z z.p).x)*v.D (chart z z.p).b =
      (chart z z.p).b*((chart z z.p).t*(chart z z.p).b-2)+drift z := by
  rw [d.spin_eq,drift]
  ring

theorem delta {u : F} {e : R} (p : Image τ (u/deviations z i) e) :
    Image τ ((1-(chart z z.p).x)*v.D u/deviations z i) (E e+s.k*e) := by
  refine (s.speed.mul (p.deriv.add (s.pk.mul p))).replace ?_ (one_mul _)
  change _*(v.D (u/deviations z i)+_) = _
  rw [v.hd.div l.ne]
  field_simp [l.ne]
  ring

omit s in
theorem jet (d : Data z J v) (n : ℕ) (f : F) :
    z.D f/z.p^(n+1) = (1-(chart z z.p).x)*v.D (f/z.p^n) +
      n*(z.D z.p/z.p^2)*(f/z.p^n) := by
  have pn := d.p.ne
  have kn : z.p-z.X ≠ 0 := fun f => d.moving (by rw [d.state.dK,f,mul_zero])
  have e : (1-(chart z z.p).x) = (z.p-z.X)/z.p := by rw [sub_div,div_self pn]; rfl
  rw [e,d.dv,Jet.euler,d.state.der.div (pow_ne_zero _ pn)]
  cases n with
  | zero => simp [d.state.der.one]; field_simp
  | succ n =>
    rw [d.state.der.pow]
    push_cast
    rw [pow_succ _ (n+1),pow_succ]
    field_simp
    <;> ring

theorem next {n : ℕ} {f u d g : F} {e x m h : R}
    (j : Slice s.scale n f u e x) (r : Image τ d m) (p : Image τ g h)
    (eq : (1-(chart z z.p).x)*v.D u = d + g*drift z) :
    Slice s.scale (n+1) (z.D f) (d - n*(chart z z.p).t*(chart z z.p).b*u)
      (m-n*s.t*s.b*e) (E x+s.k*x+h*(s.U-s.x 1*s.b)+n*(s.x 1*e-s.t*s.b*x)) := by
  have N : Image τ (n:F) (n:R) := by simpa only [map_natCast] using Image.real τ n
  refine ⟨r.sub (((N.mul s.pt).mul s.pb).mul j.ref),?_⟩
  have q := (s.delta (u := f/z.p^n-u) j.diff).add (p.mul s.driftImage)
  have g₁ := ((s.px 1).mul j.ref).add (s.lambda.mul j.diff)
  refine (q.add (N.mul g₁)).replace ?_ (by ring)
  change (1-(chart z z.p).x)*v.D (f/z.p^n-u)/deviations z i +
    g*(drift z/deviations z i) + n*((chart z z.p).a/deviations z i*u +
    z.D z.p/z.p^2*((f/z.p^n-u)/deviations z i)) =
    (z.D f/z.p^(n+1) - _)/deviations z i
  rw [jet a n f,v.hd.sub,mul_sub,eq,a.radial]
  ring

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
