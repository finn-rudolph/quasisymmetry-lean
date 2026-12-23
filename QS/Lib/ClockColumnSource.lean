module

public import QS.Lib.ClockColumnRaw
import Mathlib.Tactic.Ring

/-! The three direct source columns share the same chart. Each is
written in the original integer units divided by (jn)² or (jn)³.
The multiplier is 1/n, the first amplitude or the second amplitude. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Cert RowLift PressurePlace PressurePlace.Face Corner

noncomputable section

inductive Axis where
  | free | first | second

def Axis.deg : Axis → ℕ
  | .free => 1
  | .first => 2
  | .second => 3

theorem Axis.pos (d : Axis) {e : ℕ} (he : 0 < e) : 0 < d.deg * e :=
  Nat.mul_pos (by cases d <;> decide) he

variable {M : Type} [Field M]

def Axis.amp (d : Axis) (l A P : M) : M :=
  match d with
  | .free => l
  | .first => A
  | .second => P

def Base.free (z : Base M) : Col M :=
  let v := z.values 0 0 0 0 0 (fun _ => 0)
  ⟨Direct.q₀.val v,Direct.c₀.val v,Direct.m₀.val v,Direct.n₀.val v⟩

def Base.seed (z : Base M) : Axis → Col M
  | .free => z.free
  | .first =>
    ⟨-2*(z.R-2),-6*z.T*(z.R-9),
      3*(4*z.E*z.R-12*z.E-16*z.R*z.T^2+16*z.R+190*z.T^2+3*z.r-28),
      -4*(18*z.B+6*z.E+404*z.T^2+18*z.r-8*z.W-35)⟩
  | .second => ⟨0,-12,-96*z.T,672*z.T⟩

def Axis.choose (v : Axis) (d : ℤ) (q : CPoly) : CPoly :=
  match v with
  | .free => Direct.free d q
  | .first => Harmonic.part Harmonic.first d 2 q
  | .second => Harmonic.part Harmonic.second d 3 q

theorem Axis.filter (v : Axis) {d l : ℤ} {q : CPoly} {e : ℕ} (h : Harmonic.Support d l q)
    (he : 0 < e) : direct d e (v.deg*e) q = v.choose d q := by
  cases v with
  | free => rw [deg,one_mul]; exact direct_free h he
  | first => exact direct_first h he
  | second => exact direct_second h he

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {a : p.Pair M} {c : Chart a} {A B P Q : M}

def amp (a : p.Pair M) (d : Axis) (A P : M) := d.amp (incl a u.N⁻¹) A P

structure Sources (c : Chart a) (ep : u.EndPoint) (d : Axis) (A P : M) : Prop where
  q : eval (rawValue c) (d.choose 2 jet_Q2_0) = rate a ^ 2 * amp a d A P * ((point a ep).seed d).q
  curl : eval (rawValue c) (d.choose 3 jet_C_0) = rate a ^ 2 * amp a d A P * ((point a ep).seed d).c
  m : eval (rawValue c) (d.choose 2 jet_M_0) = rate a ^ 2 * amp a d A P * ((point a ep).seed d).m
  n : (point a ep).R = 1 →
    eval (rawValue c) (d.choose 4 jet_N_0) = rate a ^ 3 * amp a d A P * ((point a ep).seed d).n

private theorem at_one (c : Chart a) (A P : M) (hr : (point a ep).R = 1) :
    (Formula.c 1).val (origin c ep A P) = incl a ep.speed := by
  rw [Formula.val,Int.cast_one]
  exact hr.symm

variable [CharZero M]

theorem Modes.sources (h : Modes c A B P Q) (g : Given c ep) (d : Axis)
    (hf : d = .free → (point a ep).R = 1) : Sources c ep d A P := by
  have hr : Direct.R.val (origin c ep A P) = incl a ep.speed := rfl
  cases d with
  | free =>
    have hv := at_one c A P (hf rfl)
    constructor
    · rw [Axis.choose,h.direct g hv Direct.q_free,Edge.prod,Edge.prod,
        Formula.val,val_power,Formula.val,mul_assoc]
      rfl
    · rw [Axis.choose,h.direct g hv Direct.c_free,Edge.prod,Edge.prod,
        Formula.val,val_power,Formula.val,mul_assoc]
      rfl
    · rw [Axis.choose,h.direct g hv Direct.m_free,Edge.prod,Edge.prod,
        Formula.val,val_power,Formula.val,mul_assoc]
      rfl
    intro _
    rw [Axis.choose,h.direct g hv Direct.n_free,Edge.prod,Edge.prod,
        Formula.val,val_power,Formula.val,mul_assoc]
    rfl
  | first =>
    constructor
    · rw [Axis.choose,h.direct g hr Direct.q_first]
      simp only [Direct.q₁,Direct.A,Direct.R,Harmonic.rate,Harmonic.j,Harmonic.n,Edge.sum,
        Edge.prod,Formula.val,val_power,amp,Axis.amp,Base.seed,origin,Base.values,point,rate]
      push_cast
      ring
    · rw [Axis.choose,h.direct g hr Direct.c_first]
      simp only [Direct.c₁,Direct.A,Direct.R,Direct.T,Harmonic.rate,Harmonic.j,Harmonic.n,Edge.sum,
        Edge.prod,Formula.val,val_power,amp,Axis.amp,Base.seed,origin,Base.values,point,rate]
      push_cast
      ring
    · rw [Axis.choose,h.direct g hr Direct.m_first]
      simp only [Direct.m₁,Direct.A,Direct.R,Direct.E,Direct.g,Direct.T,Direct.r,Harmonic.rate,
        Harmonic.j,Harmonic.n,Edge.sum,Edge.prod,Formula.val,val_power,amp,Axis.amp,Base.seed,
        origin,Base.values,point,rate]
      push_cast
      ring
    intro hs
    rw [Axis.choose,h.direct g (at_one c A P hs) Direct.n_first]
    simp only [Direct.n₁,Direct.A,Direct.B,Direct.E,Direct.g,Direct.T,Direct.r,Direct.W,
      Harmonic.rate,Harmonic.j,Harmonic.n,Edge.sum,Edge.prod,Formula.val,val_power,amp,Axis.amp,
      Base.seed,origin,Base.values,point,rate]
    push_cast
    ring
  | second =>
    constructor
    · rw [Axis.choose,Direct.q_second,eval_nil,Base.seed,mul_zero]
    · rw [Axis.choose,h.direct g hr Direct.c_second]
      simp only [Direct.P,Harmonic.rate,Harmonic.j,Harmonic.n,Edge.prod,Formula.val,val_power,
        amp,Axis.amp,Base.seed,origin,Base.values,point,rate]
      push_cast
      ring
    · rw [Axis.choose,h.direct g hr Direct.m_second]
      simp only [Direct.P,Direct.T,Harmonic.rate,Harmonic.j,Harmonic.n,Edge.prod,Formula.val,
        val_power,amp,Axis.amp,Base.seed,origin,Base.values,point,rate]
      push_cast
      ring
    intro hs
    rw [Axis.choose,h.direct g (at_one c A P hs) Direct.n_second]
    simp only [Direct.P,Direct.T,Harmonic.rate,Harmonic.j,Harmonic.n,Edge.prod,Formula.val,
      val_power,amp,Axis.amp,Base.seed,origin,Base.values,point,rate]
    push_cast
    ring

end
end QS.ClockExclusion.Column
