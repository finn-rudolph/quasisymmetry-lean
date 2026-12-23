module

public import QS.Proofs.CoreZeroGainSizes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Equality up to a specified uniform remainder, with no positivity
assumption on the reference signal. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def Modulo (a f g : Sig) := (f-g) =O[sweep] a

namespace Modulo

variable {a b f g h k u v : Sig}

theorem of_eq (e : f = g) : Modulo a f g := by
  unfold Modulo
  rw [e,sub_self]
  exact isBigO_zero _ _

@[refl] theorem refl (f) : Modulo a f f := of_eq rfl

theorem of_event (e : f =ᶠ[sweep] g) : Modulo a f g := by
  refine IsBigO.congr' (isBigO_zero _ _) ?_ (EventuallyEq.refl _ _)
  filter_upwards [e] with x hx
  simp [hx]

theorem zero (h : f =O[sweep] a) : Modulo a f 0 := by
  unfold Modulo
  rwa [sub_zero]

theorem cost (h : Modulo a f 0) : f =O[sweep] a := by
  unfold Modulo at h
  rwa [sub_zero] at h

theorem scale (h : Modulo a f g) (l : a =O[sweep] b) : Modulo b f g :=
  IsBigO.trans h l

@[symm] theorem symm (e : Modulo a f g) : Modulo a g f := by
  unfold Modulo at *
  rw [← neg_sub]
  exact e.neg_left

theorem merge (e : Modulo a f g) (h : g =O[sweep] a) : f =O[sweep] a := parts e h

theorem add (e : Modulo a f g) (d : Modulo a u v) : Modulo a (f+u) (g+v) := by
  unfold Modulo
  rw [add_sub_add_comm]
  exact IsBigO.add e d

theorem sub (e : Modulo a f g) (d : Modulo a u v) : Modulo a (f-u) (g-v) := by
  unfold Modulo
  rw [sub_sub_sub_comm]
  exact IsBigO.sub e d

theorem mul (e : Modulo a f g) (p : h =O[sweep] (1:Sig)) :
    Modulo a (h*f) (h*g) := by
  unfold Modulo
  rw [← mul_sub]
  exact times e p

theorem right (e : Modulo a f g) (p : h =O[sweep] (1:Sig)) :
    Modulo a (f*h) (g*h) := by
  rw [mul_comm f,mul_comm g]
  exact e.mul p

theorem trans (e : Modulo a f g) (d : Modulo a g h) : Modulo a f h := by
  unfold Modulo
  rw [← sub_add_sub_cancel f g h]
  exact IsBigO.add e d

theorem eq (e : Modulo a f g) (d : g = h) : Modulo a f h := d ▸ e

theorem shift (e : Modulo a f g) (d : f = h) : Modulo a h g := d ▸ e

end Modulo

namespace Run

variable {r : Run} {a : Sig} {f g : Field}

theorem same.modulo (e : r.same f g) : Modulo a (r.val f) (r.val g) := by
  apply Modulo.of_event
  filter_upwards [r.location] with x hx
  exact e _ hx.1 hx.2

end Run

end
end QS.CoreZero.Orbit
