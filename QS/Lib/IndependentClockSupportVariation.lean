module

public import QS.Lib.IndependentClockSupportSeries
public import QS.Lib.IndependentClockSupportCore
import Mathlib.Tactic.Ring

/-! A coefficient functional on a window where products of deviations
miss the chosen index. No assumption on the log degree of the factors. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry entry_add)

noncomputable section

structure Probe (i : ℕ) (n : ℤ) where
  P : ℕ → ℤ → Prop
  away : i ≠ 0 ∨ n ≠ 0
  join : ∀ ⦃j m l r⦄, P j m → P l r → P (j+l) (m+r)
  miss : ∀ ⦃j m l r⦄, P j m → P l r → j+l = i → m+r = n → False

variable {i : ℕ} {n : ℤ} {s : Probe i n} {M : Type} [Field M]
  {x y : World M} {A B : M}

def Near (s : Probe i n) (x : World M) (A : M) := Fits s.P (x - scalar A)

theorem Near.const (s : Probe i n) (A : M) : Near s (scalar A) A := by
  rw [Near,sub_self]; exact Fits.zero

theorem Near.one (s : Probe i n) : Near s (1 : World M) 1 := by
  simpa only [map_one] using Near.const s (1:M)

theorem Near.num (s : Probe i n) (z : ℕ) [z.AtLeastTwo] : Near s (ofNat(z) : World M) ofNat(z) := by
  simpa only [map_ofNat] using Near.const s (ofNat(z):M)

theorem Near.add (h : Near s x A) (g : Near s y B) : Near s (x+y) (A+B) := by
  rw [Near,map_add,add_sub_add_comm];exact Fits.add h g

theorem Near.sub (h : Near s x A) (g : Near s y B) : Near s (x-y) (A-B) := by
  rw [Near,map_sub,sub_sub_sub_comm];exact Fits.sub h g

theorem Near.neg (h : Near s x A) : Near s (-x) (-A) := by
  rw [Near,map_neg,show -x - -scalar A = -(x-scalar A) by ring]
  exact Fits.neg h

theorem Probe.read (s : Probe i n) (A : M) (k : ℕ) : entry (scalar A) i n k = 0 := by
  rw [read_scalar,ite_eq_right]
  exact fun h => s.away.elim (· h.1) (· h.2.1)

theorem Near.zero {s : Probe i n} : Near s x 0 ↔ Fits s.P x := by rw [Near,map_zero,sub_zero]

variable [CharZero M]

theorem Probe.cross (s : Probe i n) (h : Fits s.P x) (g : Fits s.P y) (k : ℕ) :
    entry (x*y) i n k = 0 :=
  (h.product (W := fun j m => j = i → m = n → False) g
    (fun _ _ _ _ hx hy => s.miss hx hy)).out (fun h => h rfl rfl) k

theorem Near.mul (h : Near s x A) (g : Near s y B) : Near s (x*y) (A*B) := by
  rw [Near,map_mul,show x*y - scalar A*scalar B =
    (x-scalar A)*(y-scalar B) + scalar A*(y-scalar B) + scalar B*(x-scalar A) by ring]
  exact ((Fits.product h g s.join).add (Fits.scale g _)).add (Fits.scale h _)

theorem Near.read_mul (h : Near s x A) (g : Near s y B) (k : ℕ) :
    entry (x*y) i n k = A*entry y i n k + B*entry x i n k := by
  have hh := s.cross h g k
  rw [show (x-scalar A)*(y-scalar B) = x*y-(scalar A*y+scalar B*x)+scalar (A*B) by
    rw [map_mul]; ring,entry_add,s.read,add_zero,read_sub,entry_add,read_scale,read_scale] at hh
  exact sub_eq_zero.mp hh

/-- Value at the origin and a single log derivative at the target. -/
structure Var (s : Probe i n) (k : ℕ) (x : World M) (A u : M) : Prop where
  near : Near s x A
  read : entry x i n k = u

namespace Var

variable {k : ℕ} {u v : M}

section
omit [CharZero M]
theorem const (s : Probe i n) (k : ℕ) (A : M) : Var s k (scalar A) A 0 :=
  ⟨.const _ _,s.read _ _⟩

theorem num (s : Probe i n) (k z : ℕ) [z.AtLeastTwo] :
    Var s k (ofNat(z) : World M) ofNat(z) 0 := by
  simpa only [map_ofNat] using const s k (ofNat(z):M)

theorem add (h : Var s k x A u) (g : Var s k y B v) : Var s k (x+y) (A+B) (u+v) :=
  ⟨h.near.add g.near,by rw [entry_add,h.read,g.read]⟩

theorem sub (h : Var s k x A u) (g : Var s k y B v) : Var s k (x-y) (A-B) (u-v) :=
  ⟨h.near.sub g.near,by rw [read_sub,h.read,g.read]⟩

theorem neg (h : Var s k x A u) : Var s k (-x) (-A) (-u) :=
  ⟨h.near.neg,by rw [← zero_sub,read_sub,read_zero,h.read,zero_sub]⟩

end
theorem mul (h : Var s k x A u) (g : Var s k y B v) : Var s k (x*y) (A*B) (A*v+B*u) :=
  ⟨h.near.mul g.near,by rw [h.near.read_mul g.near,h.read,g.read]⟩

theorem sq (h : Var s k x A u) : Var s k (x^2) (A^2) (2*A*u) := by
  rw [_root_.sq,_root_.sq]
  convert h.mul h using 1
  ring

theorem cube (h : Var s k x A u) : Var s k (x^3) (A^3) (3*A^2*u) := by
  rw [pow_succ x 2,pow_succ A 2]
  convert h.sq.mul h using 1
  ring

end Var
end
end QS.ClockExclusion.Support
