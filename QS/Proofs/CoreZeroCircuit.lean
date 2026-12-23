module

public import QS.Proofs.CoreZeroModel
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Replace the angular derivative by the true orbit derivative in the limit. Periodic primitives may
be arbitrarily large before subtraction of their initial values. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


theorem mean_of_signal {f g : Signal} (hg : Bound g)
    (d : ∀ᶠ n in atTop, f (n,period) = f (n,0) ∧
      ∀ t ∈ times, HasDerivAt (fun u => f (n,u)) (g (n,t)) t) :
    MeanFree (shadow g) := by
  let u : Signal := fun v => f v - f (v.1,0)
  have hu : Bound u := by
    obtain ⟨C,hc,b⟩ := hg.event
    apply isBigO_iff.mpr
    refine ⟨C*period,whole_period.mpr ?_⟩
    filter_upwards [d,b] with n hn hb t ht
    obtain ⟨r,hr,e⟩ := mvt hn.2 times_left ht ht.1
    have k := mul_le_mul (hb r ⟨hr.1,hr.2.trans ht.2⟩) ht.2 ht.1 hc.le
    simp only [u,e,Real.norm_eq_abs,Pi.one_apply,abs_one,mul_one,sub_zero,abs_mul,
      abs_of_nonneg ht.1]
    exact k
  refine ⟨_,shadow_diff hu hg ?_⟩
  filter_upwards [d] with n hn
  exact ⟨by simp [u,hn.1],fun s hs => (hn.2 s hs).sub_const (f (n,0))⟩

namespace Motion

variable {q : Basis} (m : Motion q) (t : Track q)

def speed : Vec := fun p => q.D p + m.u p • q.X p + m.w p • q.Y p + m.h p • q.D p

def Flat (f : Field) := ∀ i j k, Small (t.raw f i j k)

structure Circuit (M : ℕ) : Prop where
  enough : 5 ≤ M
  odd : ∃ v, M = 2*v+1
  szU : t.Sized m.u M
  szW : t.Sized m.w M
  szH : t.Sized m.h M
  flU : Flat t m.u
  flW : Flat t m.w
  flH : Flat t m.h
  flow : ∀ᶠ n in atTop, t.point (n,period) = t.point (n,0) ∧
    ∀ s ∈ times, HasDerivAt (fun r => t.point (n,r)) (m.speed (t.point (n,s))) s
  start : ∀ᶠ n in atTop, m.u (t.point (n,0)) = 0 ∧ m.w (t.point (n,0)) = 0 ∧
    m.h (t.point (n,0)) = 0 ∧ dir q.D m.w (t.point (n,0)) = 0

namespace Circuit

variable {m t} {M : ℕ} (c : m.Circuit t M)
variable {f : Field}

include c

theorem derivative (s : q.Smooth f) :
    ∀ᶠ n in atTop, t.out f 0 0 0 (n,period) = t.out f 0 0 0 (n,0) ∧
    ∀ x ∈ times, HasDerivAt (fun r => t.out f 0 0 0 (n,r))
      (t.out (dir m.speed f) 0 0 0 (n,x)) x := by
  filter_upwards [c.flow,whole_period.mp t.mem] with n hn ht
  constructor
  · change t.scale n * f (t.point (n,period)) = t.scale n * f (t.point (n,0))
    rw [hn.1]
  · intro x hx
    exact ((q.df s (ht x hx)).hasFDerivAt.comp_hasDerivAt x (hn.2 x hx)).const_mul (t.scale n)

theorem residue (sx : Small (t.raw (dir q.X f) 0 0 0)) (sy : Small (t.raw (dir q.Y f) 0 0 0))
    (sd : Small (t.raw (dir q.D f) 0 0 0)) :
    Small (t.out (dir m.speed f) 0 0 0 - t.out (dir q.D f) 0 0 0) := by
  have a := sx.mul (c.szU 0 0 0 (by unfold wt; omega))
  have b := sy.mul (c.szW 0 0 0 (by unfold wt; omega))
  have d := sd.mul (c.szH 0 0 0 (by unfold wt; omega))
  apply ((a.add b).add d).congr
  filter_upwards with v
  change dir q.X f (t.point v) * (t.scale v.1 * m.u (t.point v)) +
    dir q.Y f (t.point v) * (t.scale v.1 * m.w (t.point v)) +
    dir q.D f (t.point v) * (t.scale v.1 * m.h (t.point v)) =
    t.scale v.1 * dir m.speed f (t.point v) - t.scale v.1 * dir q.D f (t.point v)
  simp only [dir,speed,map_add,map_smul,smul_eq_mul]
  ring

theorem adjusted (s : q.Smooth f) (z : Signal)
    (h : Small (t.out (dir q.D f) 0 0 0 - z)) (sz : Bound z)
    (sx : Small (t.raw (dir q.X f) 0 0 0)) (sy : Small (t.raw (dir q.Y f) 0 0 0))
    (sd : Small (t.raw (dir q.D f) 0 0 0)) :
    (Bound (t.out f 0 0 0) → Diff (t.J f 0 0 0) (shadow z)) ∧ MeanFree (shadow z) := by
  have e := (c.residue sx sy sd).add h
  rw [sub_add_sub_cancel] at e
  have b := e.bound.add sz
  rw [sub_add_cancel] at b
  rw [← sub_eq_zero.mp (by rw [← map_sub]; exact e.shadow_zero :
    shadow (t.out (dir m.speed f) 0 0 0) - shadow z = 0)]
  exact ⟨fun u => shadow_diff u b (c.derivative s),mean_of_signal b (c.derivative s)⟩

end Circuit
end Motion

end

end QS.CoreZero.Cylinder
