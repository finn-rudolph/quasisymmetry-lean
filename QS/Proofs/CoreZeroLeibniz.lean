module

public import QS.Proofs.CoreZeroSamples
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

/-! Leibniz's rule for the ordered derivatives, peeling one innermost derivative at a time. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Basis

theorem peel (q : Basis) (i j k : ℕ) (h : 0 < i+j+k) :
    ∃ (i' j' k' x y z : ℕ) (X : Vec), q.Smooth X ∧ x+y+z=1 ∧
      i=i'+x ∧ j=j'+y ∧ k=k'+z ∧
      ∀ f : Field, ∀ a b c, a ≤ i' → b ≤ j' → c ≤ k' →
        q.jet (dir X f) a b c = q.jet f (a+x) (b+y) (c+z) := by
  cases k with
  | succ k => exact ⟨i,j,k,0,0,1,q.D,q.sd,rfl,rfl,rfl,rfl,
      fun f a b c _ _ _ => q.innerD f a b c⟩
  | zero =>
    cases j with
    | succ j =>
      refine ⟨i,j,0,0,1,0,q.Y,q.sy,rfl,rfl,rfl,rfl,?_⟩
      intro f a b c _ _ hc
      obtain rfl : c = 0 := by omega
      exact q.innerY f a b
    | zero =>
      cases i with
      | zero => omega
      | succ i =>
        refine ⟨i,0,0,1,0,0,q.X,q.sx,rfl,rfl,rfl,rfl,?_⟩
        intro f a b c _ hb hc
        obtain rfl : c = 0 := by omega
        obtain rfl : b = 0 := by omega
        exact q.innerX f a

end Basis

namespace Track

variable {q : Basis} (t : Track q) {f g : Field}

theorem split (hf : q.Smooth f) (hg : q.Smooth g) :
    Split (t.raw f) (t.out g) (t.out (f*g)) := by
  intro i j k P a
  generalize e : i+j+k = n
  induction n generalizing i j k f g with
  | zero =>
    intro _
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 0 := by omega
    have h : t.out (f*g) 0 0 0 - t.raw f 0 0 0 * t.out g 0 0 0 = 0 := by
      ext v
      change t.scale v.1 * (f (t.point v) * g (t.point v)) -
        f (t.point v) * (t.scale v.1 * g (t.point v)) = 0
      ring
    rw [h]
    exact a.zero
  | succ n ih =>
    obtain ⟨i,j,k,x,y,z,X,s,hx,rfl,rfl,rfl,r⟩ := q.peel i j k (by omega)
    have hn : i+j+k=n := by omega
    have r₁ (u : Field) (l m n) (hl : l ≤ i) (hm : m ≤ j) (hn : n ≤ k) :
        t.raw (dir X u) l m n = t.raw u (l+x) (m+y) (n+z) := by
      ext; simp only [raw,r u l m n hl hm hn]
    have r₂ (u : Field) (l m n) (hl : l ≤ i) (hm : m ≤ j) (hn : n ≤ k) :
        t.out (dir X u) l m n = t.out u (l+x) (m+y) (n+z) := by
      ext; simp only [out,r₁ u l m n hl hm hn]
    intro h
    have sf := q.dir_smooth hf s
    have sg := q.dir_smooth hg s
    have left := ih sf hg i j k hn (by
      intro b c d l m n e f' g' w
      rw [r₁ f _ _ _ (by omega) (by omega) (by omega)]
      exact h _ _ _ _ _ _ (by omega) (by omega) (by omega) w)
    have right (b c d l m n) (e : b+l=i) (f' : c+m=j) (g' : d+n=k) :
        P (t.raw f b c d * t.out (dir X g) l m n) := by
      rw [r₂ g _ _ _ (by omega) (by omega) (by omega)]
      exact h _ _ _ _ _ _ (by omega) (by omega) (by omega) (by unfold wt; omega)
    have rr := a.add (ih hf sg i j k hn (fun _ _ _ _ _ _ e f' g' _ => right _ _ _ _ _ _ e f' g'))
      (right i j k 0 0 0 rfl rfl rfl)
    rw [sub_add_cancel] at rr
    have eq := (t.eq (f := dir X (f*g)) (g := dir X f*g + f*dir X g)
      (fun _ hp => q.dir_mul hf hg _ hp) i j k).trans
      (t.add (f := dir X f*g) (g := f*dir X g) (sf.mul hg) (hf.mul sg) _ _ _)
    rw [r₂ (f*g) i j k le_rfl le_rfl le_rfl] at eq
    rw [r₁ f i j k le_rfl le_rfl le_rfl] at left
    apply a.congr (a.add left rr)
    filter_upwards [eq] with v hv
    simp only [Pi.sub_apply,Pi.add_apply,hv]
    ring

end Track

end

end QS.CoreZero.Cylinder
