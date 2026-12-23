module

public import QS.Proofs.CoreZeroReorder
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

/-! Sample all spatial jets along the sequence. The amplitude is common to an entire orbit. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


structure Track (q : Basis) where
  point : Index → Pair
  mem : ∀ᶠ v in sweep, point v ∈ q.U
  scale : ℕ → ℝ

namespace Track

variable {q : Basis} (t : Track q) {f g : Field}

def raw (f : Field) : Series := fun i j k v => q.jet f i j k (t.point v)

def out (f : Field) : Series := fun i j k v => t.scale v.1 * t.raw f i j k v

def J (f : Field) : Grid := fun i j k => shadow (t.out f i j k)

theorem eq (e : EqOn f g q.U) (i j k) : t.out f i j k =ᶠ[sweep] t.out g i j k := by
  filter_upwards [t.mem] with v hv
  simp only [out,raw,q.jet_eq e i j k hv]

theorem add (hf : q.Smooth f) (hg : q.Smooth g) (i j k) :
    t.out (f+g) i j k =ᶠ[sweep] t.out f i j k + t.out g i j k := by
  filter_upwards [t.mem] with v hv
  simp only [out,raw,q.jet_add hf hg i j k hv,Pi.add_apply,mul_add]

theorem J_eq (e : EqOn f g q.U) (i j k) : t.J f i j k = t.J g i j k :=
  shadow_congr (t.eq e i j k)

theorem J_add (hf : q.Smooth f) (hg : q.Smooth g) (i j k) :
    t.J (f+g) i j k = t.J f i j k + t.J g i j k :=
  (shadow_congr (t.add hf hg i j k)).trans (map_add shadow _ _)

theorem J_zero (i j k) : t.J 0 i j k = 0 := by
  have e : t.out 0 i j k = 0 := by ext; simp [out,raw,q.jet_zero]
  rw [J,e,map_zero]

theorem J_D (f : Field) (i j k) : t.J (dir q.D f) i j k = t.J f i j (k+1) := by
  unfold J out raw
  rw [q.innerD]

theorem J_Y (hf : q.Smooth f) (i j k) : t.J (dir q.Y f) i j k = t.J f i (j+1) k := by
  apply shadow_congr
  filter_upwards [t.mem] with v hv
  simp only [out,raw,q.jetY hf i j k hv]

theorem out_X (hf : q.Smooth f) (i j k) :
    t.out (dir q.X f) i j k =ᶠ[sweep] t.out f (i+1) j k - j • t.out f i j k := by
  filter_upwards [t.mem] with v hv
  simp only [out,raw,q.jetX hf i j k hv,Pi.sub_apply,Pi.smul_apply]
  rw [nsmul_eq_mul]
  ring

theorem J_X (hf : q.Smooth f) (i j k) :
    t.J (dir q.X f) i j k = t.J f (i+1) j k - j * t.J f i j k := by
  unfold J
  rw [shadow_congr (t.out_X hf i j k),map_sub,map_nsmul,nsmul_eq_mul]

end Track

end

end QS.CoreZero.Cylinder
