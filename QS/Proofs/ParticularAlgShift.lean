module

public import QS.Proofs.ParticularAlgFrame
public import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

/-! Arclength differentiation of a weighted jet and its coefficient shift. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open HahnSeries LaurentSeries Pressure TrivSqZeroExt

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {K : IntermediateField ℂ F}
  {d : PressureData} {s : ℝ} {w : Frame d s F} {r : ℤ}

def pair (x y : F) : DualNumber F := ⟨x,y⟩

omit [Field F] [Algebra ℂ F] in
theorem fst_pair (x y : F) : (pair x y).fst = x := rfl
omit [Field F] [Algebra ℂ F] in
theorem snd_pair (x y : F) : (pair x y).snd = y := rfl

def factor (L : Derivation ℂ F F) (r : ℤ) (n : ℕ) (a : DualNumber F) : DualNumber F :=
  pair ((n:F) * a.fst) (-shift L (r-n) a.snd)

def jetD (L : Derivation ℂ F F) (r : ℤ) (v : F) (n : ℕ) (a : DualNumber F) : DualNumber F :=
  pair 1 v * factor L r n a

omit [Algebra ℂ F] in
theorem mon_coeff (i j : ℤ) (g : F⸨X⸩) : (mon F j * g).coeff i = g.coeff (i-j) := by
  conv_lhs => rw [← sub_add_cancel i j]
  rw [mon, coeff_single_mul_add, one_mul]

/-- The order-`r` coefficient is specified modulo the field of earlier coefficients. -/
structure Tangent (K : IntermediateField ℂ F) (r : ℤ) (f : F⸨X⸩) (a : DualNumber F) : Prop where
  pos : 0 < r
  reg : Regular f
  known : ∀ i, i < r → f.coeff i ∈ K
  base : f.coeff 0 = a.fst
  linear : f.coeff r - a.snd ∈ K

def Scaled (w : Frame d s F) (K : IntermediateField ℂ F) (r : ℤ) (n : ℕ)
    (f : Germ) (a : DualNumber F) :=
  ∃ h : Built d s f, Tangent K r (mon F n * w.φ ⟨f,h⟩) a

structure Earlier (w : Frame d s F) (K : IntermediateField ℂ F) (r : ℤ) : Prop where
  pos : 0 < r
  horizontal : ∀ a ∈ K, w.L a = 0
  known : ∀ i, i < r → Slots K w.X w.V w.U i

namespace Earlier

variable (h : Earlier w K r)
include h

theorem ik : Scaled w K r 0 (taylorAt d.k s)⁻¹ 0 := by
  refine ⟨.ik, ?_⟩
  rw [w.ik, mon, Nat.cast_zero, single_zero_one, one_mul]
  have hm := Over.lift (F := F) (B := K.toSubalgebra) w.κ⁻¹
  have hr : Regular (algebraMap ℂ F⸨X⸩ w.κ⁻¹) := Regular.regular_iff.mpr (val_const _)
  refine ⟨h.pos, fun i hi => ?_, fun i _ => ?_, ?_, ?_⟩
  · rw [mon_coeff, hr _ (by omega)]
  · rw [mon_coeff]
    exact hm _
  · rw [mon_coeff, hr _ (by decide), fst_zero]
  · rw [mon_coeff, snd_zero, sub_zero]
    exact hm _

end Earlier

end

end QS.ParticularAlg.Fast
