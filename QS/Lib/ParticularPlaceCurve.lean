module

public import QS.Defs.CurvaturePlaces
public import QS.Lib.TaylorFieldLaurent
public import QS.Lib.MomentFieldDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import QS.Lib.MomentFieldAlgebraic
import QS.Lib.MomentFieldPlace
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.Ring

/-! The complex field of an algebraic germ is stable under the arclength
derivative. Only the derivative of the distinguished generator needs to be
checked on the germ. No regularity of this derivative at other places is
assumed. -/

@[expose] public section

namespace QS.PressurePlace

open MomentField TaylorField Polynomial
open scoped LaurentSeries

noncomputable section

abbrev D := LaurentSeries.derivative ℂ (V := ℂ)
abbrev ii : ℂ⸨X⸩ := algebraMap ℂ ℂ⸨X⸩ Complex.I

theorem mapC (z : ℂ) : algebraMap ℂ ℂ⸨X⸩ z = HahnSeries.C z := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  rfl

theorem D_const (z : ℂ) : D (algebraMap ℂ ℂ⸨X⸩ z) = 0 := by
  rw [mapC]
  exact derivative_C _

theorem mapR (a : ℝ) :
    algebraMap ℝ ℂ⸨X⸩ a = algebraMap ℂ ℂ⸨X⸩ (a : ℂ) :=
  by
    rw [mapC, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    rfl

/-- Restriction of scalars, with the tower law made explicit. -/
def realField (F : IntermediateField ℂ ℂ⸨X⸩) : IntermediateField ℝ ℂ⸨X⸩ :=
  @IntermediateField.restrictScalars ℝ ℂ⸨X⸩ ℂ _ _ _ _ _ _ (IsScalarTower.of_algebraMap_eq mapR) F

theorem complexConst : IsComplexConstants D ii where
  deriv :=
    { add := fun _ _ => map_add D _ _
      mul := fun _ _ => derivative_mul _ _
      const := fun c => by rw [mapR, D_const] }
  I_sq := by rw [ii, ← map_pow, Complex.I_sq, map_neg, map_one]
  deriv_I := D_const _
  const f hf := by
    refine ⟨(f.coeff 0).re, (f.coeff 0).im, ?_⟩
    rw [mapR, mapR, ii, ← map_mul, ← map_add, Complex.re_add_im, mapC]
    exact (derivative_eq_zero_iff f).mp hf

theorem adjoin_C (S : Set ℂ⸨X⸩) :
    realField (IntermediateField.adjoin ℂ S) = IntermediateField.adjoin ℝ (insert ii S) := by
  apply le_antisymm
  · intro x hx
    change x ∈ IntermediateField.adjoin ℂ S at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
    | algebraMap z =>
      rw [← Complex.re_add_im z, map_add, map_mul, ← mapR, ← mapR]
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)))
    | add _ _ _ _ a b => exact add_mem a b
    | inv _ _ a => exact inv_mem a
    | mul _ _ _ _ a b => exact mul_mem a b
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin ℂ S) _
    · exact IntermediateField.subset_adjoin ℂ S hx

theorem mem_C {x : ℂ⸨X⸩} (hx : x ∈ IntermediateField.adjoin ℝ {ii}) :
    ∃ c : ℂ, algebraMap ℂ ℂ⸨X⸩ c = x := by
  have h : realField ⊥ =
      IntermediateField.adjoin ℝ {ii} := by
    simpa using adjoin_C ∅
  rw [← h] at hx
  exact hx

/-- A finite family of algebraic generators in ℂ((s)), one of which is
moving and has derivative in the field. -/
structure Curve (F : IntermediateField ℂ ℂ⸨X⸩) (k : F) : Prop where
  fg : ∃ S : Set ℂ⸨X⸩, S.Finite ∧ realField F = IntermediateField.adjoin ℝ S
  alg : ∀ f ∈ F, IsAlgebraic (IntermediateField.adjoin ℝ ({ii, (k : ℂ⸨X⸩)} : Set ℂ⸨X⸩)) f
  speed : D k ∈ F
  moves : D k ≠ 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k : F}

theorem curve_of_adjoin {S : Set ℂ⸨X⸩} (hS : S.Finite)
    (hF : F = IntermediateField.adjoin ℂ S)
    (ha : ∀ f ∈ S, IsAlgebraic (IntermediateField.adjoin ℂ {(k : ℂ⸨X⸩)}) f)
    (hD : D k ∈ F) (hm : D k ≠ 0) : Curve F k := by
  refine ⟨⟨insert ii S, hS.insert _, by rw [hF, adjoin_C]⟩, ?_, hD, hm⟩
  intro f hf
  rw [hF] at hf
  rw [← adjoin_C]
  let B := IntermediateField.adjoin ℂ {(k : ℂ⸨X⸩)}
  change IsAlgebraic B f
  have hle : IntermediateField.adjoin ℂ S ≤ (algebraicClosure B ℂ⸨X⸩).restrictScalars ℂ :=
    IntermediateField.adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (ha x hx)
  exact mem_algebraicClosure_iff.mp (hle hf)

namespace Curve

theorem closed (h : Curve F k) (f : ℂ⸨X⸩) (hf : f ∈ F) : D f ∈ F := by
  let L := realField F
  let B := IntermediateField.adjoin ℝ ({ii, (k : ℂ⸨X⸩)} : Set ℂ⸨X⸩)
  have hB : B ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | hz)
    · exact F.algebraMap_mem _
    · rw [Set.mem_singleton_iff.mp hz]
      exact k.property
  have hDB : ∀ b ∈ B, D b ∈ L := by
    intro b hb
    refine complexConst.deriv.deriv_mem_of_adjoin_le hB ?_ hb
    rintro z (rfl | hz)
    · rw [complexConst.deriv_I]
      exact zero_mem _
    · rw [Set.mem_singleton_iff.mp hz]
      exact h.speed
  let p := minpoly B f
  have hp : p.Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible (h.alg f hf).isIntegral)
  have he : aeval f p = 0 := minpoly.aeval _ _
  have hne := hp.aeval_derivative_ne_zero he
  have hd := complexConst.deriv.aeval_eq p f
  rw [he, complexConst.deriv.zero] at hd
  have hsum : p.sum (fun i c => D (c : ℂ⸨X⸩) * f ^ i) ∈ L :=
    L.sum_mem (fun i _ => mul_mem (hDB _ (p.coeff i).2) (pow_mem hf _))
  have hval : aeval f (derivative p) ∈ L := by
    rw [aeval_eq_sum_range]
    refine L.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hB ((derivative p).coeff i).2) (pow_mem hf _)
  rw [eq_div_iff hne |>.mpr (show D f * aeval f (derivative p) =
    -p.sum (fun i c => D (c : ℂ⸨X⸩) * f ^ i) by
      rw [mul_comm]; exact eq_neg_of_add_eq_zero_right hd.symm)]
  exact div_mem (neg_mem hsum) hval

/-- Arclength derivative, restricted to this field. -/
def diff (h : Curve F k) (x : F) : F := ⟨D x, h.closed _ x.property⟩

theorem coe_diff (h : Curve F k) (x : F) : (h.diff x : ℂ⸨X⸩) = D x := rfl

theorem diff_add (h : Curve F k) (x y : F) :
    h.diff (x + y) = h.diff x + h.diff y :=
  Subtype.ext (map_add D _ _)

theorem diff_mul (h : Curve F k) (x y : F) :
    h.diff (x * y) = h.diff x * y + x * h.diff y :=
  Subtype.ext (derivative_mul (x : ℂ⸨X⸩) y)

theorem diff_const (h : Curve F k) (c : ℂ) : h.diff (algebraMap ℂ F c) = 0 :=
  Subtype.ext (D_const _)

theorem diff_zero (h : Curve F k) : h.diff 0 = 0 := Subtype.ext (map_zero D)

theorem diff_sub (h : Curve F k) (x y : F) :
    h.diff (x - y) = h.diff x - h.diff y :=
  Subtype.ext (map_sub D _ _)

theorem diff_sq (h : Curve F k) (x : F) :
    h.diff (x ^ 2) = 2 * x * h.diff x :=
  Subtype.ext (complexConst.deriv.sq _)

theorem diff_k_ne (h : Curve F k) : h.diff k ≠ 0 := fun e => h.moves (congrArg Subtype.val e)

theorem eq_const (h : Curve F k) {x : F} (hx : h.diff x = 0) :
    ∃ c : ℂ, x = algebraMap ℂ F c := by
  refine ⟨(x : ℂ⸨X⸩).coeff 0, Subtype.ext ?_⟩
  change (x : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ _
  rw [mapC]
  exact (derivative_eq_zero_iff _).mp (congrArg Subtype.val hx)

end Curve

end

end QS.PressurePlace
