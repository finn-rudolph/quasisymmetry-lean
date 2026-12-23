module

public import QS.Proofs.FlatFrontierErrSlow
public import QS.Proofs.FlatFrontierRows
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Algebra of restrictions of smooth periodic functions to the closed
strip. Representatives are only used for differentiation and bounds.
Their derivatives agree at the ends too. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FlatFixed
open scoped ContDiff

structure Strip (d : FlatCollar) (ε : ℝ) : Prop where
  valid : d.Valid
  width : 0 < ε
  le : ε ≤ d.ε

namespace Strip

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε)

abbrev Pt (ε : ℝ) := {y : Plane // y.1 ∈ Icc 0 ε}

noncomputable section

def algebra (_s : Strip d ε) : Subring (Pt ε → ℂ) where
  carrier := {u | ∃ f : Field, SmoothPeriod ε d.L f ∧ ∀ y : Pt ε, f y = u y}
  zero_mem' := ⟨_,SmoothPeriod.const 0,fun _ => rfl⟩
  one_mem' := ⟨_,SmoothPeriod.const 1,fun _ => rfl⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,hf.add hg,fun y => congrArg₂ (· + ·) (hu y) (hv y)⟩
  mul_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,hf.mul hg,fun y => congrArg₂ (· * ·) (hu y) (hv y)⟩
  neg_mem' := by
    rintro u ⟨f,hf,hu⟩
    exact ⟨_,hf.neg,fun y => congrArg Neg.neg (hu y)⟩

abbrev C (s : Strip d ε) := ↥s.algebra

def name {f : Field} (hf : SmoothPeriod ε d.L f) : s.C :=
  ⟨fun y => f y, f,hf,fun _ => rfl⟩

def rep (a : s.C) : Field := Classical.choose a.property

theorem reg (a : s.C) : SmoothPeriod ε d.L (s.rep a) :=
  (Classical.choose_spec a.property).1

def ev (y : Plane) (hy : y.1 ∈ Icc 0 ε) : s.C →+* ℂ where
  toFun a := a.val ⟨y,hy⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem named {f : Field} (hf : SmoothPeriod ε d.L f) {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    s.ev y hy (s.name hf) = f y := rfl

theorem read (a : s.C) {y : Plane} (hy : y.1 ∈ Icc 0 ε) : s.rep a y = s.ev y hy a :=
  (Classical.choose_spec a.property).2 ⟨y,hy⟩

theorem ext {a b : s.C} (h : ∀ y : Plane, ∀ hy : y.1 ∈ Icc 0 ε, s.ev y hy a = s.ev y hy b) :
    a = b :=
  Subtype.ext (funext fun y => h y y.property)

theorem realize {f : Field} (hf : SmoothPeriod ε d.L f) {y : Plane} (hy : y.1 ∈ Ioo 0 ε) :
    s.rep (s.name hf) =ᶠ[𝓝 y] f := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy)] with z hz
  exact s.read _ (Ioo_subset_Icc_self hz)

theorem derivative {f : Field} (hf : SmoothPeriod ε d.L f) {y : Plane} (hy : y.1 ∈ Icc 0 ε)
    (v : Plane) : fderiv ℝ (s.rep (s.name hf)) y v = fderiv ℝ f y v := by
  have H : UniqueDiffOn ℝ (Icc 0 ε ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc s.width).prod uniqueDiffOn_univ
  have he := jets_on H (x := y) ⟨hy,trivial⟩ ((s.reg (s.name hf)).smooth _ hy) (hf.smooth _ hy)
    (fun z hz => s.read _ hz.1) 1
  simpa only [iteratedFDeriv_one_apply] using congrArg (fun A => A (fun _ : Fin 1 => v)) he

def const : ℂ →+* s.C where
  toFun z := s.name (SmoothPeriod.const z)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem read_const (z : ℂ) {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    s.ev y hy (s.const z) = z := rfl

end

end Strip
end QS.FrontierRows
