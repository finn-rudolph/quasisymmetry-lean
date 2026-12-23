module

public import QS.Proofs.FlatFrontierFixedCircuit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Differentiate linear rows before estimating their coefficients.
The two directions used here are the commuting chart derivatives. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar
open scoped ContDiff

def Near (f g : Field) : Prop := ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ m : ℝ, f (ψ,m) = g (ψ,m)

variable {f g h a : Field} {ε L : ℝ} {P R : Budget}

theorem Near.symm (he : Near f g) : Near g f :=
  he.mono (fun _ hx m => (hx m).symm)

theorem Near.trans (he : Near f g) (ht : Near g h) : Near f h :=
  (he.and ht).mono (fun _ hx m => (hx.1 m).trans (hx.2 m))

theorem Near.local_eq (he : Near f g) :
    ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ m : ℝ, f =ᶠ[𝓝 (ψ,m)] g := by
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  filter_upwards [Ioo_mem_nhdsGT hb] with ψ hψ
  intro m
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hψ)] with z hz
  exact h hz z.2

structure Direction (D : Field → Field) (v : Plane) : Prop where
  regular : ∀ {ε L : ℝ} {f : Field}, 0 < ε → SmoothPeriod ε L f → SmoothPeriod ε L (D f)
  value : ∀ {f : Field} {y : Plane}, DifferentiableAt ℝ f y → D f y = fderiv ℝ f y v

theorem md : Direction dm (0,1) :=
  ⟨fun _ h => h.lift.partialM ‹_›, dm_eq⟩

theorem xd : Direction chartX (1,0) :=
  ⟨fun _ h => h.lift.X ‹_›, chartX_eq⟩

namespace Direction

variable {D D' : Field → Field} {v w : Plane} (hd : Direction D v)
include hd

theorem comm_at (hd' : Direction D' w) {y} (hf : ContDiffAt ℝ ∞ f y) :
    D (D' f) y = D' (D f) y := by
  have ht := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he {A B : Field → Field} {p q : Plane} (ha : Direction A p) (hb : Direction B q) :
      A (B f) y = fderiv ℝ (fderiv ℝ f) y p q := by
    let T := ContinuousLinearMap.apply ℝ ℂ q
    have hg : B f =ᶠ[𝓝 y] T ∘ fderiv ℝ f := by
      filter_upwards [(contDiffAt_infty.mp hf 1).eventually (by simp)] with z hz
      exact hb.value (hz.differentiableAt (by simp))
    have hh := (T.comp_hasFDerivAt ht).congr_of_eventuallyEq hg
    rw [ha.value hh.differentiableAt,hh.fderiv]
    rfl
  rw [he hd hd',he hd' hd]
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem comm (hd' : Direction D' w) (hε : 0 < ε) (hf : SmoothPeriod ε L f) :
    Near (D (D' f)) (D' (D f)) := by
  filter_upwards [Ioc_mem_nhdsGT hε] with ψ hψ
  intro m
  exact hd.comm_at hd' (hf.smooth _ ⟨hψ.1.le,hψ.2⟩)

theorem congr (hε : 0 < ε) (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g)
    (he : Near f g) : Near (D f) (D g) := by
  filter_upwards [he.local_eq,Ioc_mem_nhdsGT hε] with ψ hs hψ
  intro m
  have hy : (ψ,m).1 ∈ Icc 0 ε := ⟨hψ.1.le,hψ.2⟩
  rw [hd.value ((hf.smooth _ hy).differentiableAt (by simp)),
    hd.value ((hg.smooth _ hy).differentiableAt (by simp)),(hs m).fderiv_eq]

theorem add (hε : 0 < ε) (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) :
    Near (D (f+g)) (D f + D g) := by
  filter_upwards [Ioc_mem_nhdsGT hε] with ψ hψ
  intro m
  have hy : (ψ,m).1 ∈ Icc 0 ε := ⟨hψ.1.le,hψ.2⟩
  have h₁ := (hf.smooth _ hy).differentiableAt (by simp)
  have h₂ := (hg.smooth _ hy).differentiableAt (by simp)
  rw [hd.value (h₁.add h₂),Pi.add_apply,hd.value h₁,hd.value h₂,fderiv_add h₁ h₂]
  rfl

theorem sub (hε : 0 < ε) (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) :
    Near (D (f-g)) (D f - D g) := by
  filter_upwards [Ioc_mem_nhdsGT hε] with ψ hψ
  intro m
  have hy : (ψ,m).1 ∈ Icc 0 ε := ⟨hψ.1.le,hψ.2⟩
  have h₁ := (hf.smooth _ hy).differentiableAt (by simp)
  have h₂ := (hg.smooth _ hy).differentiableAt (by simp)
  rw [hd.value (h₁.sub h₂),Pi.sub_apply,hd.value h₁,hd.value h₂,fderiv_sub h₁ h₂]
  rfl

theorem mul (hε : 0 < ε) (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) :
    Near (D (f*g)) (f * D g + D f * g) := by
  filter_upwards [Ioc_mem_nhdsGT hε] with ψ hψ
  intro m
  have hy : (ψ,m).1 ∈ Icc 0 ε := ⟨hψ.1.le,hψ.2⟩
  have h₁ := (hf.smooth _ hy).differentiableAt (by simp)
  have h₂ := (hg.smooth _ hy).differentiableAt (by simp)
  rw [hd.value (h₁.mul h₂),Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hd.value h₁,hd.value h₂,
    fderiv_mul h₁ h₂]
  simp [mul_comm]

end Direction

/-- A class of functions that absorbs finite linear combinations with smooth periodic
coefficients. The membership includes regularity, so we may pass to derivatives. -/
structure Linear (ε L : ℝ) (U : Field → Prop) : Prop where
  reg : ∀ {f}, U f → SmoothPeriod ε L f
  add : ∀ {f g}, U f → U g → U (f+g)
  sub : ∀ {f g}, U f → U g → U (f-g)
  mul : ∀ {f g}, SmoothPeriod ε L f → U g → U (f*g)
  replace : ∀ {f g}, U f → SmoothPeriod ε L g → Near g f → U g

def extend (U : Field → Prop) (D : Field → Field) : Field → Prop := fun f => U f ∧ U (D f)

theorem Linear.extend {U : Field → Prop} (hu : Linear ε L U) {D : Field → Field}
    {v : Plane} (hd : Direction D v) (hε : 0 < ε) : Linear ε L (extend U D) := by
  refine ⟨fun h => hu.reg h.1, ?_, ?_, ?_, ?_⟩
  · intro f g hf hg
    exact ⟨hu.add hf.1 hg.1,hu.replace (hu.add hf.2 hg.2)
      (hd.regular hε ((hu.reg hf.1).add (hu.reg hg.1))) (hd.add hε (hu.reg hf.1) (hu.reg hg.1))⟩
  · intro f g hf hg
    exact ⟨hu.sub hf.1 hg.1,hu.replace (hu.sub hf.2 hg.2)
      (hd.regular hε ((hu.reg hf.1).sub (hu.reg hg.1))) (hd.sub hε (hu.reg hf.1) (hu.reg hg.1))⟩
  · intro f g hf hg
    exact ⟨hu.mul hf hg.1,hu.replace (hu.add (hu.mul hf hg.2) (hu.mul (hd.regular hε hf) hg.1))
      (hd.regular hε (hf.mul (hu.reg hg.1))) (hd.mul hε hf (hu.reg hg.1))⟩
  · intro f g hf hg he
    exact ⟨hu.replace hf.1 hg he,hu.replace hf.2 (hd.regular hε hg)
      (hd.congr hε hg (hu.reg hf.1) he)⟩

def Basic (ε L : ℝ) (P : Budget) : Field → Prop := fun f => SmoothPeriod ε L f ∧ Est P f

theorem basic (hε : 0 < ε) (hL : 0 < L) (P : Budget) : Linear ε L (Basic ε L P) :=
  ⟨fun h => h.1, fun h k => ⟨h.1.add k.1,h.2.add k.2⟩,
   fun h k => ⟨h.1.sub k.1,h.2.sub k.2⟩, fun h k => ⟨h.mul k.1,k.2.mul h hε hL⟩,
   fun h k e => ⟨k,h.2.replace e⟩⟩

/-- A word of meridional and transverse derivatives, in order of application. -/
noncomputable def jet : List Bool → Field → Field
  | [], f => f
  | true :: w, f => jet w (dm f)
  | false :: w, f => jet w (chartX f)

def Error (P : Budget) (f : Field) : Prop := ∀ w, Est P (jet w f)

theorem Error.val {P : Budget} (h : Error P f) : Est P f := h []

theorem Error.partialM {P : Budget} (h : Error P f) : Error P (dm f) :=
  fun w => h (true :: w)

theorem Error.partialX {P : Budget} (h : Error P f) : Error P (chartX f) :=
  fun w => h (false :: w)

theorem Error.m {P : Budget} (h : Error P f) : Est P (dm f) := h.partialM.val

theorem Error.mm {P : Budget} (h : Error P f) : Est P (dm (dm f)) := h.partialM.m

theorem Error.X {P : Budget} (h : Error P f) : Est P (chartX f) := h.partialX.val

structure Accepts (ε L : ℝ) (P : Budget) (U : Field → Prop) : Prop extends Linear ε L U where
  error : ∀ {f}, SmoothPeriod ε L f → Error P f → U f

theorem Accepts.M {P : Budget} {U : Field → Prop} (hu : Accepts ε L P U) (hε : 0 < ε) :
    Accepts ε L P (extend U dm) :=
  ⟨hu.toLinear.extend md hε,fun hf he =>
    ⟨hu.error hf he,hu.error (md.regular hε hf) he.partialM⟩⟩

theorem Accepts.X {P : Budget} {U : Field → Prop} (hu : Accepts ε L P U) (hε : 0 < ε) :
    Accepts ε L P (extend U chartX) :=
  ⟨hu.toLinear.extend xd hε,fun hf he =>
    ⟨hu.error hf he,hu.error (xd.regular hε hf) he.partialX⟩⟩

end QS.FlatFixed
