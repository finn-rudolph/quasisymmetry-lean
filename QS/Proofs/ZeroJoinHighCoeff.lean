module

public import QS.Proofs.ZeroJoinHighRep
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth coefficient functions and their images in the differential ring.
The geometric condition uses actual X,T derivatives at a single point,
of arbitrary finite mixed order. -/

@[expose] public section

namespace QS.Meridian.High

open Filter Topology Set Fixed
open scoped ContDiff
noncomputable section

def jet (f : Meridian) (w : List Bool) (g : E3 → ℝ) : E3 → ℝ :=
  w.foldl (fun v i => along (if i then f.X else f.T) v) g

def Visible (f : Meridian) (x : E3) (g : E3 → ℝ) := ∃ w, jet f w g x ≠ 0

namespace Plane

structure Coeff (b : Plane) (x : b.Q) (g : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g b.U
  rep : b.Rep x (fun _ z => (g z : ℂ))

variable {b : Plane} {x y : b.Q} {f g : E3 → ℝ}

theorem complex_dir (hf : ContDiffOn ℝ ∞ f b.U) (i : Bool) :
    EqOn (dir (b.W i) (fun z => (f z : ℂ))) (fun z => ((along (b.W i) f z : ℝ) : ℂ)) b.U := by
  intro z hz
  have H := Complex.ofRealCLM.hasFDerivAt.comp z (b.reg.diff hf hz).hasFDerivAt
  change fderiv ℝ (Complex.ofRealCLM ∘ f) z _ = _
  rw [H.fderiv]
  rfl

theorem complex_lim (hf : ContDiffOn ℝ ∞ f b.U) :
    Tendsto (fun j => (f (b.x j) : ℂ)) atTop (𝓝 (f b.z : ℂ)) :=
  (Complex.continuous_ofReal.tendsto _).comp
    ((hf.continuousOn.continuousAt (b.reg.isOpen.mem_nhds b.center)).tendsto.comp b.tends)

theorem coefficient (hf : ContDiffOn ℝ ∞ f b.U) : ∃ x, b.Coeff x f := by
  let S := fun u : ℕ → E3 → ℂ => ∃ g : E3 → ℝ, ContDiffOn ℝ ∞ g b.U ∧
    u = fun _ z => (g z : ℂ)
  have h₁ : ∀ v, S v → ∀ j, ContDiffOn ℝ ∞ (v j) b.U := by
    rintro v ⟨g,hg,rfl⟩ _
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn hg
  have h₂ : ∀ v, S v → b.b.Mod (fun j => v j (b.x j)) := by
    rintro v ⟨g,hg,rfl⟩
    exact Size.Mod.of_lim b.b (complex_lim (b := b) hg)
  have h₃ : ∀ i v, S v → ∃ u, S u ∧ ∀ j, EqOn (dir (b.W i) (v j)) (u j) b.U := by
    rintro i v ⟨g,hg,rfl⟩
    exact ⟨_,⟨_,b.reg.smooth_along (b.smooth i) hg,rfl⟩,fun _ => complex_dir hg i⟩
  obtain ⟨x,hx⟩ := of_collection S h₁ h₂ h₃ (f := fun _ z => (f z : ℂ)) ⟨f,hf,rfl⟩
  exact ⟨x,hf,hx⟩

namespace Coeff

theorem congr (hx : b.Coeff x f) (he : EqOn f g b.U) : b.Coeff x g :=
  ⟨hx.smooth.congr he.symm,hx.rep.congr (fun _ _ h => congrArg Complex.ofReal (he h))⟩

theorem eq (hx : b.Coeff x f) (hy : b.Coeff y g) (he : EqOn f g b.U) : x = y :=
  (hx.congr he).rep.unique hy.rep

theorem zero : b.Coeff 0 0 := ⟨contDiffOn_const,Rep.zero.congr (by simp [EqOn])⟩
theorem one : b.Coeff 1 1 := ⟨contDiffOn_const,Rep.one.congr (by simp [EqOn])⟩

theorem add (hx : b.Coeff x f) (hy : b.Coeff y g) : b.Coeff (x+y) (f+g) :=
  ⟨hx.smooth.add hy.smooth,(hx.rep.add hy.rep).congr (by simp [EqOn])⟩

theorem sub (hx : b.Coeff x f) (hy : b.Coeff y g) : b.Coeff (x-y) (f-g) :=
  ⟨hx.smooth.sub hy.smooth,(hx.rep.sub hy.rep).congr (by simp [EqOn])⟩

theorem neg (hx : b.Coeff x f) : b.Coeff (-x) (-f) :=
  ⟨hx.smooth.neg,hx.rep.neg.congr (by simp [EqOn])⟩

theorem mul (hx : b.Coeff x f) (hy : b.Coeff y g) : b.Coeff (x*y) (f*g) :=
  ⟨hx.smooth.mul hy.smooth,(hx.rep.mul hy.rep).congr (by simp [EqOn])⟩

theorem sq (hx : b.Coeff x f) : b.Coeff (x^2) (f^2) := by
  rw [pow_two,pow_two]; exact hx.mul hx

theorem step (hx : b.Coeff x f) (i) : b.Coeff (b.meter.dq.d i x) (along (b.W i) f) :=
  ⟨b.reg.smooth_along (b.smooth i) hx.smooth,
    (hx.rep.deriv i).congr (fun _ => complex_dir hx.smooth i)⟩

theorem T (hx : b.Coeff x f) : b.Coeff (b.meter.dq.d false x) (along b.f.T f) := hx.step false
theorem X (hx : b.Coeff x f) : b.Coeff (b.meter.dq.d true x) (along b.f.X f) := hx.step true

private theorem limit (w : List Bool) {u : b.M} (hf : ContDiffOn ℝ ∞ f b.U)
    (hu : ∀ j, EqOn (b.atPoint u j) (fun z => (f z : ℂ)) b.U) :
    Tendsto (b.meter.E (b.meter.D.word w u)) atTop (𝓝 (jet b.f w f b.z : ℂ)) := by
  induction w generalizing u f with
  | nil => exact (complex_lim (b := b) hf).congr' (Eventually.of_forall fun j =>
      (hu j (b.inside j)).symm)
  | cons i w ih =>
    have he : jet b.f (i::w) f = jet b.f w (along (b.W i) f) := by cases i <;> rfl
    rw [he]
    refine ih (u := b.meter.D.d i u) (b.reg.smooth_along (b.smooth i) hf) ?_
    intro j z hz
    exact (b.dir_atPoint _ _ _ hz).trans
      ((d_congr b.reg.isOpen (hu j) (b.W i) hz).trans (complex_dir hf i hz))

theorem bounded (hx : b.Coeff x f) (t : b.meter.Parameter) : x ∈ t.scale.C := by
  obtain ⟨u,rfl,hu⟩ := hx.rep
  exact ⟨u,fun w => ⟨_,limit w hx.smooth hu⟩,rfl⟩

theorem good (hx : b.Coeff x f) (t : b.meter.Parameter) (hv : Visible b.f b.z f) :
    t.scale.good x := by
  obtain ⟨u,rfl,hu⟩ := hx.rep
  obtain ⟨w,hw⟩ := hv
  exact ⟨u,fun k => ⟨_,limit k hx.smooth hu⟩,
    ⟨w,_,Complex.ofReal_ne_zero.mpr hw,limit w hx.smooth hu⟩,rfl⟩

theorem good_val (hx : b.Coeff x f) (t : b.meter.Parameter) (hv : f b.z ≠ 0) :
    t.scale.good x := hx.good t ⟨[],hv⟩

end Coeff
end Plane
end
end QS.Meridian.High
