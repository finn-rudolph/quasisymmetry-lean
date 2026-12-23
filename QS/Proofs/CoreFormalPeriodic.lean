module

public import QS.Proofs.CoreFormalJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A longitudinal derivative satisfying a real homogeneous first order
equation vanishes. This will be used for the shear and for the defect jets. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube
open scoped ContDiff

variable (F : Tube)

/-- A single-valued angular primitive on the core. -/
def Exact (f : F.S) : Prop := ∃ w : F.S, ∀ x ∈ F.Γ, F.ev x f = F.ev x (F.D w)

theorem along {x : E3} (hx : x ∈ F.Γ) (f : F.S) (t : ℝ) :
    HasDerivAt (fun u => F.ev (circ F.o F.n x u) f)
      (F.ev (circ F.o F.n x t) (F.D f)) t := by
  have hy := F.sub (circ_mem F.circle hx t)
  rw [F.D_in hy]
  exact (F.diff f hy).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_circ F.circle.1 (perp_of_mem F.circle hx) t)

private theorem periodic_ode {g f a : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (f t) t) (he : g 0 = g (2 * Real.pi))
    (ha : Continuous a) (hf : ∀ t, HasDerivAt f (a t * f t) t) : f 0 = 0 := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_zero Real.two_pi_pos hc.continuousOn he
    (fun t _ => hg t)
  let H := fun t => Real.exp (-(∫ u in (0 : ℝ)..t, a u)) * f t
  have hd (t : ℝ) : HasDerivAt H 0 t := by
    have h := (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp.mul (hf t)
    convert h using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 s
  simpa [H, hs] using h

variable {F} {f b : F.S}

theorem Exact.kill (hf : F.Exact f) {c : ℝ} (hc : c ≠ 0) (a : F.S)
    (h : ∀ y ∈ F.Γ, c * F.ev y (F.D f) + F.ev y a * F.ev y f = 0)
    {x : E3} (hx : x ∈ F.Γ) : F.ev x f = 0 := by
  obtain ⟨g, hg⟩ := hf
  let γ := circ F.o F.n x
  have hγ : ∀ t, γ t ∈ F.Γ := circ_mem F.circle hx
  have ha : Continuous fun t => F.ev (γ t) a :=
    continuous_iff_continuousAt.2 fun t => (F.along hx a t).continuousAt
  have hzero : F.ev (γ 0) f = 0 := by
    refine periodic_ode (g := fun t => F.ev (γ t) g) (f := fun t => F.ev (γ t) f)
      (a := fun t => -(F.ev (γ t) a) / c) ?_ ?_ (ha.neg.div_const _) ?_
    · intro t
      rw [hg _ (hγ t)]
      exact F.along hx g t
    · have : γ (2 * Real.pi) = γ 0 := by simp [γ, circ]
      rw [this]
    · intro t
      have eq : -F.ev (γ t) a / c * F.ev (γ t) f = F.ev (γ t) (F.D f) := by
        field_simp
        linarith [h _ (hγ t)]
      rw [eq]
      exact F.along hx f t
  simpa only [γ, circ_zero] using hzero

theorem Exact.stationary (hf : F.Exact f) (h : ∀ y ∈ F.Γ, F.ev y (F.D f) = 0)
    {x : E3} (hx : x ∈ F.Γ) : F.ev x f = 0 :=
  hf.kill one_ne_zero 0 (fun y hy => by simp [h y hy]) hx

theorem Exact.mul (hf : F.Exact f) (hb : ∀ y ∈ F.Γ, F.ev y (F.D b) = 0) :
    F.Exact (b*f) := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨b*g, fun y hy => by simp [F.D_mul, hg y hy, hb y hy]⟩

end QS.CoreFormal.Tube
