module

public import QS.Proofs.InnerShift
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import QS.Proofs.AxialStrengthCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic

/-! # Coordinates around the innermost line (step C5.4)

Let `σ` run through the line `G` with period `L`. The map
`E(φ, ζ) = F(ζ, σ(φ))` of step C5.4 is analytic on `ℝ × {|ζ| < ε}` and
satisfies `c(E(φ, ζ)) = ζ`. Its derivative is invertible, and
`E(φ, ζ) = E(φ', ζ')` exactly when `ζ = ζ'` and `φ - φ'` is a multiple of
`L`: the coordinates `u, v` recover `ζ`, and the map `R` recovers the point
of the line.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology Metric Analytic

/-- The parameter domain `ℝ × {|ζ| < ε}`. -/
def cylinder (ε : ℝ) : Set (ℝ × ℂ) := {z | ‖z.2‖ < ε}

/-- The parameter domain is open. -/
theorem open_cylinder (ε : ℝ) : IsOpen (cylinder ε) :=
  isOpen_lt continuous_snd.norm continuous_const

/-- Coordinates `E(φ, ζ)` around the line `G`: analytic with invertible
derivative on `ℝ × {|ζ| < ε}`, injective up to the period `L` in `φ`, with
`E(·, 0)` running through `G` and `w(E(φ, ζ)) = |ζ|²`. -/
structure Tube (U G : Set E3) (w : E3 → ℝ) (E : ℝ × ℂ → E3) (L ε : ℝ) : Prop where
  pos : 0 < ε
  period : 0 < L
  an : AnalyticOnNhd ℝ E (cylinder ε)
  mem : MapsTo E (cylinder ε) U
  bij : ∀ z ∈ cylinder ε, Function.Bijective (fderiv ℝ E z)
  fibre : ∀ z ∈ cylinder ε, ∀ y ∈ cylinder ε, E z = E y ↔
    z.2 = y.2 ∧ ∃ k : ℤ, z.1 - y.1 = k * L
  axis : range (fun t => E (t,0)) = G
  radius : ∀ z ∈ cylinder ε, w (E z) = ‖z.2‖ ^ 2

variable {U Γ G : Set E3} {B : E3 → E3} {p s u v b T w : E3 → ℝ}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {E : ℝ × ℂ → E3} {γ : ℝ → E3} {L ε : ℝ}

private theorem nonsingular {R : E3 → E3} {z : ℝ × ℂ} (ha : AnalyticAt ℝ E z)
    (hu : AnalyticAt ℝ u (E z)) (hv : AnalyticAt ℝ v (E z))
    (hr : AnalyticAt ℝ R (E z)) (hg : HasDerivAt γ (deriv γ z.1) z.1)
    (hn : deriv γ z.1 ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, u (E y) = y.2.re ∧ v (E y) = y.2.im ∧ R (E y) = γ y.1) :
    Function.Bijective (fderiv ℝ E z) := by
  have du := hu.differentiableAt.hasFDerivAt.comp z ha.differentiableAt.hasFDerivAt
  have dv := hv.differentiableAt.hasFDerivAt.comp z ha.differentiableAt.hasFDerivAt
  have dr := hr.differentiableAt.hasFDerivAt.comp z ha.differentiableAt.hasFDerivAt
  have eq1 := du.unique ((Complex.reCLM.hasFDerivAt.comp z hasFDerivAt_snd).congr_of_eventuallyEq
    (he.mono fun _ h => h.1))
  have eq2 := dv.unique ((Complex.imCLM.hasFDerivAt.comp z hasFDerivAt_snd).congr_of_eventuallyEq
    (he.mono fun _ h => h.2.1))
  have eq3 := dr.unique ((hg.hasFDerivAt.comp z hasFDerivAt_fst).congr_of_eventuallyEq
    (he.mono fun _ h => h.2.2))
  have hi : Function.Injective (fderiv ℝ E z) := by
    intro a b hab
    have H {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {A : E3 →L[ℝ] F} {D : (ℝ × ℂ) →L[ℝ] F}
        (eq : A.comp (fderiv ℝ E z) = D) : D a = D b := by
      rw [← eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
    exact Prod.ext (smul_left_injective ℝ hn (H eq3)) (Complex.ext (H eq1) (H eq2))
  have hd : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E3 := by
    simp [E3,Module.finrank_prod,Complex.finrank_real_complex]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

/-- Step C5.4. Around a closed line on which a pair of Fourier coordinates
vanishes with nonzero Jacobian there are tube coordinates, in which
`u² + v²` is the squared radius. -/
theorem tube (d : ClosedData U Γ B p s I T c) (hG : IsMagneticAxis U G B)
    (q : Pair U Γ B s I u v b) (h : ∀ x ∈ G, u x = 0 ∧ v x = 0 ∧ jac B u v x ≠ 0) :
    ∃ E L ε, Tube U G (rad u v) E L ε := by
  obtain ⟨ε,hε,F,R,h0,hs⟩ := lifts q d.eq.equilibrium.isOpen d.an
    (Analytic.isCompact_axis hG) hG.1 h (q.jac_inv d).1
  obtain ⟨hu,γ,L,hγ,rfl,hg⟩ := hG
  have hd (t) := (hγ.contDiff.differentiable one_ne_zero t).hasDerivAt
  obtain ⟨φ,hφ⟩ := magnetic_flow d.eq d.an
  have han (t : ℝ) : AnalyticAt ℝ γ t := by
    have hφγ : γ = fun r => φ (r,γ 0) := by
      funext r
      exact (hφ.unique (hu (mem_range_self 0)) (fun s => hu (mem_range_self s))
        (fun s => by rw [← hg]; exact hd s) rfl r).symm
    have a : AnalyticAt ℝ (fun r => φ (r,γ 0)) t :=
      (hφ.analytic (hu (mem_range_self 0)) t).comp (f := fun r => (r,γ 0))
        (analyticAt_id.prod analyticAt_const)
    exact hφγ.symm ▸ a
  let E := fun z : ℝ × ℂ => F (z.2,γ z.1)
  have he (z) (hz : z ∈ cylinder ε) := hs _ (mem_range_self (f := γ) z.1) z.2 hz
  have an : AnalyticOnNhd ℝ E (cylinder ε) := fun z hz =>
    (he z hz).1.comp (f := fun p : ℝ × ℂ => (p.2,γ p.1))
      (analyticAt_snd.prod ((han z.1).comp analyticAt_fst))
  have mem : MapsTo E (cylinder ε) U := fun _ hz => (he _ hz).2.1
  have coords (z) (hz : z ∈ cylinder ε) :
      u (E z) = z.2.re ∧ v (E z) = z.2.im ∧ R (E z) = γ z.1 :=
    ⟨(he _ hz).2.2.1,(he _ hz).2.2.2.1,(he _ hz).2.2.2.2.2⟩
  refine ⟨E,L,ε,hε,hγ.period_pos,an,mem,?_,?_,?_,?_⟩
  · intro z hz
    exact nonsingular (an z hz) (q.left _ (mem hz)) (q.right _ (mem hz)) (he z hz).2.2.2.2.1
      (hd _) (hγ.deriv_ne_zero _) (((open_cylinder ε).eventually_mem hz).mono coords)
  · intro z hz y hy
    obtain ⟨zu,zv,zr⟩ := coords z hz
    obtain ⟨yu,yv,yr⟩ := coords y hy
    constructor
    · intro heq
      rw [heq,yu] at zu
      rw [heq,yv] at zv
      rw [heq,yr] at zr
      exact ⟨Complex.ext zu.symm zv.symm,Axial.closedCurve_exists_int_of_eq hγ zr.symm⟩
    · rintro ⟨hz',k,hk⟩
      have hh := hγ.periodic.sub_zsmul_eq (x := z.1) k
      rw [zsmul_eq_mul, ← hk, sub_sub_cancel] at hh
      unfold E
      rw [hz',hh]
  · have eq : (fun t => E (t,0)) = γ := funext fun _ => h0 _ (mem_range_self _)
    rw [eq]
  · intro z hz
    rw [rad, (coords z hz).1, (coords z hz).2.1, Complex.sq_norm, Complex.normSq_apply, sq, sq]

namespace Tube

variable (h : Tube U G w E L ε)
include h

/-- The coordinates map open sets to open sets. -/
theorem open_image {S : Set (ℝ × ℂ)} (ho : IsOpen S) (hs : S ⊆ cylinder ε) :
    IsOpen (E '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [← (h.an z (hs hz)).hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (h.bij z (hs hz)).2)]
  exact image_mem_map (ho.mem_nhds hz)

/-- Every point of the tube has a longitude in `[0, L]`. -/
theorem reduce (z : ℝ × ℂ) (hz : z ∈ cylinder ε) :
    ∃ t ∈ Icc 0 L, E (t,z.2) = E z := by
  have hp : Function.Periodic (fun t => E (t,z.2)) L := by
    intro t
    exact (h.fibre _ (show (t+L,z.2) ∈ cylinder ε from hz) (t,z.2) hz).mpr
      ⟨rfl,1,by simp⟩
  have he := hp.image_Icc h.period 0
  rw [zero_add] at he
  exact he.symm.subset (show E z ∈ range (fun t => E (t,z.2)) from mem_range_self z.1)

end Tube
end QS.Inner
