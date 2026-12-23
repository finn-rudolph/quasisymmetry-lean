module

public import QS.Statements.AngularDefect
import QS.Proofs.AngularDefect
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! The scalar conclusions of `ResonantAzimuthal` on a band of zero phase speed. The `zero_speed`
clause of `AngularDefect` gives `dp = 0` and `dA = 0` on every leaf of zero speed. Since the
label is a submersion, the pairing profile has zero derivative there, so it is one constant
`c` on an open interval of zero speed, nonzero by `no_common_zero`. The decomposition then
reads `F K = c B`. -/

public section

namespace QS.ResonantBand

open Filter Topology Set
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}

/-- The pressure differential vanishes wherever the speed does (`AngularDefect`). -/
theorem fderiv_pressure_eq_zero (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {x : E3} (hx : x ∈ V) (ha : a (s x) = 0) : fderiv ℝ p x = 0 :=
  ((AngularDefect.proof.1 V B p s I hband hleaves Φ K Ψ A a hact).zero_speed x hx ha).2.1

/-- A nonzero gradient means a nonzero differential. -/
theorem fderiv_ne_zero_of_gradient_ne_zero {f : E3 → ℝ} {x : E3} (h : gradient f x ≠ 0) :
    fderiv ℝ f x ≠ 0 := by
  intro h0
  apply h
  simp [gradient, h0]

/-- The pairing profile has zero derivative at every regular label of zero speed. -/
theorem deriv_pairing_eq_zero (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {t : ℝ} (ht : t ∈ I) (ha : a t = 0) : deriv A t = 0 := by
  have hlab := hband.label
  obtain ⟨x, hx, rfl⟩ : t ∈ s '' V := hlab.image_eq ▸ ht
  have hzero := ((AngularDefect.proof.1 V B p s I hband hleaves Φ K Ψ A a hact).zero_speed
    x hx ha).1
  have hev : angularPairing B K =ᶠ[𝓝 x] A ∘ s :=
    eventually_of_mem (hlab.isOpen.mem_nhds hx) fun y hy => hact.pairing y hy
  have hA : HasDerivAt A (deriv A (s x)) (s x) :=
    ((hact.pairing_smooth.contDiffAt (hlab.interval_open.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt
  have hs : HasFDerivAt s (fderiv ℝ s x) x :=
    ((hlab.smooth.contDiffAt (hlab.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hA.comp_hasFDerivAt x hs
  rw [hev.fderiv_eq, hcomp.fderiv] at hzero
  rcases smul_eq_zero.mp hzero with h | h
  · exact h
  · exact absurd h (fderiv_ne_zero_of_gradient_ne_zero (hlab.regular x hx))

/-- On an open interval of zero speed the pairing is one nonzero constant. -/
theorem pairing_eq_const (hband : IsRegularBand V B p s I)
    (hleaves : HasAngularLeaves V B s I) (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {D : Set ℝ} (hD : IsBandInterval I D) (hzero : ∀ t ∈ D, a t = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ D, A t = c := by
  obtain ⟨hDI, hDopen, hDconn, t₀, ht₀⟩ := hD
  refine ⟨A t₀, ?_, fun t ht => ?_⟩
  · rcases hact.no_common_zero t₀ (hDI ht₀) with h | h
    · exact h
    · exact absurd (hzero t₀ ht₀) h
  · refine hDopen.is_const_of_deriv_eq_zero hDconn.isPreconnected
      ((hact.pairing_smooth.mono hDI).differentiableOn (by simp)) (fun u hu => ?_) ht ht₀
    exact deriv_pairing_eq_zero hband hleaves hact (hDI hu) (hzero u hu)

/-- At zero speed the decomposition is `F K = A B`. -/
theorem strength_smul_generator (hact : IsRegularAngularAction V B s I Φ K Ψ A a)
    {x : E3} (hx : x ∈ V) (ha : a (s x) = 0) : strengthSq B x • K x = A (s x) • B x := by
  rw [hact.decomposition x hx, ha, zero_smul, add_zero]

end QS.ResonantBand
