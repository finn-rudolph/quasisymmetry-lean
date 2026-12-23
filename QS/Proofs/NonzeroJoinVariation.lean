module

public import QS.Defs.AngularAction
public import QS.Proofs.NonzeroJoinGeometry
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The only use of strength variation in `NonzeroPairingJoin` (`statements/NonzeroPairingJoin.md`):
on a regular leaf whose pairing is nonzero there is a whole `K` orbit on which
`⟪B × ∇F, ∇s⟫ ≠ 0`.

* `exists_tangent_variation`: the nonconstant waveform of the leaf's primitive representation
  gives a point and a tangent vector `z` with `dF(z) ≠ 0`.
* `tangent_variation_flow`: the action preserves `s` and `F`, so its differential carries such a
  vector to one at every point of the orbit.
* `transverse_of_tangent_variation`: `dF` kills `K` and `A ≠ 0`, so `dF` cannot vanish on the
  tangent direction `∇s × B`; that is `⟪B × ∇F, ∇s⟫ ≠ 0`. -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology Set
open scoped ContDiff

/-- A nonconstant waveform: some tangent direction of the leaf changes the strength. -/
theorem exists_tangent_variation {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I) {t : ℝ} (ht : t ∈ I) :
    ∃ x ∈ leaf V s t, ∃ z : E3, fderiv ℝ s x z = 0 ∧ fderiv ℝ (strengthSq B) x z ≠ 0 := by
  obtain ⟨X, M, N, b, hchart, hcop, -, ⟨u₀, v₀, hne⟩, hb⟩ := angles t ht
  have hV := band.label.isOpen
  have hXV : ∀ u, X u ∈ V ∧ s (X u) = t := fun u => by
    have : X u ∈ Set.range X := ⟨u, rfl⟩
    rw [hchart.range_eq] at this
    exact this
  have hXd : Differentiable ℝ X := hchart.contDiff.differentiable (by simp)
  have hBd : ∀ x ∈ V, DifferentiableAt ℝ B x := fun x hx =>
    (band.equilibrium.field_smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  have hFd : ∀ x ∈ V, DifferentiableAt ℝ (strengthSq B) x := fun x hx =>
    (hBd x hx).norm_sq ℝ
  have hsd : ∀ x ∈ V, DifferentiableAt ℝ s x := fun x hx =>
    (band.label.smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  -- the phase is onto, so the waveform is nonnegative
  have hMN : M ≠ 0 ∨ N ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hcop
    simp at hcop
  have hsurj : ∀ r : ℝ, ∃ u : ℝ × ℝ, (M : ℝ) * u.1 - (N : ℝ) * u.2 = r := by
    intro r
    rcases hMN with hM | hN
    · refine ⟨(r / M, 0), ?_⟩
      have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      field_simp
      ring
    · refine ⟨(0, -r / N), ?_⟩
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
      field_simp
      ring
  have hbnn : ∀ r, 0 ≤ b r := fun r => by
    obtain ⟨u, hu⟩ := hsurj r
    rw [← hu, ← hb u]
    exact norm_nonneg _
  set G : ℝ × ℝ → ℝ := strengthSq B ∘ X with hG
  have hGval : ∀ u, G u = b ((M : ℝ) * u.1 - (N : ℝ) * u.2) ^ 2 := fun u => by
    simp only [hG, Function.comp, strengthSq, hb u]
  obtain ⟨u₁, hu₁⟩ := hsurj u₀
  obtain ⟨u₂, hu₂⟩ := hsurj v₀
  have hGne : G u₁ ≠ G u₂ := by
    rw [hGval, hGval, hu₁, hu₂]
    exact fun h => hne ((sq_eq_sq₀ (hbnn _) (hbnn _)).mp h)
  have hGd : Differentiable ℝ G := fun u => (hFd _ (hXV u).1).comp u (hXd u)
  by_contra hcon
  push Not at hcon
  apply hGne
  refine is_const_of_fderiv_eq_zero hGd (fun u => ?_) u₁ u₂
  refine ContinuousLinearMap.ext fun w => ?_
  have hsX : s ∘ X = fun _ => t := funext fun u => (hXV u).2
  have hs0 : fderiv ℝ s (X u) (fderiv ℝ X u w) = 0 := by
    have h1 := fderiv_comp u (hsd _ (hXV u).1) (hXd u)
    have h0 : fderiv ℝ (fun _ : ℝ × ℝ => t) u = 0 := by simp
    rw [hsX, h0] at h1
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h1
    simpa using this.symm
  rw [hG, fderiv_comp u (hFd _ (hXV u).1) (hXd u)]
  simpa using hcon (X u) ⟨(hXV u).1, (hXV u).2⟩ _ hs0

/-- The action carries a tangent vector along which the strength varies to such a vector at every
point of the orbit, since it preserves `s` and `F`. -/
theorem tangent_variation_flow {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {x : E3} (hx : x ∈ V) {z : E3}
    (hz : fderiv ℝ s x z = 0) (hF : fderiv ℝ (strengthSq B) x z ≠ 0) (w : ℝ) :
    ∃ z' : E3, fderiv ℝ s (Φ w x) z' = 0 ∧ fderiv ℝ (strengthSq B) (Φ w x) z' ≠ 0 := by
  have hV := band.label.isOpen
  have hy : Φ w x ∈ V := (act.action.image_eq w) ▸ mem_image_of_mem _ hx
  have hΦd : DifferentiableAt ℝ (Φ w) x :=
    ((contDiffOn_flow_slice act.action w).differentiableOn (by simp)).differentiableAt
      (hV.mem_nhds hx)
  have hsd : DifferentiableAt ℝ s (Φ w x) :=
    (band.label.smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hy)
  have hFd : DifferentiableAt ℝ (strengthSq B) (Φ w x) :=
    ((band.equilibrium.field_smooth.differentiableOn (by simp)).differentiableAt
      (hV.mem_nhds hy)).norm_sq ℝ
  have hs : fderiv ℝ (s ∘ Φ w) x = fderiv ℝ s x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hV.mem_nhds hx] with y hy
    exact act.label_invariant y hy w
  have hF' : fderiv ℝ (strengthSq B ∘ Φ w) x = fderiv ℝ (strengthSq B) x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hV.mem_nhds hx] with y hy
    exact act.strength_invariant y hy w
  rw [fderiv_comp x hsd hΦd] at hs
  rw [fderiv_comp x hFd hΦd] at hF'
  refine ⟨fderiv ℝ (Φ w) x z, ?_, ?_⟩
  · have := congrArg (fun L : E3 →L[ℝ] ℝ => L z) hs
    simpa [hz] using this
  · have := congrArg (fun L : E3 →L[ℝ] ℝ => L z) hF'
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at this
    rw [this]
    exact hF

/-- The Gram determinant of `(g, n, b)` against `(z, n, b)`. -/
theorem gram_cross (g z n b : E3) :
    inner ℝ g (cross n b) * inner ℝ z (cross n b) =
      inner ℝ n n * inner ℝ b b * inner ℝ g z - inner ℝ g z * inner ℝ n b ^ 2 -
        inner ℝ g n * inner ℝ n z * inner ℝ b b + inner ℝ g n * inner ℝ n b * inner ℝ b z +
        inner ℝ g b * inner ℝ n z * inner ℝ b n - inner ℝ g b * inner ℝ n n * inner ℝ b z := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- The scalar triple product in the form used below. -/
theorem inner_cross_cycle (b g n : E3) :
    inner ℝ (cross b g) n = inner ℝ g (cross n b) := by
  simp only [inner_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two]
  ring

/-- At a point with `A ≠ 0` and a tangent direction changing the strength, the binormal of the
field line is transverse to the leaf: `⟪B × ∇F, ∇s⟫ ≠ 0`. -/
theorem transverse_of_tangent_variation {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} (band : IsRegularBand V B p s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {x : E3} (hx : x ∈ V)
    (hA : A (s x) ≠ 0) {z : E3} (hz : fderiv ℝ s x z = 0)
    (hF : fderiv ℝ (strengthSq B) x z ≠ 0) :
    inner ℝ (cross (B x) (gradient (strengthSq B) x)) (gradient s x) ≠ 0 := by
  set b := B x
  set n := gradient s x
  set g := gradient (strengthSq B) x
  have hb : b ≠ 0 := band.equilibrium.nonzero x hx
  have hn : n ≠ 0 := band.label.regular x hx
  have hbn : inner ℝ b n = 0 := band.label.tangent x hx
  have hnb : inner ℝ n b = 0 := by rw [real_inner_comm]; exact hbn
  have hnz : inner ℝ n z = 0 := by rw [← fderiv_eq_inner_gradient]; exact hz
  have hgz : inner ℝ g z ≠ 0 := by rw [← fderiv_eq_inner_gradient]; exact hF
  have hgK : inner ℝ g (K x) = 0 := by
    rw [← fderiv_eq_inner_gradient]; exact act.strength_deriv x hx
  intro hQ
  have hgm : inner ℝ g (cross n b) = 0 := by rw [← inner_cross_cycle]; exact hQ
  have hgb : inner ℝ g b = 0 := by
    have hdec := congrArg (fun y => inner ℝ g y) (act.decomposition x hx)
    simp only [inner_smul_right, inner_add_right, hgK, mul_zero] at hdec
    rw [← hgm] at hdec
    have : A (s x) * inner ℝ g b = 0 := by
      have h2 : a (s x) * inner ℝ g (cross n b) = 0 := by rw [hgm, mul_zero]
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hA
    · exact h
  have key := gram_cross g z n b
  rw [hgm, hnb, hbn, hnz, hgb] at key
  have hprod : inner ℝ n n * inner ℝ b b * inner ℝ g z = 0 := by linarith
  have hnn : inner ℝ n n ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have hbb : inner ℝ b b ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  exact hgz ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hnn hbb))

/-- On a regular leaf with nonzero pairing there is a whole `K` orbit on which the binormal is
transverse to the leaves. -/
theorem exists_transverse_orbit {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (band : IsRegularBand V B p s I) (angles : HasAngularLeaves V B s I)
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ}
    (act : IsRegularAngularAction V B s I Φ K Ψ A a) {t : ℝ} (ht : t ∈ I) (hA : A t ≠ 0) :
    ∃ x₀ ∈ leaf V s t, ∀ w : ℝ,
      inner ℝ (cross (B (Φ w x₀)) (gradient (strengthSq B) (Φ w x₀))) (gradient s (Φ w x₀)) ≠
        0 := by
  obtain ⟨x₀, hx₀, z, hz, hF⟩ := exists_tangent_variation band angles ht
  refine ⟨x₀, hx₀, fun w => ?_⟩
  obtain ⟨z', hz', hF'⟩ := tangent_variation_flow band act hx₀.1 hz hF w
  have hy : Φ w x₀ ∈ V := (act.action.image_eq w) ▸ mem_image_of_mem _ hx₀.1
  have hsy : s (Φ w x₀) = t := by rw [act.label_invariant x₀ hx₀.1 w, hx₀.2]
  exact transverse_of_tangent_variation band act hy (hsy ▸ hA) hz' hF'

end NonzeroJoin

end QS
