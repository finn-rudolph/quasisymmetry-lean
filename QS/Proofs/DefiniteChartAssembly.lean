module

public import QS.Proofs.DefiniteChartForms
public import QS.Proofs.DefiniteChartPrimitive
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Assemble the local disk at the original physical scales. -/

public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk PrimitiveRank
open scoped ContDiff Topology

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
  {x : E3} {X : ℝ × ℝ × ℝ → E3}
  {c r δ : ℝ} {G P Q H : ℝ → ℝ} {q₀ j L : ℝ × ℝ → ℝ} {Z T V : ℝ × ℝ → ℝ × ℝ}

theorem pull_field (hm : MorseData U Γ B p Φ K Ψ Ψ₀ x X c G P)
    (hp : HasHamiltonianProjection B K Ψ X q₀ j Z)
    (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ) (hsub : disc r ⊆ orbitDisk)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ tube δ) :
    boozerField B (X (pull L V y)) =
      Q (ψ (V y.2)) • fderiv ℝ (X ∘ pull L V) y (1,(c / H (ψ (V y.2))) • R y.2) := by
  have hz := hsub (hv.maps hy.2)
  have hdX := product_differentiableAt hm.prod (u := pull L V y) hz
  have hd := ((smooth_pull h hv).contDiffAt ((open_tube _).mem_nhds hy)).differentiableAt
    (by simp)
  rw [fderiv_comp _ hdX hd, ContinuousLinearMap.comp_apply, ← map_smul, pull_velocity h hv hy]
  exact (hp.field _ hz (pull L V y).1).trans (by rw [hm.projected hp hz]; rfl)

theorem build_chart (hm : MorseData U Γ B p Φ K Ψ Ψ₀ x X c G P)
    (hp : HasHamiltonianProjection B K Ψ X q₀ j Z)
    (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ) (hδ : 0 < δ)
    (hsub : disc r ⊆ disc (1/2)) :
    ∃ d Q', FieldChart U Γ B p Φ K Ψ d Q' := by
  obtain ⟨u, hu, huMap, he⟩ := inverse_radius h hv
  have hum : MapsTo u (Ico 0 δ) (Ico 0 (1/2)) := by
    intro t ht
    have ha := axis_mem ht
    have e := he _ ha
    rw [psi_sqrt ht.1] at e
    rw [e]
    exact mem_flux (hsub (hv.maps ha))
  rw [disc_half] at hsub
  have hmap : MapsTo (pull L V) (tube δ) solidCover := fun _ hy => hsub (hv.maps hy.2)
  let d : BoozerDisk := {
    δ := δ
    g := 1
    X := X ∘ pull L V
    b := 0
    β := 0
    G := G ∘ u
    I := 0
    J := 0
    omega := fun t => c / H (u t)
    pPhys := P ∘ u }
  have hnn : ∀ t ∈ Ico 0 δ, H (u t) ≠ 0 := fun _ ht => (h.pos_H _ (huMap ht)).ne'
  refine ⟨d, Q ∘ u, rfl, hδ, hm.prod.smooth.comp (smooth_pull h hv) hmap, ?_, ?_, ?_, ?_,
    h.smooth_Q.comp hu huMap, hm.smooth_G.comp hu hum,
    contDiffOn_const.div (h.smooth_H.comp hu huMap) hnn, hm.smooth_P.comp hu hum,
    fun _ ht => h.ne_Q _ (huMap ht), fun _ ht => div_ne_zero hm.ne (hnn _ ht),
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact product_mem hm.prod (hmap hy)
  · intro y hy w hw
    change X (pull L V y) = X (pull L V w) ↔ _
    rw [hm.prod.fibers _ (hmap hy) _ (hmap hw), pull_fibers hv L hy hw]
    simp only [SameAngle, period, d, mul_one]
  · change X ((0 : ℝ) - L (V 0), V 0) ∈ Γ
    rw [hv.zero, h.L_zero, sub_zero]
    exact hm.prod.base.symm ▸ hm.core
  · intro z hz l t
    change X (l + 1 * t - L (V z),V z) = Φ t (X (l - L (V z),V z))
    rw [one_mul, add_sub_right_comm, hm.prod.equivariant _ (hsub (hv.maps hz))]
  · intro y hy
    change p (X (pull L V y)) = P (u (ψ y.2))
    rw [he _ hy.2]
    exact hm.pressure _ (hsub (hv.maps hy.2)) _
  · intro y hy
    change angularPairing B K (X (pull L V y)) = G (u (ψ y.2))
    rw [he _ hy.2]
    exact hm.pairing _ (hsub (hv.maps hy.2)) _
  · intro y hy
    rw [W_eq]
    change boozerField B (X (pull L V y)) =
      Q (u (ψ y.2)) • fderiv ℝ (X ∘ pull L V) y (1,(c / H (u (ψ y.2))) • R y.2)
    rw [he _ hy.2]
    exact pull_field hm hp h hv hsub hy
  · intro y hy hz
    change _ = c / H (u (ψ y.2)) * q y.2
    rw [he _ hy.2]
    exact pull_primitive hm h hv hsub hy hz

theorem MorseData.chart (hm : MorseData U Γ B p Φ K Ψ Ψ₀ x X c G P)
    (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀) :
    ∃ d : BoozerDisk, IsBoozerChart U Γ B p Φ d := by
  obtain ⟨q₀,j,Z,hp,h0⟩ := hamiltonianProjection_of hF hC hm.core hm.prod
  have hs : ContDiffOn ℝ ∞ q₀ (disc (1/2)) := by rw [disc_half]; exact hp.speed_smooth
  have hj : ContDiffOn ℝ ∞ j (disc (1/2)) := by rw [disc_half]; exact hp.density_smooth
  have hn : ∀ z ∈ disc (1/2), j z ≠ 0 := by rw [disc_half]; exact hp.nonzero
  have hq : q₀ 0 ≠ 0 := h0.trans_ne (inv_ne_zero hC.pairing_pos.ne')
  obtain ⟨r,H,Q,T,L,hsub,h⟩ := exists_straight hm.ne (by norm_num) hs hj hn hq
  obtain ⟨δ,V,hδ,hv⟩ := exists_inverse h.pos h.smooth_T h.T_zero h.inj
  obtain ⟨d,q',hd⟩ := build_chart hm hp h hv hδ hsub
  exact hd.finish hF hC

end QS.DefiniteDisk.Chart
