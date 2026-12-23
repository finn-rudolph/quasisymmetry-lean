module

public import QS.Proofs.FlatFrontierFixedSize
public import QS.Proofs.FlatFrontierFixedAngular
import QS.Proofs.FlatFrontierSeqPair
import Mathlib.Tactic.Ring

/-! The logarithmic angular factors on each slope component. The two exact identities are
identities of germs in both variables. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

noncomputable def phaseA (θ γ : Plane → ℝ) (n : ℤ) : Family :=
  fun r y => factor n (phase (dm θ) (dm γ) r y)

noncomputable def phaseB (θ γ : Plane → ℝ) (n : ℤ) : Family :=
  fun r => phaseA (dm θ) (dm γ) n r + phaseA θ γ n r * phaseA θ γ n r

theorem degree_A {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {θ γ : Plane → ℝ} (ht : Lift ε L θ) (hg : Lift ε L γ) (n : ℤ) :
    Degree ε L 1 (phaseA θ γ n) := by
  let c : Field := fun _ => -(Complex.I * n)
  let a : Field := fun y => (dm θ y : ℝ)
  let u : Field := fun y => (dm γ y : ℝ)
  have hc : Degree ε L 0 (fun _ => c) :=
    Degree.smooth hε hL (SmoothPeriod.const _)
  have ha : Degree ε L 0 (fun _ => a) := Degree.smooth hε hL (ht.partialM hε).complex
  have hu : Degree ε L 1 (fun _ => -u) :=
    (Degree.smooth hε hL (hg.partialM hε).complex.neg).increase (by decide : 0 ≤ 1)
  have h := hc.mul (((Degree.slope ε L).mul ha hε).add hu) hε
  convert h using 1
  funext r y
  simp only [phaseA,phase,factor,c,a,u,Pi.mul_apply,Pi.add_apply,Pi.neg_apply]
  push_cast
  ring

theorem degree_B {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {θ γ : Plane → ℝ} (ht : Lift ε L θ) (hg : Lift ε L γ) (n : ℤ) :
    Degree ε L 2 (phaseB θ γ n) := by
  have ha := degree_A hε hL ht hg n
  have hb := degree_A hε hL (ht.partialM hε).lift (hg.partialM hε).lift n
  exact (hb.increase (by decide : 1 ≤ 2)).add (ha.mul ha hε)

/-- The source phase information used in the fixed estimate.
No lower bound on σ itself is needed. -/
structure Wave (b : Slopes) (a t : Family) : Prop where
  width : 0 < b.ε
  length : 0 < b.d.L
  reg : SmoothPeriod b.ε b.d.L b.σ
  val : Size b 0 (fun _ => b.σ)
  X : Size b 1 (fun _ => chartX b.σ)
  first : Degree b.ε b.d.L 1 a
  second : Degree b.ε b.d.L 2 t
  m : ∀ ψ K r, b.Large ψ K r → ∀ m : ℝ, dm b.σ =ᶠ[𝓝 (ψ,m)] a r * b.σ
  mm : ∀ ψ K r, b.Large ψ K r → ∀ m : ℝ, dm (dm b.σ) =ᶠ[𝓝 (ψ,m)] t r * b.σ

theorem wave {d : FlatCollar} (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {n : ℤ} {P : Budget} (H : System ε d.L P d.active (fields d G n)) :
    Wave ⟨d,ε,k,P,d.sigmaMode G n⟩ (phaseA θ γ n) (phaseB θ γ n) := by
  obtain ⟨ht,hg⟩ := angle_period hv hG hk hθ
  refine ⟨hG.width,hv.length,H.s.1,?_,Size.first _ H.xs.2,degree_A hG.width hv.length ht hg n,
    degree_B hG.width hv.length ht hg n,?_,?_⟩
  · refine ⟨1,one_pos,Eventually.of_forall fun ψ K r h m => ?_⟩
    obtain ⟨J,hJ,hψ⟩ := h.component
    simp only [pow_zero,one_mul,Slopes.price,FrontierSeq.same_amp hv hG hk hθ hJ hψ n m 0]
    exact le_add_of_nonneg_left (div_nonneg h.nonneg (slopeNorm_pos r).le)
  · intro ψ K r h m
    obtain ⟨J,hJ,hψ⟩ := h.component
    apply local_equality hJ.open' hψ
    rintro ⟨x,u⟩ hx
    have e := (sigma_derivatives hv hG hk hθ hJ hx n u).1
    rw [phase_m ht hg r (hJ.mem_strip hx) u] at e
    exact e
  · intro ψ K r h m
    obtain ⟨J,hJ,hψ⟩ := h.component
    apply local_equality hJ.open' hψ
    rintro ⟨x,u⟩ hx
    have e := (sigma_derivatives hv hG hk hθ hJ hx n u).2
    rw [phase_mm hG.width ht hg r (hJ.mem_strip hx) u,phase_m ht hg r (hJ.mem_strip hx) u] at e
    exact e

end QS.FlatFixed
