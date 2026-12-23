module

public import QS.Proofs.CoreBinormalBarrier
public import QS.Defs.CoreAction
public import QS.Defs.NormalJets
import QS.Proofs.PrimitiveRanks
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The signed primitive from `PrimitiveRanks` can be used as a local defining
function for every small sublevel. Local integral curves also give admissible
directions on an auxiliary equality constraint. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set
variable {x : E3} {W U Γ S : Set E3} {B K Z : E3 → E3} {p s h b Ψ : E3 → ℝ}
    {I : Set ℝ} {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ σ : ℝ}

@[expose] def DefinesInside (U Γ : Set E3) (s h : E3 → ℝ) (x : E3) : Prop :=
  (fderiv ℝ h x = 0 → x ∈ Γ) ∧
    ∀ᶠ y in 𝓝 x, h y ≤ h x → ∀ t : ℝ, x ∈ inside U Γ s t → y ∈ inside U Γ s t

@[expose] noncomputable def signed (Ψ : E3 → ℝ) (Ψ₀ σ : ℝ) (y : E3) := σ * (Ψ y - Ψ₀)

theorem signed_d (hd : DifferentiableAt ℝ Ψ x) (v : E3) :
    fderiv ℝ (signed Ψ Ψ₀ σ) x v = σ * fderiv ℝ Ψ x v := by
  unfold signed
  rw [fderiv_const_mul (hd.sub_const _), fderiv_sub_const, smul_apply, smul_eq_mul]

theorem signed_smooth (hs : ContDiffOn ℝ ∞ Ψ W) : ContDiffOn ℝ ∞ (signed Ψ Ψ₀ σ) W :=
  contDiffOn_const.mul (hs.sub contDiffOn_const)

theorem signed_inside (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hrank : ∀ x ∈ Γ, primitiveRank Ψ x = 1) :
    ∃ σ : ℝ, σ ≠ 0 ∧ HasPrimitiveSignature Γ K Ψ 1 σ ∧
      ∀ᶠ y in 𝓝ˢ Γ, DefinesInside U Γ s (signed Ψ Ψ₀ σ) y := by
  obtain ⟨-, -, d, σ, hsig, -, hsign⟩ :=
    PrimitiveRanks.proof U Γ B p s I hF Φ K Ψ A a F₀ A₀ Ψ₀ hC
  obtain ⟨-, γ, _, -, hrange, -⟩ := hF.axis
  have hx₀ : γ 0 ∈ Γ := hrange ▸ ⟨0, rfl⟩
  have hd := (hsig.rank _ hx₀).symm.trans (hrank _ hx₀)
  subst d
  have hσ : σ ≠ 0 := by rcases hsig.sign with h | h <;> simp [h]
  refine ⟨σ, hσ, hsig, ?_⟩
  obtain ⟨t₀, ht₀, g, _, _, _, -, hmono, -, hg, -⟩ := hsign one_ne_zero
  let E := inside U Γ s t₀
  let h := signed Ψ Ψ₀ σ
  have he : ∀ᶠ y in 𝓝ˢ Γ, y ∈ interior E :=
    isOpen_interior.mem_nhdsSet.mpr (hF.enclosed t₀ ht₀).2
  have hr (y : E3) (hy : y ∈ E) (hn : y ∉ Γ) :
      s y ∈ I ∩ Iic t₀ ∧ 0 < h y ∧ fderiv ℝ h y ≠ 0 ∧ h y = g (s y) := by
    have hm := hy.resolve_left hn
    exact ⟨⟨hF.label.image_eq ▸ mem_image_of_mem s hm.1, hm.2⟩, hg y ⟨hy, hn⟩⟩
  filter_upwards [he] with y hy
  have hy' := interior_subset hy
  constructor
  · intro h0
    by_contra hn
    exact (hr y hy' hn).2.2.1 h0
  · filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz hle t hyt
    by_cases hn : z ∈ Γ
    · exact Or.inl hn
    obtain ⟨hsz, hpz, -, hez⟩ := hr z hz hn
    have hany : y ∉ Γ := by
      intro ha
      have hh : h y = 0 := by simp [h, signed, hC.value y ha]
      exact (hpz.trans_le hle).ne hh.symm
    obtain ⟨hsy, -, -, hey⟩ := hr y hy' hany
    have hzy := (hmono.le_iff_le hsz hsy).mp (hez.symm.le.trans (hle.trans hey.le))
    exact Or.inr ⟨(hz.resolve_left hn).1, hzy.trans (hyt.resolve_left hany).2⟩

theorem canDescend_inside {t : ℝ} (hl : ∀ y ∈ inside U Γ s t, DefinesInside U Γ s h y)
    (Z : E3 → E3) : CanDescend (inside U Γ s t) h Z := by
  intro y hy
  let α := fun r : ℝ => y + r • Z y
  have h0 : α 0 = y := by simp [α]
  have hd : HasDerivAt α (Z y) 0 := by
    simpa [α] using (((hasDerivAt_id' (0:ℝ)).smul_const (Z y)).const_add y)
  refine ⟨α, h0, hd, ?_⟩
  have hc : Tendsto α (𝓝 0) (𝓝 y) := by rw [← h0]; exact hd.continuousAt
  exact (hc.eventually (hl y hy).2).mono fun _ hz hle => hz hle t hy

/-- Local constancy along the integral curve whenever db(Z) vanishes locally. -/
theorem local_curve_level (hZ : ContDiffAt ℝ 1 Z x)
    (hk : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ b y ∧ fderiv ℝ b y (Z y) = 0) :
    ∃ α : ℝ → E3, α 0 = x ∧ HasDerivAt α (Z x) 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), b (α t) = b x := by
  obtain ⟨α, h0, ε, hε, hd⟩ :=
    hZ.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hint := Ioo_mem_nhds (by linarith : (0:ℝ)-ε < 0) (by linarith : (0:ℝ) < 0+ε)
  have hα := hd 0 (mem_of_mem_nhds hint)
  rw [h0] at hα
  have ht : Tendsto α (𝓝 0) (𝓝 x) := by rw [← h0]; exact hα.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun r => b (α r)) 0 t := by
    filter_upwards [hint, ht.eventually hk] with t ht' hk'
    have hh := hk'.1.hasFDerivAt.comp_hasDerivAt t (hd t ht')
    rw [hk'.2] at hh
    exact hh
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp hev
  have hb' (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) δ) := hsub ht
  have hconn := (convex_ball (0:ℝ) δ).isPreconnected
  refine ⟨α, h0, hα, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht'
  have hh := Metric.isOpen_ball.is_const_of_deriv_eq_zero hconn
    (fun r hr => (hb' r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hb' r hr).deriv) ht' (Metric.mem_ball_self hδ)
  simpa only [h0] using hh

theorem canDescend_slice {t : ℝ} (hl : ∀ y ∈ inside U Γ s t, DefinesInside U Γ s h y)
    (hZ : ∀ y ∈ inside U Γ s t, ContDiffAt ℝ 1 Z y)
    (hk : ∀ y ∈ inside U Γ s t, ∀ᶠ z in 𝓝 y,
      DifferentiableAt ℝ b z ∧ fderiv ℝ b z (Z z) = 0) :
    CanDescend (inside U Γ s t ∩ {y | b y = 0}) h Z := by
  intro y hy
  obtain ⟨α, h0, hd, hconst⟩ := local_curve_level (hZ y hy.1) (hk y hy.1)
  have hc : Tendsto α (𝓝 0) (𝓝 y) := by rw [← h0]; exact hd.continuousAt
  refine ⟨α, h0, hd, ?_⟩
  filter_upwards [hc.eventually (hl y hy.1).2, hconst] with r hr he hle
  exact ⟨hr hle t hy.1, he.trans hy.2⟩

end QS.CoreBinormal
