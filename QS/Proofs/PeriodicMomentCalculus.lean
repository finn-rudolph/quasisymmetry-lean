module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! General one-variable calculus used for `QS.PeriodicMomentRigidity`:
periodic derivatives, an affine periodic function is constant, constancy of a quotient
with vanishing Wronskian, and one-sided gluing of second derivatives. -/

namespace QS.PeriodicMoment

/-- The derivative of a periodic function is periodic (no differentiability needed). -/
public theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro s
  have h : (fun t => f (t + L)) = f := funext hf
  rw [← deriv_comp_add_const, h]

/-- A differentiable function with constant derivative `a` and a positive period has `a = 0`. -/
public theorem periodic_const_deriv_eq_zero {f : ℝ → ℝ} {L a : ℝ} (hL : 0 < L)
    (hf : Function.Periodic f L) (hd : Differentiable ℝ f) (ha : ∀ s, deriv f s = a) :
    a = 0 := by
  have h1 : ∀ s, HasDerivAt (fun s => f s - a * s) (deriv f s - a * 1) s := fun s =>
    (hd s).hasDerivAt.sub ((hasDerivAt_id s).const_mul a)
  have hg : Differentiable ℝ (fun s => f s - a * s) := fun s => (h1 s).differentiableAt
  have hg' : ∀ s, deriv (fun s => f s - a * s) s = 0 := by
    intro s
    rw [(h1 s).deriv, ha s]
    ring
  have hc := is_const_of_deriv_eq_zero hg hg' L 0
  have hp := hf 0
  rw [zero_add] at hp
  simp only [mul_zero, sub_zero] at hc
  have : a * L = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd h hL.ne'

/-- If `r ψ' = r' ψ` on an open preconnected set where `r ≠ 0`, then `ψ / r` is constant there. -/
public theorem div_const_of_wronskian {ψ r : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hψ : Differentiable ℝ ψ) (hr : Differentiable ℝ r)
    (hW : ∀ s ∈ U, r s * deriv ψ s = deriv r s * ψ s) (hr0 : ∀ s ∈ U, r s ≠ 0)
    {a b : ℝ} (ha : a ∈ U) (hb : b ∈ U) : ψ a / r a = ψ b / r b := by
  have hd : ∀ s ∈ U, HasDerivAt (fun t => ψ t / r t)
      ((deriv ψ s * r s - ψ s * deriv r s) / r s ^ 2) s :=
    fun s hs => (hψ s).hasDerivAt.div (hr s).hasDerivAt (hr0 s hs)
  refine hU.is_const_of_deriv_eq_zero hc (f := fun t => ψ t / r t) ?_ ?_ ha hb
  · intro s hs
    exact (hd s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hd s hs).deriv]
    have := hW s hs
    have h0 : deriv ψ s * r s - ψ s * deriv r s = 0 := by linarith
    simp [h0]

/-- If `ψ = c * r` on an open set `U`, then `ψ'' = c r''` on its closure, provided both second
derivatives are continuous. -/
public theorem deriv2_eq_of_eqOn {ψ r : ℝ → ℝ} {U : Set ℝ} {c s : ℝ} (hU : IsOpen U)
    (hψ : Continuous (deriv (deriv ψ))) (hr : Continuous (deriv (deriv r)))
    (heq : ∀ t ∈ U, ψ t = c * r t) (hs : s ∈ closure U) :
    deriv (deriv ψ) s = c * deriv (deriv r) s := by
  have hU' : U ⊆ {t | deriv (deriv ψ) t = c * deriv (deriv r) t} := by
    intro t ht
    have h1 : ψ =ᶠ[nhds t] fun u => c * r u :=
      Filter.eventually_of_mem (hU.mem_nhds ht) fun u hu => heq u hu
    have h2 := h1.deriv.deriv_eq
    simp only [Set.mem_ofPred_eq, h2, deriv_const_mul_field']
  have hcl : IsClosed {t | deriv (deriv ψ) t = c * deriv (deriv r) t} :=
    isClosed_eq hψ (continuous_const.mul hr)
  exact hcl.closure_subset_iff.mpr hU' hs

/-- Abstract gluing across stops. Let `R ψ' = R' ψ` everywhere. Where `R ≠ 0`, the vanishing of
`ψ` is equivalent to that of `φ` and `χ`. At a zero of `R` where `φ` vanishes, the zero is
isolated and `R'' ≠ 0`. If `ψ` vanishes at one point with `R ≠ 0`, then `φ` and `χ` vanish
identically. The set where `φ, χ` vanish near a point is open and closed: at a stop the two
adjacent constants `ψ / R` agree by continuity of `ψ''`. -/
public theorem clopen_glue {R ψ φ χ : ℝ → ℝ}
    (hRd : Differentiable ℝ R) (hψd : Differentiable ℝ ψ)
    (hR2 : Continuous (deriv (deriv R))) (hψ2 : Continuous (deriv (deriv ψ)))
    (hφ : Continuous φ) (hχ : Continuous χ)
    (hW : ∀ s, R s * deriv ψ s = deriv R s * ψ s)
    (hiff : ∀ s, R s ≠ 0 → (ψ s = 0 ↔ φ s = 0 ∧ χ s = 0))
    (hstop : ∀ s, R s = 0 → φ s = 0 →
      (∀ᶠ t in nhdsWithin s {s}ᶜ, R t ≠ 0) ∧ deriv (deriv R) s ≠ 0)
    {s₁ : ℝ} (hs₁ : R s₁ ≠ 0) (hψ₁ : ψ s₁ = 0) :
    ∀ s, φ s = 0 ∧ χ s = 0 := by
  have hRc : Continuous R := hRd.continuous
  have hprop : ∀ {U : Set ℝ}, IsOpen U → IsPreconnected U → (∀ t ∈ U, R t ≠ 0) →
      ∀ {a : ℝ}, a ∈ U → ∀ t ∈ U, ψ t = (ψ a / R a) * R t := by
    intro U hU hc hR a ha t ht
    have := div_const_of_wronskian hU hc hψd hRd (fun s _ => hW s) hR ht ha
    rw [← this]
    field_simp [hR t ht]
  have hzero : ∀ {U : Set ℝ}, IsOpen U → IsPreconnected U → (∀ t ∈ U, R t ≠ 0) →
      ∀ {a : ℝ}, a ∈ U → ψ a = 0 → ∀ t ∈ U, ψ t = 0 := by
    intro U hU hc hR a ha hψa t ht
    rw [hprop hU hc hR ha t ht, hψa, zero_div, zero_mul]
  let K : Set ℝ := {s | ∀ᶠ t in nhds s, φ t = 0 ∧ χ t = 0}
  have hKo : IsOpen K := isOpen_setOfPred_eventually_nhds
  have hball : ∀ s, R s ≠ 0 → ∃ ε > 0, ∀ t ∈ Metric.ball s ε, R t ≠ 0 := by
    intro s hs
    have : IsOpen {t | R t ≠ 0} := isOpen_ne_fun hRc continuous_const
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp this s hs
    exact ⟨ε, hε, fun t ht => hsub ht⟩
  have hK_of : ∀ s ε, 0 < ε → (∀ t ∈ Metric.ball s ε, R t ≠ 0) →
      (∀ t ∈ Metric.ball s ε, ψ t = 0) → s ∈ K := by
    intro s ε hε hR hψ
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds s hε) fun t ht =>
      (hiff t (hR t ht)).mp (hψ t ht)
  have hKne : s₁ ∈ K := by
    obtain ⟨ε, hε, hR⟩ := hball s₁ hs₁
    exact hK_of s₁ ε hε hR (hzero Metric.isOpen_ball (convex_ball s₁ ε).isPreconnected hR
      (Metric.mem_ball_self hε) hψ₁)
  have hKsub : closure K ⊆ {s | φ s = 0 ∧ χ s = 0} := by
    have hcl : IsClosed {s | φ s = 0 ∧ χ s = 0} :=
      (isClosed_eq hφ continuous_const).inter (isClosed_eq hχ continuous_const)
    exact hcl.closure_subset_iff.mpr fun s hs => hs.self_of_nhds
  have hKc : IsClosed K := by
    refine closure_subset_iff_isClosed.mp fun s hs => ?_
    obtain ⟨hφs, hχs⟩ := hKsub hs
    by_cases hRs : R s = 0
    · obtain ⟨hev, hR2s⟩ := hstop s hRs hφs
      obtain ⟨δ, hδ, hδR⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
      have hRne : ∀ t, |t - s| < δ → t ≠ s → R t ≠ 0 := by
        intro t ht hts
        exact hδR (by rw [Real.dist_eq]; exact ht) hts
      have hRp : ∀ t ∈ Set.Ioo s (s + δ), R t ≠ 0 := fun t ht =>
        hRne t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (ne_of_gt ht.1)
      have hRm : ∀ t ∈ Set.Ioo (s - δ) s, R t ≠ 0 := fun t ht =>
        hRne t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (ne_of_lt ht.2)
      have hp := hprop isOpen_Ioo isPreconnected_Ioo hRp
        (a := s + δ / 2) ⟨by linarith, by linarith⟩
      have hm := hprop isOpen_Ioo isPreconnected_Ioo hRm
        (a := s - δ / 2) ⟨by linarith, by linarith⟩
      have h2p := deriv2_eq_of_eqOn isOpen_Ioo hψ2 hR2 hp
        (by rw [closure_Ioo (by linarith : s ≠ s + δ)]; exact ⟨le_refl _, by linarith⟩)
      have h2m := deriv2_eq_of_eqOn isOpen_Ioo hψ2 hR2 hm
        (by rw [closure_Ioo (by linarith : s - δ ≠ s)]; exact ⟨by linarith, le_refl _⟩)
      have hcpm : ψ (s + δ / 2) / R (s + δ / 2) = ψ (s - δ / 2) / R (s - δ / 2) := by
        have : (ψ (s + δ / 2) / R (s + δ / 2) - ψ (s - δ / 2) / R (s - δ / 2)) *
            deriv (deriv R) s = 0 := by
          rw [sub_mul, ← h2p, ← h2m, sub_self]
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hR2s
      obtain ⟨t, htb, htK⟩ := mem_closure_iff_nhds.mp hs _ (Metric.ball_mem_nhds s hδ)
      by_cases hts : t = s
      · rw [← hts]; exact htK
      · have htb' : |t - s| < δ := by rw [← Real.dist_eq]; exact htb
        have htb'' := abs_lt.mp htb'
        have hRt : R t ≠ 0 := hRne t htb' hts
        have hψt : ψ t = 0 := (hiff t hRt).mpr htK.self_of_nhds
        have hc0 : ψ (s + δ / 2) / R (s + δ / 2) = 0 := by
          rcases lt_or_gt_of_ne hts with hlt | hgt
          · have := hm t ⟨by linarith, hlt⟩
            rw [hψt] at this
            rcases mul_eq_zero.mp this.symm with h | h
            · rw [hcpm]; exact h
            · exact absurd h hRt
          · have := hp t ⟨hgt, by linarith⟩
            rw [hψt] at this
            rcases mul_eq_zero.mp this.symm with h | h
            · exact h
            · exact absurd h hRt
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds s hδ) fun z hz => ?_
        by_cases hzs : z = s
        · rw [hzs]; exact ⟨hφs, hχs⟩
        · have hz' : |z - s| < δ := by rw [← Real.dist_eq]; exact hz
          have hz'' := abs_lt.mp hz'
          have hRz : R z ≠ 0 := hRne z hz' hzs
          apply (hiff z hRz).mp
          rcases lt_or_gt_of_ne hzs with hlt | hgt
          · rw [hm z ⟨by linarith, hlt⟩, ← hcpm, hc0, zero_mul]
          · rw [hp z ⟨hgt, by linarith⟩, hc0, zero_mul]
    · obtain ⟨ε, hε, hR⟩ := hball s hRs
      obtain ⟨t, htb, htK⟩ := mem_closure_iff_nhds.mp hs _ (Metric.ball_mem_nhds s hε)
      have hψt : ψ t = 0 := (hiff t (hR t htb)).mpr htK.self_of_nhds
      exact hK_of s ε hε hR (hzero Metric.isOpen_ball (convex_ball s ε).isPreconnected hR htb hψt)
  have hKu : K = Set.univ := IsClopen.eq_univ ⟨hKc, hKo⟩ ⟨s₁, hKne⟩
  intro s
  have hs : s ∈ K := hKu ▸ Set.mem_univ s
  exact hs.self_of_nhds

end QS.PeriodicMoment
