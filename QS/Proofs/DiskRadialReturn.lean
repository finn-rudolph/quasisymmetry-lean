module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialCalc
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! A nonzero radial jet persists on a single ray by Rolle's theorem. Every circle meeting the ray
there has commensurable angular periods. The intermediate value property gives a single
initial plateau. -/

namespace QS.DiskRadial

open BoozerDisk Real Set Filter Topology
open scoped ContDiff

variable {δ g : ℝ} {sp : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ}

/-- Characteristic through `(l,z)`. The speed is constant along this curve. -/
public theorem characteristic (hf : IsTransported δ g sp f)
    (l t : ℝ) {z : ℝ × ℝ} (hz : ψ z < δ) :
    f (l + t, turn (sp (ψ z) * t) z) = f (l, z) := by
  let a := sp (ψ z)
  let γ := fun s => (l + s, turn (a * s) z)
  have h (s : ℝ) : HasDerivAt (f ∘ γ) 0 s := by
    have hs : ψ (γ s).2 < δ := by simpa [γ, ψ_turn] using hz
    have hd := differentiableAt_of_tube hf.smooth hs
    have hγ : HasDerivAt γ ((1, 0, 0) + a • ((0, -(γ s).2.2, (γ s).2.1) : ℝ × ℝ × ℝ)) s := by
      have hr := (hasDerivAt_turn (a * s) z).scomp s ((hasDerivAt_id' s).const_mul a)
      convert ((hasDerivAt_id' s).const_add l).prodMk hr using 1
      · rfl
      · ext <;> simp [γ]
    have h0 := hf.transport (γ s) hs
    unfold along R at h0
    have ha : sp (ψ (γ s).2) = a := by simp [γ, ψ_turn, a]
    rw [ha] at h0
    simpa only [map_add, map_smul, smul_eq_mul, h0] using hd.hasFDerivAt.comp_hasDerivAt s hγ
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simpa [Function.comp_def, γ, a, turn_zero] using he

/-- One full longitudinal turn acts by this rotation on the transverse disk. -/
public theorem return_rotation (hf : IsTransported δ g sp f)
    (l : ℝ) {z : ℝ × ℝ} (hz : ψ z < δ) :
    f (l, turn (2 * π * (g * sp (ψ z))) z) = f (l, z) := by
  have h := characteristic hf l (2 * π * g) hz
  rw [show sp (ψ z) * (2 * π * g) = 2 * π * (g * sp (ψ z)) by ring] at h
  exact ((hf.periodic _ (by rw [ψ_turn]; exact hz)) l).symm.trans h

private theorem two_periods {u : ℝ → ℝ} {a b : ℝ}
    (hu : Continuous u) (ha : Function.Periodic u a) (hb : Function.Periodic u b)
    (hir : Irrational (a / b)) : ∀ x, u x = u 0 := by
  have h : EqOn u (fun _ => u 0) (AddSubgroup.closure {a, b} : Set ℝ) := by
    intro x hx
    have hp : Function.Periodic u x := by
      refine AddSubgroup.closure_induction (p := fun y _ => Function.Periodic u y)
        ?_ (by intro y; simp) (fun _ _ _ _ => Function.Periodic.add_period)
        (fun _ _ => Function.Periodic.neg) hx
      intro y hy
      rcases Set.mem_insert_iff.1 hy with rfl | h
      · exact ha
      · rw [Set.mem_singleton_iff.1 h]; exact hb
    simpa using hp 0
  exact fun x => h.closure hu continuous_const (dense_addSubgroupClosure_pair_iff.mpr hir x)

private theorem rational_at (hf : IsTransported δ g sp f)
    {l : ℝ} {z : ℝ × ℝ} (hz : ψ z < δ) (hne : f (l, z) ≠ 0) :
    ¬Irrational (g * sp (ψ z)) := by
  intro hir
  let u := fun t => f (l, turn t z)
  have h1 : Function.Periodic u (2 * π * (g * sp (ψ z))) := by
    intro t
    have h := return_rotation hf l (z := turn t z) (by rwa [ψ_turn])
    rw [ψ_turn, turn_turn, add_comm] at h
    exact h
  have h2 : Function.Periodic u (2 * π) := fun t => congrArg (fun w => f (l, w))
    (turn_periodic z t)
  have hc := two_periods (continuous_circle hf.smooth.continuousOn l hz) h1 h2
    (by rwa [mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0)])
  have h0 := hf.centered (l, z) hz
  change (∫ t in (0 : ℝ)..2 * π, f (l, turn t z)) / (2 * π) = 0 at h0
  simp_rw [hc, turn_zero] at h0
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_div_cancel_left₀ _ (by positivity)]
    at h0
  exact hne h0

/-- A single nonzero derivative, of any order, excludes zeros accumulating from the right. -/
private theorem persists {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (h0 : (0 : ℝ) ∈ s)
    (hu : ContDiffOn ℝ ∞ u s) {j : ℕ} (hj : iteratedDeriv j u 0 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), u r ≠ 0 := by
  induction j generalizing u with
  | zero =>
    rw [iteratedDeriv_zero] at hj
    exact ((hu.continuousOn.continuousAt (hs.mem_nhds h0)).eventually_ne hj).filter_mono
      nhdsWithin_le_nhds
  | succ j ih =>
    by_cases hu0 : u 0 = 0
    · rw [iteratedDeriv_succ'] at hj
      have hd := ih (hu.deriv_of_isOpen hs (by simp)) hj
      have hev := hd.and (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds h0) :
        ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ s)
      obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
      refine mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨ε, hε, ?_⟩
      intro r hr hr0
      have hsub : Icc 0 r ⊆ s := by
        intro t ht
        rcases ht.1.eq_or_lt with h' | h'
        · rwa [← h']
        · exact (h ⟨h', ht.2.trans hr.2⟩).2
      obtain ⟨t, ht, he⟩ := exists_deriv_eq_zero hr.1 (hu.continuousOn.mono hsub)
        (hu0.trans hr0.symm)
      exact (h ⟨ht.1, ht.2.le.trans hr.2⟩).1 he
    · exact ((hu.continuousOn.continuousAt (hs.mem_nhds h0)).eventually_ne hu0).filter_mono
        nhdsWithin_le_nhds

public theorem ψ_ray (r θ : ℝ) : ψ (r * cos θ, r * sin θ) = r ^ 2 / 2 := by
  simp only [ψ, q]
  linear_combination r ^ 2 / 2 * sin_sq_add_cos_sq θ

/-- Choose a ray and then take the smaller of the original interval and the fluxes
reached on its nonzero segment. -/
private theorem rational_near (hδ : 0 < δ) (hf : IsTransported δ g sp f) (hne : ¬Flat f) :
    ∃ δ₀ > 0, δ₀ ≤ δ ∧ ∀ t ∈ Ioo 0 δ₀, ¬Irrational (g * sp t) := by
  unfold Flat radialJet at hne
  push Not at hne
  obtain ⟨j, l, θ, hj⟩ := hne
  let u := fun r => f (l, r * cos θ, r * sin θ)
  have hd : iteratedDeriv j u 0 ≠ 0 := fun h => hj (by rw [show
    iteratedDeriv j (fun r => f (l, r * cos θ, r * sin θ)) 0 = 0 from h, zero_div])
  let s := {r : ℝ | r ^ 2 / 2 < δ}
  have hs : IsOpen s := isOpen_lt (by fun_prop) continuous_const
  have hu : ContDiffOn ℝ ∞ u s := by
    have hγ : ContDiff ℝ ∞ (fun r : ℝ => (l, r * cos θ, r * sin θ)) := by fun_prop
    refine hf.smooth.comp hγ.contDiffOn ?_
    intro r hr
    simpa only [s, mem_ofPred_eq, ψ_ray] using hr
  obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (persists hs (by simp [s, hδ]) hu hd)
  have he : 0 < ε := hε
  refine ⟨min δ (ε ^ 2 / 2), by positivity, min_le_left _ _, ?_⟩
  intro t ht
  obtain ⟨htδ, htε⟩ := lt_min_iff.1 ht.2
  let r := √(2 * t)
  have hr : r ∈ Ioo 0 ε := ⟨sqrt_pos.2 (by linarith [ht.1]), (sqrt_lt' he).2 (by linarith)⟩
  have hψ : ψ (r * cos θ, r * sin θ) = t := by
    rw [ψ_ray, sq_sqrt (by linarith [ht.1] : 0 ≤ 2 * t)]; ring
  rw [← hψ]
  exact rational_at hf (l := l) (hψ ▸ htδ) (h hr)

private theorem constant_on_initial {w : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn w (Ico 0 b))
    (hr : ∀ t ∈ Ioo 0 b, ¬Irrational (w t)) (t : ℝ) (ht : t ∈ Ico 0 b) : w t = w 0 := by
  have hu := hc.mono (Icc_subset_Ico (le_refl (0 : ℝ)) ht.2)
  have hno (x : ℝ) (hx : Irrational x) (hx0 : x ≠ w 0) (hm : x ∈ w '' Icc 0 t) : False := by
    obtain ⟨s, hs, rfl⟩ := hm
    exact hr s ⟨lt_of_le_of_ne hs.1 (fun h => hx0 (congrArg w h.symm)), hs.2.trans_lt ht.2⟩ hx
  rcases lt_trichotomy (w t) (w 0) with h | h | h
  · obtain ⟨x, hx, ha, hb⟩ := exists_irrational_btwn h
    exact (hno x hx hb.ne (intermediate_value_Icc' ht.1 hu ⟨ha.le, hb.le⟩)).elim
  · exact h
  · obtain ⟨x, hx, ha, hb⟩ := exists_irrational_btwn h
    exact (hno x hx ha.ne' (intermediate_value_Icc ht.1 hu ⟨ha.le, hb.le⟩)).elim

/-- The speed need only be continuous here. No condition on its sign is used. -/
public theorem initial_plateau (hδ : 0 < δ) (hc : ContinuousOn sp (Ico 0 δ))
    (h0 : g * sp 0 ≠ 0) (hf : IsTransported δ g sp f) (hne : ¬Flat f) :
    ∃ (p : ℤ) (h : ℕ) (δ₀ : ℝ), IsReducedSpeed (g * sp 0) p h ∧ 0 < δ₀ ∧
      δ₀ ≤ δ ∧ ∀ t ∈ Ico 0 δ₀, g * sp t = g * sp 0 := by
  obtain ⟨b, hb, hle, hr⟩ := rational_near hδ hf hne
  have he := constant_on_initial (w := fun t => g * sp t) (continuousOn_const.mul (hc.mono (Ico_subset_Ico_right hle))) hr
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  have hrat := hr t ⟨ht, ht'⟩
  rw [he t ⟨ht.le, ht'⟩] at hrat
  obtain ⟨r, hr'⟩ := not_not.mp hrat
  have hne' : r ≠ 0 := fun h => h0 (by rw [← hr', h, Rat.cast_zero])
  exact ⟨r.num, r.den, b, ⟨Rat.num_ne_zero.2 hne', r.den_pos, r.reduced,
    hr'.symm.trans (Rat.cast_def r)⟩, hb, hle, he⟩

end QS.DiskRadial
