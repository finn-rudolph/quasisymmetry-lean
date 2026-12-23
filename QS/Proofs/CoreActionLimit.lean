module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import QS.Lib.SmoothFlowBasic
import QS.Lib.SmoothFlowGlobal
import QS.Lib.SmoothFlowProps
import QS.Lib.Vector3
import QS.Proofs.CoreActionImplicit
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The period tends to the period of the orbit (`|M| = 1`).

* `exists_frame`, `exists_level_arcs`, `exists_no_short_return`: a frame adapted to `dF`, the
  level arcs of `F` in a plane, and the absence of short returns near a point of the orbit.
* `period_tendsto`: near a periodic orbit `c` of a smooth field `V` along which a first
  integral `F` is noncritical at `x₀`, if all orbits off `c` are periodic with continuous
  least period `T` and orbits near `c` stay near it, then `T → T₀` at `x₀` (`|M| = 1`). Used
  in `exists_smooth_period` (`CoreActionReturn`).

Let `Σ` be the plane through `x₀` orthogonal to `e = V x₀` and `τ` the smooth return time
to `Σ` near `x₀` (implicit function theorem). The return map `P` preserves `F`, hence the level
arcs `b ↦ σ a b` of `F` in `Σ`. Orbits near `c` stay away from the compact annulus `Q` of `Σ`
around `x₀`, so the iterates of `P` on an arc stay in a small disc; a continuous map of an
interval with an orbit inside it has a fixed point `z`, of period at most `τ z ≈ T₀`. The period
cannot be `≤ T₀ - ε₁` near `x₀` (no short returns), and a period in `(T₀ - ε₁, T₀ + ε₁)` is the
return time, hence `≈ T₀`; continuity of `T` along the arc then forces `T = τ` on the arc. -/

public section

namespace QS.CoreAction

open Set Filter Topology Metric
open scoped ContDiff

/-- A coordinate along `v` is bounded by the distance. -/
theorem abs_inner_div_le {x v : E3} (hv : v ≠ 0) :
    |inner ℝ x v / inner ℝ v v| ≤ ‖x‖ / ‖v‖ := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [real_inner_self_eq_norm_sq, abs_div, abs_of_pos (show (0 : ℝ) < ‖v‖ ^ 2 by positivity),
    div_le_div_iff₀ (by positivity) hv']
  calc |inner ℝ x v| * ‖v‖ ≤ ‖x‖ * ‖v‖ * ‖v‖ := by
        gcongr; exact abs_real_inner_le_norm x v
    _ = ‖x‖ * ‖v‖ ^ 2 := by ring

/-- **A frame adapted to a covector.** For `e ≠ 0` and `L ≠ 0` with `L e = 0` there are `n ⊥ e`
with `L n = 1` and `m = e × n ≠ 0`; every vector orthogonal to `e` is a combination of `n, m`. -/
theorem exists_frame {e : E3} (he : e ≠ 0) {L : E3 →L[ℝ] ℝ} (hL : L ≠ 0) (hLe : L e = 0) :
    ∃ n m : E3, L n = 1 ∧ inner ℝ e n = 0 ∧ inner ℝ e m = 0 ∧ n ≠ 0 ∧ m ≠ 0 ∧
      ∀ w, inner ℝ e w = 0 →
        w = (inner ℝ w n / inner ℝ n n) • n + (inner ℝ w m / inner ℝ m m) • m := by
  have hee : 0 < inner ℝ e e := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 he) 2
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (ContinuousLinearMap.ext fun x => by simpa using h x)
  obtain ⟨n, hn⟩ : ∃ n : E3, n = (L v)⁻¹ • (v - (inner ℝ e v / inner ℝ e e) • e) := ⟨_, rfl⟩
  have hLn : L n = 1 := by
    rw [hn, map_smul, map_sub, map_smul, hLe, smul_zero, sub_zero, smul_eq_mul,
      inv_mul_cancel₀ hv]
  have hen : inner ℝ e n = 0 := by
    rw [hn, inner_smul_right, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hee.ne',
      sub_self, mul_zero]
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, map_zero] at hLn
    exact zero_ne_one hLn
  have hnn : 0 < inner ℝ n n := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hn0) 2
  obtain ⟨m, hm⟩ : ∃ m : E3, m = cross e n := ⟨_, rfl⟩
  have hem : inner ℝ e m = 0 := hm ▸ inner_cross_self_left e n
  have hne' : inner ℝ n e = 0 := by rw [real_inner_comm]; exact hen
  have hmm : inner ℝ m m = inner ℝ e e * inner ℝ n n := by
    rw [hm, inner_cross_eq, cross_cross_right, inner_sub_right, inner_smul_right,
      inner_smul_right, hen]
    ring
  have hmm0 : 0 < inner ℝ m m := by rw [hmm]; exact mul_pos hee hnn
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hmm0
    exact lt_irrefl _ hmm0
  refine ⟨n, m, hLn, hen, hem, hn0, hm0, fun w hw => ?_⟩
  have h1 := smul_eq_triple e n m w
  have hc1 : cross n m = inner ℝ n n • e := by
    rw [hm, cross_cross_right, hne', zero_smul, sub_zero]
  have hc2 : cross m e = inner ℝ e e • n := by
    rw [hm, cross_cross_eq_left, hne', zero_smul, sub_zero]
  have hw' : inner ℝ w e = 0 := by rw [real_inner_comm]; exact hw
  rw [hc1, hc2, ← hm] at h1
  simp only [inner_smul_right, hw', mul_zero, zero_smul, zero_add] at h1
  have hD : inner ℝ n n * inner ℝ e e ≠ 0 := (mul_pos hnn hee).ne'
  apply smul_right_injective E3 hD
  simp only
  rw [h1, smul_add, smul_smul, smul_smul, hmm]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

/-- **Level arcs.** If `dF(p) n = 1`, the level sets of `F` near `p` in the plane spanned by `n`
and `m` through `p` are the arcs `b ↦ p + α(a, b) n + b m`, `α` smooth with `α(F p, 0) = 0`. -/
theorem exists_level_arcs {N : Set E3} (hN : IsOpen N) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F N)
    {p n m : E3} (hp : p ∈ N) (hn : fderiv ℝ F p n = 1) :
    ∃ εA > 0, ∃ WA : Set (ℝ × ℝ), IsOpen WA ∧ (F p, 0) ∈ WA ∧ ∃ α : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ α WA ∧ α (F p, 0) = 0 ∧ ∀ q ∈ WA, |α q| < εA ∧
        F (p + α q • n + q.2 • m) = q.1 ∧ p + α q • n + q.2 • m ∈ N ∧
        ∀ t, |t| < εA → F (p + t • n + q.2 • m) = q.1 → t = α q := by
  have hFd : ∀ y ∈ N, HasFDerivAt F (fderiv ℝ F y) y := fun y hy =>
    ((hF.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  set fA : (ℝ × ℝ) × ℝ → ℝ := fun q => F (p + q.2 • n + q.1.2 • m) - q.1.1 with hfA
  have hlin : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p + q.2 • n + q.1.2 • m) := by fun_prop
  set OA : Set ((ℝ × ℝ) × ℝ) := (fun q : (ℝ × ℝ) × ℝ => p + q.2 • n + q.1.2 • m) ⁻¹' N
    with hOA
  have hOAo : IsOpen OA := hN.preimage hlin.continuous
  have hfAs : ContDiffOn ℝ ∞ fA OA :=
    (hF.comp hlin.contDiffOn fun q hq => hq).sub (contDiff_fst.comp contDiff_fst).contDiffOn
  have hfAd : ∀ q : ℝ × ℝ, ∀ a : ℝ, p + a • n + q.2 • m ∈ N →
      HasDerivAt (fun a => fA (q, a)) (fderiv ℝ F (p + a • n + q.2 • m) n) a := by
    intro q a hq
    have h1 : HasDerivAt (fun a : ℝ => p + a • n + q.2 • m) n a := by
      simpa using (((hasDerivAt_id a).smul_const n).const_add p).add_const (q.2 • m)
    exact ((hFd _ hq).comp_hasDerivAt a h1).sub_const q.1
  have hbase : ((F p, (0 : ℝ)), (0 : ℝ)) ∈ OA := by
    simp only [hOA, mem_preimage, zero_smul, add_zero]; exact hp
  obtain ⟨εA, hεA, WA, hWA, hxWA, α, hαs, hα0, hα, hαO⟩ :=
    exists_implicit_root hOAo hfAs (y₀ := (F p, 0)) (t₀ := 0) hbase
      (by simp [hfA])
      (by
        rw [fderiv_apply_zero_one ((hfAs.contDiffAt (hOAo.mem_nhds hbase)).differentiableAt
          (by simp)) (hfAd _ 0 (by simpa using hp))]
        simp only [zero_smul, add_zero]
        rw [hn]
        exact one_pos)
  refine ⟨εA, hεA, WA, hWA, hxWA, α, hαs, hα0, fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := (hα q hq).1
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  · have := (hα q hq).2.1
    simp only [hfA, sub_eq_zero] at this
    exact this
  · exact hαO q hq _ (hα q hq).1
  · intro t ht hFt
    rw [abs_lt] at ht
    exact (hα q hq).2.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by simp only [hfA]; rw [hFt, sub_self])

/-- **No short returns.** If `ψ(t, x₀) ≠ x₀` for `t ∈ [η, T₀ - η]` and `ψ` is continuous, the same
holds for `y` near `x₀` (tube lemma). -/
theorem exists_no_short_return {ψ : ℝ × E3 → E3} {a b η T₀ : ℝ} {N₀ : Set E3}
    (hN₀ : IsOpen N₀) (hψ : ContinuousOn ψ (Ioo a b ×ˢ N₀)) {x₀ : E3} (hx₀ : x₀ ∈ N₀)
    (hK : Icc η (T₀ - η) ⊆ Ioo a b) (hne : ∀ t ∈ Icc η (T₀ - η), ψ (t, x₀) ≠ x₀) :
    ∃ U : Set E3, IsOpen U ∧ x₀ ∈ U ∧ ∀ y ∈ U, ∀ t ∈ Icc η (T₀ - η), ψ (t, y) ≠ y := by
  have hG : IsOpen ((Ioo a b ×ˢ N₀) ∩ (fun q : ℝ × E3 => ψ q - q.2) ⁻¹' {0}ᶜ) :=
    (hψ.sub continuousOn_snd).isOpen_inter_preimage (isOpen_Ioo.prod hN₀)
      isOpen_compl_singleton
  obtain ⟨U₁, U₂, -, hU₂, hKU₁, hxU₂, hU₁₂⟩ := generalized_tube_lemma
    (isCompact_Icc (a := η) (b := T₀ - η)) (isCompact_singleton (x := x₀)) hG (by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [mem_singleton_iff] at hy
      subst hy
      refine ⟨⟨hK ht, hx₀⟩, ?_⟩
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, sub_eq_zero]
      exact hne t ht)
  refine ⟨U₂, hU₂, hxU₂ (mem_singleton _), fun y hy t ht hψy => ?_⟩
  have := hU₁₂ (mk_mem_prod (hKU₁ ht) hy)
  exact this.2 (by simp [hψy])

/-- **The period tends to `T₀` (`|M| = 1`).** Under the hypotheses of
`exists_smooth_period`, the least period `T y` of the orbits off the periodic orbit `c` tends to
its least period `T₀` at a point `x₀` of `c` where `dF ≠ 0`. -/
theorem period_tendsto (N : Set E3) (V : E3 → E3) (F T : E3 → ℝ) (Θ : ℝ → E3 → E3)
    (c : ℝ → E3) (T₀ : ℝ) (hN : IsOpen N) (hV : ContDiffOn ℝ ∞ V N) (hF : ContDiffOn ℝ ∞ F N)
    (hT₀ : 0 < T₀) (hc : ∀ t, HasDerivAt c (V (c t)) t) (hper : Function.Periodic c T₀)
    (hinj : Set.InjOn c (Set.Ico 0 T₀)) (hcN : Set.range c ⊆ N)
    (hFV : ∀ y ∈ N, fderiv ℝ F y (V y) = 0) (hdF : ∃ x ∈ Set.range c, fderiv ℝ F x ≠ 0)
    (hTc : ContinuousOn T (N \ Set.range c))
    (horb : ∀ y ∈ N \ Set.range c, 0 < T y ∧ Θ 0 y = y ∧
      (∀ t, Θ t y ∈ N \ Set.range c ∧ HasDerivAt (fun t => Θ t y) (V (Θ t y)) t) ∧
      ∀ t, Θ t y = y ↔ ∃ k : ℤ, t = k * T y)
    (hstab : ∀ W : Set E3, IsOpen W → Set.range c ⊆ W → ∃ W' : Set E3, IsOpen W' ∧
      Set.range c ⊆ W' ∧ ∀ y ∈ W' ∩ N, y ∉ Set.range c → ∀ t, Θ t y ∈ W) :
    ∃ x₀ ∈ Set.range c, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ N \ Set.range c, dist y x₀ < δ →
      |T y - T₀| < ε := by
  obtain ⟨x₁, ⟨u₁, rfl⟩, hdF₁⟩ := hdF
  obtain ⟨u, hu, hcu⟩ := hper.exists_mem_Ico₀ hT₀ u₁
  rw [hcu] at hdF₁
  refine ⟨c u, mem_range_self u, ?_⟩
  have hcd : Differentiable ℝ c := fun t => (hc t).differentiableAt
  have hΓc : IsClosed (range c) := (hper.compact_of_continuous hT₀.ne' hcd.continuous).isClosed
  have hV1 : ∀ y ∈ N, ContDiffAt ℝ 1 V y := fun y hy =>
    (hV.contDiffAt (hN.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hshift : ∀ a t, HasDerivAt (fun t => c (a + t)) (V (c (a + t))) t := fun a t =>
    (hc (a + t)).comp_const_add a t
  have hcmem : ∀ t, c t ∈ N := fun t => hcN (mem_range_self t)
  have hcne : ∀ t ∈ Ioo 0 T₀, c (u + t) ≠ c u := by
    intro t ht h
    rcases lt_or_ge (u + t) T₀ with hlt | hge
    · have := hinj ⟨by linarith [hu.1, ht.1], hlt⟩ hu h
      linarith [ht.1]
    · have h' : c (u + t - T₀) = c u := by rw [hper.sub_eq]; exact h
      have := hinj ⟨by linarith, by linarith [hu.2, ht.2]⟩ hu h'
      linarith [ht.2]
  have he : V (c u) ≠ 0 := by
    intro h0
    have hconst : ∀ s, c (u + s) = c u := fun s =>
      eq_of_ode hV1 (fun t => ⟨hshift u t, hcmem _⟩)
        (fun t => ⟨(by rw [h0]; exact hasDerivAt_const t (c u)), hcmem u⟩)
        (t₀ := 0) (by simp only [add_zero]) s
    exact hcne (T₀ / 2) ⟨by linarith, by linarith⟩ (hconst _)
  -- the orbits off the core
  have hΘsol : ∀ y ∈ N \ range c, ∀ t, HasDerivAt (fun t => Θ t y) (V (Θ t y)) t ∧ Θ t y ∈ N :=
    fun y hy t => ⟨((horb y hy).2.2.1 t).2, ((horb y hy).2.2.1 t).1.1⟩
  obtain ⟨hΘshift, hTinv⟩ := orbit_shift_period hV1 (S := N \ range c) (fun y hy => hy.1) horb
  have hNc : IsOpen (N \ range c) := hN.sdiff hΓc
  -- the flow along the orbit through `x₀ = c u` for one period
  obtain ⟨N₀, hN₀, hx₀N₀, δ, hδ, ψ, hψ, -⟩ := SmoothFlow.exists_flow_along 0 hN hV hT₀.le
    (x₀ := c u) (γ := fun t => c (u + t)) (fun τ _ => ⟨(hshift u τ).hasDerivWithinAt,
      hcmem _⟩) (by simp only [add_zero])
  have hψs : ContDiffOn ℝ ∞ ψ (Ioo (-δ) (T₀ + δ) ×ˢ N₀) :=
    SmoothFlow.contDiffOn_infty_of_isFlow hN hV hN₀ ⟨by linarith, by linarith⟩ hψ
  have hD : IsOpen (Ioo (-δ) (T₀ + δ) ×ˢ N₀) := isOpen_Ioo.prod hN₀
  have h0I : (0 : ℝ) ∈ Ioo (-δ) (T₀ + δ) := ⟨by linarith, by linarith⟩
  have hψ0 : ∀ y ∈ N₀, ψ (0, y) = y := fun y hy => (hψ y hy).1
  have hN₀N : N₀ ⊆ N := fun z hz => by
    have := ((hψ _ hz).2 0 h0I).1
    rwa [(hψ _ hz).1] at this
  have hψcu : ∀ t ∈ Ioo (-δ) (T₀ + δ), ψ (t, c u) = c (u + t) := fun t ht =>
    SmoothFlow.eqOn_Ioo_of_ode hV1 h0I (f := fun t => ψ (t, c u))
      (g := fun t => c (u + t))
      (fun t ht => ⟨((hψ _ hx₀N₀).2 t ht).2, ((hψ _ hx₀N₀).2 t ht).1⟩)
      (fun t _ => ⟨hshift u t, hcmem _⟩)
      (by simp only [(hψ _ hx₀N₀).1, add_zero]) ht
  have hψT : ψ (T₀, c u) = c u := by
    rw [hψcu T₀ ⟨by linarith, by linarith⟩, hper u]
  have hΘψ : ∀ y ∈ N₀, y ∉ range c → ∀ t ∈ Ioo (-δ) (T₀ + δ), Θ t y = ψ (t, y) := by
    intro y hy hyc t ht
    have hyN : y ∈ N \ range c := ⟨hN₀N hy, hyc⟩
    exact SmoothFlow.eqOn_Ioo_of_ode hV1 h0I (f := fun t => Θ t y) (g := fun t => ψ (t, y))
      (fun t _ => hΘsol y hyN t)
      (fun t ht => ⟨((hψ _ hy).2 t ht).2, ((hψ _ hy).2 t ht).1⟩)
      (by simp only [(horb y hyN).2.1, (hψ _ hy).1]) ht
  have hFd : ∀ y ∈ N, HasFDerivAt F (fderiv ℝ F y) y := fun y hy =>
    ((hF.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hFψ : ∀ y ∈ N₀, ∀ t ∈ Ioo (-δ) (T₀ + δ), F (ψ (t, y)) = F y := fun y hy t ht => by
    rw [SmoothFlow.IsFlow.first_integral hψ h0I hFd hFV hy ht, zero_mul, add_zero]
  have hFc : ∀ x ∈ range c, F x = F (c u) := by
    rintro _ ⟨t, rfl⟩
    have hs := toIcoMod_mem_Ico hT₀ 0 (t - u)
    have hct : c t = c (u + toIcoMod hT₀ 0 (t - u)) := by
      rw [← self_sub_toIcoDiv_zsmul,
        show u + (t - u - toIcoDiv hT₀ 0 (t - u) • T₀) = t - toIcoDiv hT₀ 0 (t - u) • T₀ by abel,
        hper.sub_zsmul_eq]
    have hsI : toIcoMod hT₀ 0 (t - u) ∈ Ioo (-δ) (T₀ + δ) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hct, ← hψcu _ hsI, hFψ _ hx₀N₀ _ hsI]
  -- the height over the plane `Σ` through `x₀` orthogonal to `e = V x₀`
  set e := V (c u) with he_def
  have hee : 0 < inner ℝ e e := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 he) 2
  set h₀ : E3 × ℝ → ℝ := fun q => inner ℝ e (ψ (q.2, q.1) - c u) with hh₀
  set O : Set (E3 × ℝ) := {q | q.2 ∈ Ioo (-δ) (T₀ + δ) ∧ q.1 ∈ N₀} with hO
  have hOo : IsOpen O :=
    (isOpen_Ioo.preimage continuous_snd).inter (hN₀.preimage continuous_fst)
  have hh₀s : ContDiffOn ℝ ∞ h₀ O := by
    have h1 : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => ψ (q.2, q.1)) O :=
      hψs.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => ⟨hq.1, hq.2⟩
    exact contDiffOn_const.inner ℝ (h1.sub contDiffOn_const)
  have hh₀d : ∀ y ∈ N₀, ∀ t ∈ Ioo (-δ) (T₀ + δ),
      HasDerivAt (fun s => h₀ (y, s)) (inner ℝ e (V (ψ (t, y)))) t := by
    intro y hy t ht
    have := ((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t
      (((hψ _ hy).2 t ht).2.sub_const (c u)))
    simpa [hh₀, Function.comp_def] using this
  have hpd : ∀ y ∈ N₀, ∀ t ∈ Ioo (-δ) (T₀ + δ),
      fderiv ℝ h₀ (y, t) (0, 1) = inner ℝ e (V (ψ (t, y))) := fun y hy t ht =>
    fderiv_apply_zero_one ((hh₀s.contDiffAt (hOo.mem_nhds ⟨ht, hy⟩)).differentiableAt
      (by simp)) (hh₀d y hy t ht)
  -- the return time `τ` to `Σ` near `T₀`
  set O₁ : Set (E3 × ℝ) := {q | q.2 ∈ Ioo (T₀ / 2) (T₀ + δ) ∧ q.1 ∈ N₀} with hO₁
  have hO₁o : IsOpen O₁ :=
    (isOpen_Ioo.preimage continuous_snd).inter (hN₀.preimage continuous_fst)
  have hO₁O : O₁ ⊆ O := fun q hq => ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
  obtain ⟨ε₁, hε₁, W₁, hW₁, hx₀W₁, τ, hτs, hτ0, hτ, hτO⟩ :=
    exists_implicit_root hO₁o (hh₀s.mono hO₁O) (y₀ := c u) (t₀ := T₀)
      ⟨⟨by linarith, by linarith⟩, hx₀N₀⟩ (by simp only [hh₀, hψT, sub_self, inner_zero_right])
      (by rw [hpd _ hx₀N₀ _ ⟨by linarith, by linarith⟩, hψT]; exact hee)
  -- the time `s₀` to reach `Σ` near `0`
  set δ₀ := min δ (T₀ / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ (by linarith)
  set O₀ : Set (E3 × ℝ) := {q | q.2 ∈ Ioo (-δ₀) δ₀ ∧ q.1 ∈ N₀} with hO₀
  have hO₀o : IsOpen O₀ :=
    (isOpen_Ioo.preimage continuous_snd).inter (hN₀.preimage continuous_fst)
  have hO₀O : O₀ ⊆ O := fun q hq =>
    ⟨⟨by linarith [hq.1.1, min_le_left δ (T₀ / 2)],
      by linarith [hq.1.2, min_le_left δ (T₀ / 2)]⟩, hq.2⟩
  obtain ⟨ε₀, hε₀, W₀, hW₀, hx₀W₀, s₀, hs₀s, hs₀0, hs₀, hs₀O⟩ :=
    exists_implicit_root hO₀o (hh₀s.mono hO₀O) (y₀ := c u) (t₀ := 0)
      ⟨⟨by linarith, by linarith⟩, hx₀N₀⟩
      (by simp only [hh₀, hψ0 _ hx₀N₀, sub_self, inner_zero_right])
      (by rw [hpd _ hx₀N₀ _ h0I, hψ0 _ hx₀N₀]; exact hee)
  have hW₀N₀ : ∀ y ∈ W₀, y ∈ N₀ := fun y hy =>
    (hs₀O y hy 0 ⟨by linarith, by linarith⟩).2
  have hW₁N₀ : ∀ y ∈ W₁, y ∈ N₀ := fun y hy =>
    (hτO y hy T₀ ⟨by linarith, by linarith⟩).2
  have hτD : ∀ y ∈ W₁, ∀ t ∈ Ioo (T₀ - ε₁) (T₀ + ε₁), T₀ / 2 < t ∧ t ∈ Ioo (-δ) (T₀ + δ) :=
    fun y hy t ht => ⟨(hτO y hy t ht).1.1, ⟨by linarith [(hτO y hy t ht).1.1],
      (hτO y hy t ht).1.2⟩⟩
  have hI0 : ∀ t ∈ Ioo (-ε₀) ε₀, t ∈ Ioo (0 - ε₀) (0 + ε₀) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs₀D : ∀ y ∈ W₀, ∀ t ∈ Ioo (-ε₀) ε₀, t ∈ Ioo (-δ) (T₀ + δ) := fun y hy t ht =>
    (hO₀O (hs₀O y hy t (hI0 t ht))).1
  -- on `Σ`, the only root near `0` is `0`
  have hs₀P : ∀ y ∈ W₀, inner ℝ e (y - c u) = 0 → ∀ t ∈ Ioo (-ε₀) ε₀, h₀ (y, t) = 0 →
      t = 0 := by
    intro y hy hyP t ht h
    have h00 : h₀ (y, 0) = 0 := by simp only [hh₀, hψ0 _ (hW₀N₀ y hy)]; exact hyP
    rw [(hs₀ y hy).2.2 t (hI0 t ht) h, ← (hs₀ y hy).2.2 0 ⟨by linarith, by linarith⟩ h00]
  -- no short periods near `x₀` on `Σ`
  set η := min ε₀ ε₁ / 2 with hη
  have hη0 : 0 < η := by have := lt_min hε₀ hε₁; positivity
  have hηε₀ : η < ε₀ := by have := min_le_left ε₀ ε₁; linarith
  have hηε₁ : η < ε₁ := by have := min_le_right ε₀ ε₁; linarith
  obtain ⟨U₂, hU₂, hxU₂, hU₂ne⟩ := exists_no_short_return (η := η) (T₀ := T₀) hN₀
    hψs.continuousOn hx₀N₀ (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun t ht => by
      rw [hψcu t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact hcne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hshort : ∀ y ∈ W₀ ∩ U₂, inner ℝ e (y - c u) = 0 → ∀ t ∈ Ioc 0 (T₀ - ε₁),
      ψ (t, y) ≠ y := by
    rintro y ⟨hy0, hy2⟩ hyP t ht hψy
    rcases lt_or_ge t η with htη | htη
    · have := hs₀P y hy0 hyP t ⟨by linarith [ht.1], by linarith⟩
        (by simp only [hh₀]; rw [hψy]; exact hyP)
      linarith [ht.1]
    · exact hU₂ne y hy2 t ⟨htη, by linarith [ht.2]⟩ hψy
  -- the orbit meets `Σ` near `x₀` only at `x₀`
  have hKc : IsCompact ((fun t => c (u + t)) '' Icc η (T₀ - η)) :=
    isCompact_Icc.image (hcd.continuous.comp (continuous_const.add continuous_id))
  have hnot : c u ∉ (fun t => c (u + t)) '' Icc η (T₀ - η) := by
    rintro ⟨t, ht, h⟩
    exact hcne t ⟨by linarith [ht.1], by linarith [ht.2]⟩ h
  obtain ⟨rd, hrd, hrdb⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl (c u) hnot
  have hcP : ∀ x ∈ range c, dist x (c u) < rd → inner ℝ e (x - c u) = 0 → x = c u := by
    rintro _ ⟨t, rfl⟩ ht hP
    have hs := toIcoMod_mem_Ico hT₀ (-η) (t - u)
    have hct : c t = c (u + toIcoMod hT₀ (-η) (t - u)) := by
      rw [← self_sub_toIcoDiv_zsmul,
        show u + (t - u - toIcoDiv hT₀ (-η) (t - u) • T₀) =
          t - toIcoDiv hT₀ (-η) (t - u) • T₀ by abel,
        hper.sub_zsmul_eq]
    rcases lt_or_ge (toIcoMod hT₀ (-η) (t - u)) η with hsη | hsη
    · have hsI : toIcoMod hT₀ (-η) (t - u) ∈ Ioo (-ε₀) ε₀ :=
        ⟨by linarith [hs.1], by linarith⟩
      have hsD := hs₀D (c u) hx₀W₀ _ hsI
      have h0 := hs₀P (c u) hx₀W₀ (by simp) _ hsI
        (by simp only [hh₀]; rw [hψcu _ hsD, ← hct]; exact hP)
      rw [hct, h0, add_zero]
    · exact absurd ⟨_, ⟨hsη, by linarith [hs.2]⟩, hct.symm⟩ (hrdb ht)
  -- a frame `e, n, m` with `dF(x₀) n = 1`
  obtain ⟨n, m, hLn, hen, hem, hn0, hm0, hdec⟩ := exists_frame he hdF₁ (hFV _ (hcmem u))
  -- the level arcs `b ↦ σ a b` of `F` in `Σ`
  obtain ⟨εA, hεA, WA, hWA, hxWA, α, hαs, hα0, hα⟩ :=
    exists_level_arcs hN hF (hcmem u) (m := m) hLn
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ → E3, σ = fun a b => c u + α (a, b) • n + b • m := ⟨_, rfl⟩
  have hσF : ∀ a b, (a, b) ∈ WA → F (σ a b) = a := by
    intro a b hab
    rw [hσ]; exact (hα _ hab).2.1
  have hσN : ∀ a b, (a, b) ∈ WA → σ a b ∈ N := by
    intro a b hab
    rw [hσ]; exact (hα _ hab).2.2.1
  have hσP : ∀ a b, inner ℝ e (σ a b - c u) = 0 := by
    intro a b
    rw [hσ]
    simp only [add_sub_cancel_left, add_assoc, inner_add_right, inner_smul_right, hen, hem,
      mul_zero, add_zero]
  have hσn : ∀ a b, ‖σ a b - c u‖ ≤ |α (a, b)| * ‖n‖ + |b| * ‖m‖ := by
    intro a b
    rw [hσ]
    simp only [add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  -- coordinates in `Σ`
  obtain ⟨αc, hαc⟩ : ∃ f : E3 → ℝ, f = fun w => inner ℝ (w - c u) n / inner ℝ n n := ⟨_, rfl⟩
  obtain ⟨bc, hbc⟩ : ∃ f : E3 → ℝ, f = fun w => inner ℝ (w - c u) m / inner ℝ m m := ⟨_, rfl⟩
  have hbcc : Continuous bc := by
    rw [hbc]; exact ((continuous_id.sub continuous_const).inner continuous_const).div_const _
  have hid : ∀ w, inner ℝ e (w - c u) = 0 → (F w, bc w) ∈ WA → |αc w| < εA →
      w = σ (F w) (bc w) := by
    intro w hP hW hα'
    have hd := hdec _ hP
    have hroot : F (c u + αc w • n + (F w, bc w).2 • m) = (F w, bc w).1 := by
      simp only [hαc, hbc]
      rw [add_assoc, ← hd, add_sub_cancel]
    have := (hα _ hW).2.2.2 (αc w) hα' hroot
    rw [hσ]
    simp only
    rw [← this, add_assoc]
    simp only [hαc, hbc]
    rw [← hd, add_sub_cancel]
  -- the return map `P`
  obtain ⟨P, hPdef⟩ : ∃ P : E3 → E3, P = fun y => ψ (τ y, y) := ⟨_, rfl⟩
  have hPc : ContinuousOn P W₁ := by
    rw [hPdef]
    refine hψs.continuousOn.comp (hτs.continuousOn.prodMk continuousOn_id) fun y hy => ?_
    exact ⟨(hτD y hy _ (hτ y hy).1).2, hW₁N₀ y hy⟩
  have hPP : ∀ y ∈ W₁, inner ℝ e (P y - c u) = 0 := by
    intro y hy
    have := (hτ y hy).2.1
    rw [hPdef]; exact this
  have hPF : ∀ y ∈ W₁, F (P y) = F y := by
    intro y hy
    rw [hPdef]; exact hFψ y (hW₁N₀ y hy) _ (hτD y hy _ (hτ y hy).1).2
  have hPΘ : ∀ y ∈ W₁, y ∉ range c → P y = Θ (τ y) y := by
    intro y hy hyc
    rw [hPdef, hΘψ y (hW₁N₀ y hy) hyc _ (hτD y hy _ (hτ y hy).1).2]
  have hPx : P (c u) = c u := by rw [hPdef]; simp only; rw [hτ0, hψT]
  -- radii
  have hn' : 0 < ‖n‖ := norm_pos_iff.2 hn0
  have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hτca : ContinuousAt τ (c u) := hτs.continuousOn.continuousAt (hW₁.mem_nhds hx₀W₁)
  obtain ⟨rτ, hrτ, hrτb⟩ := Metric.continuousAt_iff.1 hτca (ε₁ / 4) (by linarith)
  have hFn : ContinuousAt (fun y => fderiv ℝ F y n) (c u) :=
    ((hF.continuousOn_fderiv_of_isOpen hN (by simp)).clm_apply
      continuousOn_const).continuousAt (hN.mem_nhds (hcmem u))
  obtain ⟨rn, hrn, hrnb⟩ := Metric.continuousAt_iff.1 hFn (1 / 2) (by norm_num)
  obtain ⟨r0, hr0, hr0b⟩ := Metric.isOpen_iff.1 (hW₀.inter (hU₂.inter hW₁)) (c u)
    ⟨hx₀W₀, hxU₂, hx₀W₁⟩
  set R0 := min (min r0 rd) (min rτ rn) with hR0def
  have hR0p : 0 < R0 := lt_min (lt_min hr0 hrd) (lt_min hrτ hrn)
  have hR0 : ∀ y, dist y (c u) < R0 → y ∈ W₀ ∧ y ∈ U₂ ∧ y ∈ W₁ ∧ dist y (c u) < rd ∧
      |τ y - T₀| < ε₁ / 4 ∧ 1 / 2 < fderiv ℝ F y n := by
    intro y hy
    have h0 := hr0b (show dist y (c u) < r0 from
      lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 := hrτb (show dist y (c u) < rτ from
      lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := hrnb (show dist y (c u) < rn from
      lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hτ0, Real.dist_eq] at h1
    rw [Real.dist_eq, hLn, abs_lt] at h2
    exact ⟨h0.1, h0.2.1, h0.2.2,
      lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_right _ _)), h1, by linarith [h2.1]⟩
  have hFca : ContinuousAt F (c u) := hF.continuousOn.continuousAt (hN.mem_nhds (hcmem u))
  obtain ⟨ρA, hρA, hρAb⟩ := Metric.isOpen_iff.1 hWA _ hxWA
  obtain ⟨rF, hrF, hrFb⟩ := Metric.continuousAt_iff.1 hFca ρA hρA
  set r₃ := min (min (R0 / 2) rF) (min (ρA * ‖m‖ / 2) (εA * ‖n‖ / 2)) with hr₃def
  have hr₃p : 0 < r₃ := lt_min (lt_min (by linarith) hrF)
    (lt_min (by positivity) (by positivity))
  have hr₃R : r₃ ≤ R0 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hid' : ∀ w, dist w (c u) < r₃ → inner ℝ e (w - c u) = 0 → w = σ (F w) (bc w) := by
    intro w hw hP
    have hwn : ‖w - c u‖ < r₃ := by rw [← dist_eq_norm]; exact hw
    refine hid w hP (hρAb ?_) ?_
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      refine max_lt ?_ ?_
      · have := hrFb (show dist w (c u) < rF from
          lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_right _ _)))
        rwa [Real.dist_eq] at this
      · have h1 : |bc w| ≤ ‖w - c u‖ / ‖m‖ := by rw [hbc]; exact abs_inner_div_le hm0
        have h2 : r₃ ≤ ρA * ‖m‖ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        refine lt_of_le_of_lt h1 ((div_lt_iff₀ hm').2 ?_)
        linarith only [hwn, h2, mul_pos hρA hm']
    · have h1 : |αc w| ≤ ‖w - c u‖ / ‖n‖ := by rw [hαc]; exact abs_inner_div_le hn0
      have h2 : r₃ ≤ εA * ‖n‖ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      refine lt_of_le_of_lt h1 ((div_lt_iff₀ hn').2 ?_)
      linarith only [hwn, h2, mul_pos hεA hn']
  have hPca : ContinuousAt P (c u) := hPc.continuousAt (hW₁.mem_nhds hx₀W₁)
  obtain ⟨r₂', hr₂', hr₂b⟩ := Metric.continuousAt_iff.1 hPca r₃ hr₃p
  set r₂ := min r₂' r₃ with hr₂def
  have hr₂p : 0 < r₂ := lt_min hr₂' hr₃p
  have hr₂3 : r₂ ≤ r₃ := min_le_right _ _
  have hPr : ∀ y, dist y (c u) < r₂ → dist (P y) (c u) < r₃ := by
    intro y hy
    have := hr₂b (lt_of_lt_of_le hy (min_le_left _ _))
    rwa [hPx] at this
  have hαca : ContinuousAt α (F (c u), 0) := hαs.continuousOn.continuousAt (hWA.mem_nhds hxWA)
  obtain ⟨ρα, hρα, hραb⟩ := Metric.continuousAt_iff.1 hαca (r₂ / (2 * ‖n‖)) (by positivity)
  set ρ' := min ρα ρA with hρ'def
  have hρ'p : 0 < ρ' := lt_min hρα hρA
  obtain ⟨rF', hrF', hrF'b⟩ := Metric.continuousAt_iff.1 hFca ρ' hρ'p
  set r₁ := min (min (r₂ / 2) (ρ' * ‖m‖ / 2)) rF' with hr₁def
  have hr₁p : 0 < r₁ := lt_min (lt_min (by linarith) (by positivity)) hrF'
  have hr₁2 : r₁ ≤ r₂ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁ρ : r₁ ≤ ρ' * ‖m‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  set β := r₁ / ‖m‖ with hβ
  have harc : ∀ a b, |a - F (c u)| < ρ' → |b| ≤ β → (a, b) ∈ WA ∧ dist (σ a b) (c u) < r₂ := by
    intro a b ha hb
    have hβρ : β < ρ' := by
      rw [hβ, div_lt_iff₀ hm']
      linarith only [hr₁ρ, mul_pos hρ'p hm']
    have hdist : dist (a, b) (F (c u), (0 : ℝ)) < ρ' := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ha (lt_of_le_of_lt hb hβρ)
    refine ⟨hρAb (lt_of_lt_of_le hdist (min_le_right _ _)), ?_⟩
    have hα' : |α (a, b)| < r₂ / (2 * ‖n‖) := by
      have := hραb (lt_of_lt_of_le hdist (min_le_left _ _))
      rwa [hα0, Real.dist_eq, sub_zero] at this
    have h1 : |α (a, b)| * ‖n‖ < r₂ / 2 := by
      have := mul_lt_mul_of_pos_right hα' hn'
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hn'.ne'] at this
    have h2 : |b| * ‖m‖ ≤ r₁ := by
      have := mul_le_mul_of_nonneg_right hb hm'.le
      rwa [hβ, div_mul_cancel₀ _ hm'.ne'] at this
    rw [dist_eq_norm]
    linarith only [hσn a b, h1, h2, hr₁2]
  -- orbits starting near `x₀` stay away from the annulus `Q` of `Σ`
  set Q : Set E3 := {w | inner ℝ e (w - c u) = 0} ∩ closedBall (c u) r₃ ∩
    {w | r₁ ≤ dist w (c u)} with hQ
  have hQc : IsClosed Q :=
    ((isClosed_eq (continuous_const.inner (continuous_id.sub continuous_const))
      continuous_const).inter isClosed_closedBall).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hr₃d : r₃ < rd := by
    have : R0 ≤ rd := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hcQ : range c ⊆ Qᶜ := by
    intro x hx hxQ
    have hd : dist x (c u) < rd := lt_of_le_of_lt (mem_closedBall.1 hxQ.1.2) hr₃d
    have := hcP x hx hd hxQ.1.1
    have h3 := hxQ.2
    simp only [mem_ofPred_eq] at h3
    rw [this, dist_self] at h3
    linarith
  obtain ⟨W', hW'o, hcW', hW'⟩ := hstab Qᶜ hQc.isOpen_compl hcQ
  obtain ⟨rW, hrW, hrWb⟩ := Metric.isOpen_iff.1 hW'o (c u) (hcW' (mem_range_self u))
  set rk := min r₁ rW with hrkdef
  have hrk : 0 < rk := lt_min hr₁p hrW
  have hrkR : rk < R0 := by
    have : rk ≤ r₁ := min_le_left _ _
    linarith
  -- a period near `T₀` is the return time; no period is `≤ T₀ - ε₁`
  have hbox : ∀ v, dist v (c u) < R0 → inner ℝ e (v - c u) = 0 → v ∉ range c →
      |T v - T₀| < ε₁ → T v = τ v := by
    intro v hv hvP hvc hT
    obtain ⟨-, -, hv1, -, -, -⟩ := hR0 v hv
    have hvN : v ∈ N \ range c := ⟨hN₀N (hW₁N₀ v hv1), hvc⟩
    have hTI : T v ∈ Ioo (T₀ - ε₁) (T₀ + ε₁) := by
      rw [abs_lt] at hT; constructor <;> linarith
    have hret : Θ (T v) v = v := ((horb v hvN).2.2.2 _).2 ⟨1, by simp⟩
    rw [hΘψ v (hW₁N₀ v hv1) hvc _ (hτD v hv1 _ hTI).2] at hret
    exact (hτ v hv1).2.2 _ hTI (by simp only [hh₀]; rw [hret]; exact hvP)
  have hlow : ∀ v, dist v (c u) < R0 → inner ℝ e (v - c u) = 0 → v ∉ range c →
      T₀ - ε₁ < T v := by
    intro v hv hvP hvc
    obtain ⟨hv0, hv2, hv1, -, -, -⟩ := hR0 v hv
    have hvN : v ∈ N \ range c := ⟨hN₀N (hW₁N₀ v hv1), hvc⟩
    by_contra hle
    push Not at hle
    have hTp := (horb v hvN).1
    have hret : Θ (T v) v = v := ((horb v hvN).2.2.2 _).2 ⟨1, by simp⟩
    rw [hΘψ v (hW₁N₀ v hv1) hvc _ ⟨by linarith, by linarith⟩] at hret
    exact hshort v ⟨hv0, hv2⟩ hvP (T v) ⟨hTp, hle⟩ hret
  have hr₁R : ∀ y, dist y (c u) < r₁ → dist y (c u) < R0 ∧ dist y (c u) < r₂ ∧
      dist y (c u) < r₃ := fun y hy => ⟨by linarith, by linarith, by linarith⟩
  -- off the level of the core: the period is the return time
  have hkey1 : ∀ y, dist y (c u) < rk → inner ℝ e (y - c u) = 0 → y ∉ range c →
      F y ≠ F (c u) → T y = τ y := by
    intro y hy hyP hyc hFy
    clear * - hy hyP hyc hFy hFc hN₀N hPF hPP hPc hPr hPΘ hR0 hTc hW' hW₁N₀ harc hbc hbcc hbox
      hid' hlow hm' hm0 horb hrF'b hrWb hr₁R hΘshift hαs hβ hσ hσF hσN hσP hτ hτD
      hT₀ hε₁ hR0p hr₃p hr₂p hr₁p hr₂3 hr₃R hr₁2
    have hyr₁ : dist y (c u) < r₁ := lt_of_lt_of_le hy (min_le_left _ _)
    have hyW' : y ∈ W' := hrWb (lt_of_lt_of_le hy (min_le_right _ _))
    have hyR := hr₁R y hyr₁
    have hy1 : y ∈ W₁ := (hR0 y hyR.1).2.2.1
    have hyN : y ∈ N \ range c := ⟨hN₀N (hW₁N₀ y hy1), hyc⟩
    -- the iterates of `P` stay in the small disc
    have hit : ∀ k, dist (P^[k] y) (c u) < r₁ ∧ inner ℝ e (P^[k] y - c u) = 0 ∧
        F (P^[k] y) = F y ∧ ∃ t, P^[k] y = Θ t y := by
      intro k
      induction k with
      | zero => exact ⟨hyr₁, hyP, rfl, 0, ((horb y hyN).2.1).symm⟩
      | succ k ih =>
        obtain ⟨hk1, hkP, hkF, t, ht⟩ := ih
        rw [Function.iterate_succ_apply']
        have hz1 : P^[k] y ∈ W₁ := (hR0 _ (hr₁R _ hk1).1).2.2.1
        have hzc : P^[k] y ∉ range c := by rw [ht]; exact ((horb y hyN).2.2.1 t).1.2
        have hPz : P (P^[k] y) = Θ (t + τ (P^[k] y)) y := by
          rw [hPΘ _ hz1 hzc, ← hΘshift y hyN, ← ht]
        have hPd : dist (P (P^[k] y)) (c u) < r₃ := hPr _ (hr₁R _ hk1).2.1
        have hPQ : P (P^[k] y) ∈ Qᶜ := by rw [hPz]; exact hW' y ⟨hyW', hyN.1⟩ hyc _
        refine ⟨?_, hPP _ hz1, by rw [hPF _ hz1, hkF], t + τ (P^[k] y), hPz⟩
        by_contra hge
        push Not at hge
        exact hPQ ⟨⟨hPP _ hz1, mem_closedBall.2 hPd.le⟩, hge⟩
    obtain ⟨a, ha⟩ : ∃ a, a = F y := ⟨_, rfl⟩
    have haρ : |a - F (c u)| < ρ' := by
      have := hrF'b (show dist y (c u) < rF' from lt_of_lt_of_le hyr₁ (min_le_right _ _))
      rwa [Real.dist_eq, ← ha] at this
    have harc' : ∀ b ∈ Icc (-β) β, (a, b) ∈ WA ∧ dist (σ a b) (c u) < r₂ := fun b hb =>
      harc a b haρ (abs_le.2 ⟨hb.1, hb.2⟩)
    have hσR : ∀ b ∈ Icc (-β) β, σ a b ∈ W₁ := fun b hb =>
      (hR0 _ (lt_of_lt_of_le (harc' b hb).2 (by linarith))).2.2.1
    have hσc : ContinuousOn (fun b => σ a b) (Icc (-β) β) := by
      rw [hσ]
      exact (continuousOn_const.add ((hαs.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun b hb => (harc' b hb).1).smul
        continuousOn_const)).add (continuousOn_id.smul continuousOn_const)
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun b => bc (P (σ a b)) := ⟨_, rfl⟩
    have hgc : ContinuousOn g (Icc (-β) β) := by
      rw [hg]
      exact hbcc.comp_continuousOn (hPc.comp hσc fun b hb => hσR b hb)
    have hbk : ∀ k, bc (P^[k] y) ∈ Icc (-β) β := by
      intro k
      have h1 : |bc (P^[k] y)| ≤ ‖P^[k] y - c u‖ / ‖m‖ := by
        rw [hbc]; exact abs_inner_div_le hm0
      have h2 : ‖P^[k] y - c u‖ / ‖m‖ < β := by
        rw [hβ]
        exact div_lt_div_of_pos_right (by rw [← dist_eq_norm]; exact (hit k).1) hm'
      exact abs_le.1 (by linarith)
    have hzk : ∀ k, P^[k] y = σ a (bc (P^[k] y)) := by
      intro k
      have := hid' (P^[k] y) (hr₁R _ (hit k).1).2.2 (hit k).2.1
      rwa [(hit k).2.2.1, ← ha] at this
    obtain ⟨bs, hbs, hgbs⟩ := exists_fixed_of_iterates hgc hbk (fun k => by
      rw [Function.iterate_succ_apply', hg]
      simp only
      rw [← hzk k])
    -- the fixed point `zs` of `P` on the arc
    obtain ⟨zs, hzs⟩ : ∃ z, z = σ a bs := ⟨_, rfl⟩
    have hbsW := harc' bs hbs
    have hzs1 : zs ∈ W₁ := hzs ▸ hσR bs hbs
    have hzsR : dist zs (c u) < R0 := by rw [hzs]; linarith [hbsW.2]
    have hzsF : F zs = a := by rw [hzs]; exact hσF a bs hbsW.1
    have hzsc : zs ∉ range c := by
      intro h
      have := hFc _ h
      rw [hzsF, ha] at this
      exact hFy this
    have hPzs : P zs = zs := by
      have h1 := hid' (P zs) (hPr _ (by rw [hzs]; exact hbsW.2)) (hPP zs hzs1)
      rw [hPF zs hzs1, hzsF] at h1
      have h2 : bc (P zs) = bs := by
        have := hgbs
        rw [hg] at this
        rw [hzs]
        exact this
      rw [h1, h2, hzs]
    have hzsN : zs ∈ N \ range c := ⟨hN₀N (hW₁N₀ zs hzs1), hzsc⟩
    have hTzs : T zs ≤ τ zs := by
      have hret : Θ (τ zs) zs = zs := by rw [← hPΘ zs hzs1 hzsc]; exact hPzs
      obtain ⟨k, hk⟩ := ((horb zs hzsN).2.2.2 _).1 hret
      have hτp : 0 < τ zs := by linarith [(hτD zs hzs1 _ (hτ zs hzs1).1).1]
      have hTp := (horb zs hzsN).1
      have hk1 : (1 : ℝ) ≤ k := by
        have : (0 : ℝ) < k := by
          by_contra h
          push Not at h
          nlinarith
        exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast this)
      nlinarith
    have hτzs : τ zs < T₀ + ε₁ / 4 := by
      have := (hR0 zs hzsR).2.2.2.2.1
      rw [abs_lt] at this
      linarith
    -- continuity of `T` along the arc and the gap in the periods
    have hyb : y = σ a (bc y) := by rw [ha]; exact hid' y hyR.2.2 hyP
    have hbyI : bc y ∈ Icc (-β) β := by simpa using hbk 0
    have hsub : uIcc bs (bc y) ⊆ Icc (-β) β := uIcc_subset_Icc hbs hbyI
    have hTσ : ContinuousOn (fun b => T (σ a b)) (uIcc bs (bc y)) := by
      refine hTc.comp (hσc.mono hsub) fun b hb => ?_
      have hbW := harc' (b) (hsub hb)
      refine ⟨hσN a b hbW.1, fun h => hFy ?_⟩
      rw [← ha, ← hσF a b hbW.1]
      exact hFc _ h
    have hTlt : T y < T₀ + ε₁ := by
      by_contra hge
      push Not at hge
      have hmem : T₀ + ε₁ / 2 ∈ uIcc ((fun b => T (σ a b)) bs) ((fun b => T (σ a b)) (bc y)) := by
        simp only
        rw [← hzs, ← hyb]
        exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      obtain ⟨b', hb', hTb'⟩ := intermediate_value_uIcc hTσ hmem
      simp only at hTb'
      have hbW := harc' b' (hsub hb')
      have hvR : dist (σ a b') (c u) < R0 := by linarith [hbW.2]
      have hvc : σ a b' ∉ range c := by
        intro h
        have := hFc _ h
        rw [hσF a b' hbW.1, ha] at this
        exact hFy this
      have h1 := hbox (σ a b') hvR (hσP a b') hvc (by
        rw [hTb', abs_lt]; constructor <;> linarith)
      have h2 := (hR0 _ hvR).2.2.2.2.1
      rw [← h1, hTb', abs_lt] at h2
      linarith [h2.2]
    have hTgt := hlow y hyR.1 hyP hyc
    exact hbox y hyR.1 hyP hyc (by rw [abs_lt]; constructor <;> linarith)
  -- on the level of the core: by continuity from the nearby levels along `n`
  have hkey : ∀ y, dist y (c u) < rk → inner ℝ e (y - c u) = 0 → y ∉ range c →
      T y = τ y := by
    intro y hy hyP hyc
    clear * - hy hyP hyc hFc hFd hNc hN₀N hR0 hTc hW₁ hW₁N₀ hen hkey1 hrkR hτs hrk hR0p hn'
    by_cases hFy : F y = F (c u)
    swap
    · exact hkey1 y hy hyP hyc hFy
    have hyR : dist y (c u) < R0 := lt_trans hy hrkR
    have hy1 : y ∈ W₁ := (hR0 y hyR).2.2.1
    have hyN : y ∈ N \ range c := ⟨hN₀N (hW₁N₀ y hy1), hyc⟩
    have hTca : ContinuousAt T y := hTc.continuousAt (hNc.mem_nhds hyN)
    have hτy : ContinuousAt τ y := hτs.continuousOn.continuousAt (hW₁.mem_nhds hy1)
    have hlim : Tendsto (fun s : ℝ => y + s • n) (𝓝[>] 0) (𝓝 y) := by
      have h : Tendsto (fun s : ℝ => y + s • n) (𝓝 0) (𝓝 (y + (0 : ℝ) • n)) :=
        (continuous_const.add (continuous_id.smul continuous_const) :
          Continuous fun s : ℝ => y + s • n).tendsto 0
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    set s₁ := (rk - dist y (c u)) / (‖n‖ + 1) with hs₁
    have hs₁p : 0 < s₁ := div_pos (by linarith) (by linarith)
    have hdt : ∀ t, 0 ≤ t → t < s₁ → dist (y + t • n) (c u) < rk := by
      intro t ht0 ht1
      have h1 : dist (y + t • n) (c u) ≤ t * ‖n‖ + dist y (c u) := by
        calc dist (y + t • n) (c u) ≤ dist (y + t • n) y + dist y (c u) := dist_triangle _ _ _
          _ = t * ‖n‖ + dist y (c u) := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht0]
      have h2 : t * (‖n‖ + 1) < rk - dist y (c u) := by
        rw [hs₁, lt_div_iff₀ (by linarith)] at ht1
        exact ht1
      nlinarith
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), T (y + s • n) = τ (y + s • n) := by
      filter_upwards [Ioo_mem_nhdsGT hs₁p] with s hs
      have hd := hdt s hs.1.le hs.2
      have hP' : inner ℝ e (y + s • n - c u) = 0 := by
        rw [add_sub_right_comm, inner_add_right, hyP, inner_smul_right, hen, mul_zero, add_zero]
      have hmemN : ∀ t ∈ Icc 0 s, y + t • n ∈ N := fun t ht =>
        hN₀N (hW₁N₀ _ (hR0 _ (lt_trans (hdt t ht.1 (lt_of_le_of_lt ht.2 hs.2)) hrkR)).2.2.1)
      have hderiv : ∀ t ∈ Icc 0 s, HasDerivAt (fun t => F (y + t • n))
          (fderiv ℝ F (y + t • n) n) t := by
        intro t ht
        have h1 : HasDerivAt (fun t : ℝ => y + t • n) n t := by
          simpa using ((hasDerivAt_id t).smul_const n).const_add y
        exact (hFd _ (hmemN t ht)).comp_hasDerivAt t h1
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => F (y + t • n))
        (fun t => fderiv ℝ F (y + t • n) n) hs.1
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
      have hpos : 1 / 2 < fderiv ℝ F (y + t • n) n :=
        (hR0 _ (lt_trans (hdt t ht.1.le (lt_trans ht.2 hs.2)) hrkR)).2.2.2.2.2
      simp only [zero_smul, add_zero, sub_zero] at hslope
      have hF' : F (c u) < F (y + s • n) := by
        rw [hslope, lt_div_iff₀ hs.1] at hpos
        linarith [hs.1]
      refine hkey1 _ hd hP' (fun h => ?_) hF'.ne'
      have := hFc _ h
      linarith
    exact tendsto_nhds_unique (hTca.tendsto.comp hlim)
      ((hτy.tendsto.comp hlim).congr' (hev.mono fun s hs => hs.symm))
  -- every point near `x₀` reaches `Σ` in a short time
  intro ε hε
  obtain ⟨rε, hrε, hrεb⟩ := Metric.continuousAt_iff.1 hτca ε hε
  have hs₀ca : ContinuousAt s₀ (c u) := hs₀s.continuousOn.continuousAt (hW₀.mem_nhds hx₀W₀)
  have hψca : ContinuousAt ψ (s₀ (c u), c u) :=
    hψs.continuousOn.continuousAt (hD.mem_nhds (by rw [hs₀0]; exact ⟨h0I, hx₀N₀⟩))
  have hzca : ContinuousAt (fun y => ψ (s₀ y, y)) (c u) :=
    hψca.comp (f := fun y => (s₀ y, y)) (hs₀ca.prodMk continuousAt_id)
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousAt_iff.1 hzca (min rk rε) (lt_min hrk hrε)
  refine ⟨min δ₁ R0, lt_min hδ₁ hR0p, fun y hy hyd => ?_⟩
  have hyR : dist y (c u) < R0 := lt_of_lt_of_le hyd (min_le_right _ _)
  have hy0 : y ∈ W₀ := (hR0 y hyR).1
  have hyN₀ := hW₀N₀ y hy0
  have hsI := (hs₀ y hy0).1
  have hsD : s₀ y ∈ Ioo (-δ) (T₀ + δ) :=
    hs₀D y hy0 _ ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  have hz : dist (ψ (s₀ y, y)) (ψ (s₀ (c u), c u)) < min rk rε :=
    hδ₁b (lt_of_lt_of_le hyd (min_le_left _ _))
  rw [hs₀0, hψ0 _ hx₀N₀] at hz
  have hzP : inner ℝ e (ψ (s₀ y, y) - c u) = 0 := (hs₀ y hy0).2.1
  have hzΘ : ψ (s₀ y, y) = Θ (s₀ y) y := (hΘψ y hyN₀ hy.2 _ hsD).symm
  have hzc : ψ (s₀ y, y) ∉ range c := by rw [hzΘ]; exact ((horb y hy).2.2.1 _).1.2
  have hT := hkey _ (lt_of_lt_of_le hz (min_le_left _ _)) hzP hzc
  rw [hzΘ, hTinv y hy] at hT
  rw [hT, ← hzΘ]
  have := hrεb (lt_of_lt_of_le hz (min_le_right _ _))
  rwa [hτ0, Real.dist_eq] at this

end QS.CoreAction
