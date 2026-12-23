module

public import QS.Proofs.FlatFrontierSeqMode
public import QS.Proofs.FlatFrontierFrequency
public import QS.Proofs.FlatFrontierSignal
import QS.Proofs.FlatFrontierDisplace
import QS.Proofs.FlatFrontierModeLocal
import QS.Proofs.ZeroJoinDecay
import Mathlib.Analysis.Fourier.AddCircle

/-! A large Fourier source selects active levels, one slope component
at each index. Weighted source bounds make the slope subpower. -/

@[expose] public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar FrontierMarked FrontierRows FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} {G : E3 → E3} {ε : ℝ} {k : ℤ × ℤ} {q : Sample d}

structure Active (q : Sample d) (ε : ℝ) (k : ℤ × ℤ) where
  J : ℕ → Set ℝ
  r : ℕ → ℝ
  ok : ∀ᶠ i in atTop, d.IsSlopeComponent ε k (J i) (r i) ∧ q.x i ∈ J i

theorem read_modes (hv : d.Valid) (hG : d.IsLevelMap ε G) (hc : d.ClosureRules)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) (hb : d.ScalarBound 1 f) :
    d.ModeBound 1 {modesOf (read d G f)} :=
  ScalarBound.modes (f := f ∘ G) hv (read_bound hv hG hc hf hb)

theorem mode_zero {f : Modes} (h : d.ModeBound 1 {f}) (L : ℝ → ℝ → Prop) :
    ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, d.F τ = 0 → ∀ x ∈ Icc 0 τ, L τ x →
      ∀ m n, n ≠ 0 → f n (x,m) = 0 := by
  obtain ⟨C,-,η,hη,h⟩ := h.2 0 0 (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨η,hη,fun τ ht hz x hx _ m n hn => ?_⟩
  have he := h τ ht _ rfl n hn (x,m) hx 0 le_rfl
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,hz,
    Real.zero_rpow (by norm_num : (1:ℝ) - 1/2 ≠ 0),mul_zero] at he
  exact norm_le_zero_iff.mp he

theorem Sample.selected (hJ2 : IsodynamicJoinShear) (hv : d.Valid)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (hG : d.IsLevelMap ε G)
    (hk : d.IsComplement k) (hc : d.ClosureRules)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f d.V) (hb : d.ScalarBound 1 f)
    (hcase : f = d.sigmaA ∨ f = d.source) (hbig : q.Big (modesOf (read d G f))) :
    Nonempty (Active q ε k) := by
  obtain ⟨a,ha,ho,hline,hz⟩ := FlatFrontierComponents.components hJ2 d hv hj k hk
  have hh : ∀ᶠ i in atTop, ∃ J r, d.IsSlopeComponent ε k J r ∧ q.x i ∈ J := by
    filter_upwards [q.levels (half_pos ha.1),q.levels (half_pos hG.width)] with i hi hi'
    have hε : q.x i < ε := hi'.2.trans_lt (half_lt_self hG.width)
    have h₀ : q.x i < a := hi.2.trans_lt (half_lt_self ha.1)
    have hac : q.x i ∈ d.active := by
      by_contra hna
      apply hbig.1 i
      apply norm_le_zero_iff.mp
      apply norm_fourierCoeffOn_le
      intro φ _
      let y := (q.x i,q.m i,φ)
      rcases hi.1.eq_or_lt with he|he
      · have hb' := FlatFrontierLevel.bound_zero hv (read_bound hv hG hc hf hb) rfl
          (y := y) ⟨⟨hi.1,he.ge⟩,trivial⟩ 0
        rw [norm_iteratedFDeriv_zero] at hb'
        exact hb'.le
      have hy : d.χ y ∈ d.slab ε :=
        ⟨y,⟨⟨he.le,hε.le⟩,trivial⟩,rfl⟩
      have hY := hG.maps _ hy
      have hy' : d.Ψ (G (d.χ y)) = q.x i :=
        (hG.level _ hy).trans (hv.chart _ (box_of_level hv hG ⟨he.le,hε.le⟩)).2.2.2.1
      have hflat : iteratedFDeriv ℝ 0 f (G (d.χ y)) = 0 := by
        rcases hcase with rfl|rfl
        · exact by_contra fun h => hna ⟨he,_,hY,hy',0,h⟩
        · exact hz _ ⟨he,h₀.le⟩ hna _ hY hy' 0
      have hr := congrArg norm hflat
      rw [norm_iteratedFDeriv_zero,norm_zero] at hr
      change ‖(f (G (d.χ y)) : ℂ)‖ ≤ 0
      rw [Complex.norm_real,hr]
    have hx : q.x i ∈ (d.active ∩ Ioo 0 a) ∩ Ioo 0 ε := ⟨⟨hac,hac.1,h₀⟩,hac.1,hε⟩
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((ho.inter isOpen_Ioo).mem_nhds hx)
    let J := Metric.ball (q.x i) δ
    have hJ : IsPreconnected J := (convex_ball _ _).isPreconnected
    obtain ⟨r,-,hσ,hs⟩ := hline J (hd.trans inter_subset_left) hJ
    exact ⟨J,r,⟨fun _ h => ⟨(hd h).1.1,(hd h).2⟩,Metric.isOpen_ball,hJ,hσ,hs⟩,
      Metric.mem_ball_self hδ⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  choose! J r hr using hN
  exact ⟨J,r,eventually_atTop.2 ⟨N,hr⟩⟩

theorem Active.slope_slow (u : Active q ε k) (hbig : q.Big (d.sigmaMode G))
    (h : d.BoundOn 1 {p | ∃ J r, d.IsSlopeComponent ε k J r ∧
      p = (J, fun y => ((slopeNorm r ^ 1 : ℝ) : ℂ) * d.sigma G y)}) :
    q.scale.Ord 0 (fun i => (u.r i : ℂ)) := by
  have ht : q.scale.Ord 1 (fun i => (u.r i : ℂ) * q.amp (d.sigmaMode G) i) := by
    apply Scale.ord_of_gamma zero_lt_one
    intro γ h0 h1 hγ
    obtain ⟨C,-,η,hη,hb⟩ := h.2 0 γ h0 h1 hγ
    refine ⟨C,?_⟩
    filter_upwards [q.shrink hη.1,u.ok] with i hi hu
    have hr : |u.r i| ≤ slopeNorm (u.r i) := by
      rw [slopeNorm,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
      linarith
    have hs : ‖(u.r i : ℂ)‖ ≤ ‖((slopeNorm (u.r i)^1 : ℝ) : ℂ)‖ := by
      simpa [abs_of_pos (slopeNorm_pos _)] using hr
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ?_
    rw [← norm_mul,Sample.amp,sigmaMode,modesOf,← fourierCoeffOn.const_mul]
    apply norm_fourierCoeffOn_le
    intro φ _
    have H := hb _ hi _ ⟨_,_,hu.1,rfl⟩ (q.x i,q.m i,φ) ⟨q.lev i,trivial⟩ hu.2 0 le_rfl
    rwa [norm_iteratedFDeriv_zero] at H
  exact ((ht.mul hbig.recip).weaken (by norm_num : (0 : ℝ) ≤ 1 + -1)).congr
    (Eventually.of_forall fun i => by simp [hbig.1 i])

end QS.FrontierSeq
