module

public import QS.Proofs.BinormalMixedRigidityWitnessExpansion
public import QS.Proofs.BinormalMixedRigidityWitnessRays
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

/-! Weighted dilation (u,z) ↦ (s²u,sz) follows the parabolas tangent to
the minimizing curve. Its derivative of the primitive starts in weight four
with (u+2z²)²/2. The remainder in weight six is strictly positive on u = −2z². -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample RankDisk.Gauge Set Filter Topology
open scoped ContDiff

noncomputable section

private theorem identity (u z a b c : ℝ)
    (ha : mix.d0 (1+u) = 1/4*u + u^2*a)
    (hb : mix.c1 (1+u) = 1/2*u + u^2*b)
    (hc : mix.d1 (1+u) = 1/2 + u*c) :
    let A := 2*a
    let B := 2*(b+c) - 120*z^2
    let w := u+2*z^2
    weighted mix u z =
      (1/2 + A*(u-4*z^2) + B*z^2)*w^2 +
      (12*A - 4*B)*w*z^4 + (24+32*u - 8*A + 4*B)*z^6 := by
  dsimp only
  rw [weighted,Axi.Pv,Axi.Zv,ha,hb,hc]
  simp only [mix]
  ring

private theorem positive_form (u z L M N : ℝ)
    (h : 0 < u^2 + z^2) (hL : 0 < L) (hD : 0 < 4*L*N - M^2*z^2) :
    0 < L*(u+2*z^2)^2 + M*(u+2*z^2)*z^4 + N*z^6 := by
  by_cases hz : z = 0
  · subst z
    simpa using mul_pos hL (show 0 < u^2 by simpa using h)
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*L by positivity)
  have he : 4*L*(L*(u+2*z^2)^2 + M*(u+2*z^2)*z^4 + N*z^6) =
      (2*L*(u+2*z^2)+M*z^4)^2 + (4*L*N-M^2*z^2)*z^6 := by ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (by positivity))

theorem weighted_pos : ∀ᶠ p : Plane in 𝓝 0,
    0 < p.1^2+p.2^2 → 0 < weighted mix p.1 p.2 := by
  obtain ⟨a,sa,a0,ha⟩ := d0_expansion
  obtain ⟨b,sb,b0,hb⟩ := c1_expansion
  obtain ⟨c,sc,c0',hc⟩ := d1_expansion
  let A (p : Plane) := 2*a p.1
  let B (p : Plane) := 2*(b p.1 + c p.1) - 120*p.2^2
  let L (p : Plane) := 1/2 + A p*(p.1-4*p.2^2) + B p*p.2^2
  let M (p : Plane) := 12*A p - 4*B p
  let N (p : Plane) := 24+32*p.1 - 8*A p + 4*B p
  let D (p : Plane) := 4*L p*N p - M p^2*p.2^2
  have hf : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have ca : ContinuousAt (fun p : Plane => a p.1) 0 := sa.zero.continuousAt.tendsto.comp hf
  have cb : ContinuousAt (fun p : Plane => b p.1) 0 := sb.zero.continuousAt.tendsto.comp hf
  have cc : ContinuousAt (fun p : Plane => c p.1) 0 := sc.zero.continuousAt.tendsto.comp hf
  have cA : ContinuousAt A 0 := continuousAt_const.mul ca
  have cB : ContinuousAt B 0 :=
    (continuousAt_const.mul (cb.add cc)).sub (continuousAt_const.mul (continuousAt_snd.pow 2))
  have cL : ContinuousAt L 0 := by unfold L; fun_prop
  have cM : ContinuousAt M 0 := by unfold M; fun_prop
  have cN : ContinuousAt N 0 := by unfold N; fun_prop
  have cD : ContinuousAt D 0 := by unfold D; fun_prop
  have hL : 0 < L 0 := by norm_num [L]
  have hD : 0 < D 0 := by norm_num [D,N,L,A,B,a0,b0,c0']
  filter_upwards [hf.eventually ha,hf.eventually hb,hf.eventually hc,
    cL.eventually (lt_mem_nhds hL), cD.eventually (lt_mem_nhds hD)] with p ea eb ec l d h
  rw [identity _ _ _ _ _ ea eb ec]
  exact positive_form _ _ (L p) (M p) (N p) h l d

theorem mid_bound : ∀ᶠ u : ℝ in 𝓝 0, 0 < u →
    4 * mix.d0 (1+u)^2 ≤ u / (1+u) := by
  obtain ⟨a,sa,_,ha⟩ := d0_expansion
  let f (u : ℝ) := 4*u*(1/4 + u*a u)^2*(1+u)
  have ca := sa.zero.continuousAt
  have cf : ContinuousAt f 0 := by unfold f; fun_prop
  filter_upwards [ha,cf.eventually (gt_mem_nhds (show f 0 < 1 by norm_num [f]))]
    with u hu hf hp
  rw [hu,le_div_iff₀ (by positivity)]
  calc
    _ = u * f u := by unfold f; ring
    _ ≤ _ := mul_le_of_le_one_right hp.le (le_of_lt hf)

theorem region_exists : ∃ r b, Region mix r b := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp weighted_pos
  obtain ⟨T,hT,hm⟩ := Metric.mem_nhds_iff.mp mid_bound
  obtain ⟨r,hr,hlt⟩ := exists_between (lt_min (lt_min hR hT) one_pos)
  have hrR := (lt_min_iff.mp (lt_min_iff.mp hlt).1).1
  have hrT := (lt_min_iff.mp (lt_min_iff.mp hlt).1).2
  have hr1 := (lt_min_iff.mp hlt).2
  refine ⟨r,Local.region ⟨good,c0,hr,by nlinarith,?_,?_⟩⟩
  · intro u z hp hl
    apply hsub (a := (u,z)) _ hp
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg z],by nlinarith [sq_nonneg z]⟩,
      abs_lt.mpr ⟨by nlinarith [sq_nonneg u],by nlinarith [sq_nonneg u]⟩⟩
  · intro u hu hur
    exact hm (a := u) (by rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos hu]; linarith) hu

end
end QS.BinormalMixedRigidityWitness
