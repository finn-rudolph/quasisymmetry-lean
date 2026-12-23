module

public import QS.Proofs.CoreZeroGainGeometry
public import QS.Proofs.CoreZeroGainRun
import QS.Proofs.CoreZeroPhaseCost
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformity around the period. A single pair of real numbers a,k
is used in every norm inequality on one orbit. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

theorem all_phases {p : ℕ → ℝ → Prop}
    (h : ∀ t, Phases t → ∀ᶠ i in atTop, p i (t i)) :
    ∀ᶠ i in atTop, ∀ v ∈ time, p i v := by
  classical
  have ex (i : ℕ) : ∃ v ∈ time, p i v → ∀ u ∈ time, p i u := by
    by_cases k : ∀ u ∈ time, p i u
    · exact ⟨0,⟨le_rfl,period_pos.le⟩,fun _ => k⟩
    push Not at k
    obtain ⟨v,hv,r⟩ := k
    exact ⟨v,hv,fun hv => (r hv).elim⟩
  choose t ht top using ex
  exact (h t ht).mono top

namespace Run

variable (r : Run)

def σ := r.a + r.k
def alt (t : ℕ → ℝ) (h : Phases t) : Frame :=
  ⟨r.b,r.W,r.hw,r.hs,r.b.atPhase r.z t,r.hz.crit t h⟩

theorem sigma_nn (i) : 0 ≤ r.σ i := add_nonneg (norm_nonneg _) (abs_nonneg _)

theorem sigma_vanish : Tendsto r.σ atTop (𝓝 0) :=
  r.frame.signal_small.trans_tendsto r.frame.size_tends

theorem uniform_size :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ v ∈ time, size r.b.Ψ (r.sample i v) ≤ C * r.σ i := by
  obtain ⟨A,p,h⟩ := r.frame.size_of_signal.exists_pos
  obtain ⟨C,c,k⟩ := Cylinder.phase_bound r.b
  have e : ∀ᶠ i in atTop, ∀ v ∈ time,
      ∀ s ∈ Icc (-period) period, Cylinder.cost (r.b.Φ s) (r.sample i v) ≤ C := by
    apply all_phases
    exact fun t ht => (r.hz.crit t ht).near (eventually_nhdsSet_iff_forall.mp k)
  refine ⟨C*A,mul_pos c p,?_⟩
  filter_upwards [h.bound,e] with i hi he v hv
  change ‖r.frame.s i‖ ≤ A * ‖r.σ i‖ at hi
  rw [Frame.s,norm_sizes,Real.norm_of_nonneg (r.sigma_nn i)] at hi
  have hu := (r.hw.within (r.hz.base i)).1
  have hp := r.b.core.extended.action.mem hu v
  have b := (Cylinder.size_translate (b := r.b) hp (-v)).trans
    (mul_le_mul_of_nonneg_right (he v hv (-v) (by
      constructor <;> linarith [hv.1,hv.2,period_pos])) (size_nonneg _ _))
  change size r.b.Ψ (r.sample i v) ≤ C * size r.b.Ψ (r.b.Φ (-v) (r.b.Φ v (r.z i))) at b
  rw [r.b.core.extended.action.comp_apply hu,neg_add_cancel] at b
  rw [mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left hi c.le)

theorem small_drift (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v ∈ time, ‖fderiv ℝ r.b.Ψ (r.sample i v)‖ ≤ ε*r.σ i := by
  obtain ⟨C,hc,h⟩ := r.uniform_size
  apply all_phases
  intro t ht
  have s := (r.hz.crit _ ht).small.bound (div_pos he hc)
  filter_upwards [h,s] with i hi hs
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_sizes] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (hi (t i) (ht i)) (div_pos he hc).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']))

theorem recover {m n : ℕ} (h : n < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ v,
      ‖iteratedFDeriv ℝ n (r.b.K - fit r.b.K (r.z i)) (r.sample i v)‖ ≤ C * r.mass m i := by
  obtain ⟨D,hd,hn⟩ := r.hw.exists_prim
  obtain ⟨V,T,hv,ct,inc,sub,mem⟩ := hd.orbit_compact
  obtain ⟨C,pc,hc⟩ := hd.derivative_bound hn ct inc h
  refine ⟨C,pc,?_⟩
  filter_upwards [r.frame.hc.close V hv.open_fit hv.around] with i hi v
  change r.sample i 0 ∈ V at hi
  rw [r.at_zero] at hi
  exact hc _ (sub hi) _ (mem _ hi v)

theorem cost {t} (ht : Phases t) :
    (r.alt t ht).JetCost (fun i => (r.mass 4 i : ℂ)) := by
  apply (r.alt t ht).cost (z := r.z)
  intro m hm
  obtain ⟨C,_,h⟩ := r.recover (m := 4) (n := m) (by omega)
  refine IsBigO.of_bound C ?_
  filter_upwards [h] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _), Complex.norm_real,Real.norm_of_nonneg (r.positive _ _)]
  exact hi (t i)

end Run
end
end QS.CoreZero.Orbit
