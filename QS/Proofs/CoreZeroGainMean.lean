module

public import QS.Proofs.CoreZeroGainGood
public import QS.Proofs.CoreZeroGainIntegrate
import QS.Proofs.CoreZeroKernelDomain
import QS.Lib.ParametricIntegral
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control of the period mean before any pressure estimates.
We get O(M_{j−1}), even if the shear vanishes. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

theorem finite_constants {P : ℕ → ℝ → Prop} {l h : ℕ}
    (a : ∀ j, l ≤ j → j ≤ h → ∃ C : ℝ, ∀ D, C ≤ D → P j D) :
    ∃ C : ℝ, 0 < C ∧ ∀ D, C ≤ D → ∀ j, l ≤ j → j ≤ h → P j D := by
  classical
  suffices f : ∀ s : Finset ℕ, ∃ C : ℝ, 0 < C ∧ ∀ D, C ≤ D → ∀ j ∈ s,
      l ≤ j → j ≤ h → P j D by
    obtain ⟨C,hc,b⟩ := f (Finset.Icc l h)
    exact ⟨C,hc,fun D hD j lo hi => b D hD j (Finset.mem_Icc.mpr ⟨lo,hi⟩) lo hi⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ _ _ hj => by simp at hj⟩
  | @insert i s _ ih =>
    obtain ⟨C,hc,b⟩ := ih
    by_cases hi : l ≤ i ∧ i ≤ h
    · obtain ⟨E,e⟩ := a i hi.1 hi.2
      refine ⟨max C E,hc.trans_le (le_max_left _ _),?_⟩
      intro D hd j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact fun _ _ => e D ((le_max_right _ _).trans hd)
      · exact b D ((le_max_left _ _).trans hd) j hj
    refine ⟨C,hc,?_⟩
    intro D hd j hj lo up
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (hi ⟨lo,up⟩).elim
    exact b D hd j hj lo up

namespace Run

variable (r : Run)

theorem basis_cost (m i) : r.Jet (seq (r.mass m)) m (r.basisY i) := by
  obtain ⟨V,hv,hn⟩ := r.hw.exists_prim
  obtain ⟨D,T,hd,ct,inc,sub,mem⟩ := hv.orbit_compact
  refine ⟨r.smooth_basis i,?_⟩
  intro l hl
  obtain ⟨f,h,e⟩ := (hv.primitive_row (e3 i)).rows hv l
  rw [zero_add] at h
  obtain ⟨C,_,k⟩ := h.average_cost hv ct inc (hv.velocity_priced hn ct inc m) hl
  apply IsBigO.of_bound C
  apply Cylinder.whole_period.mpr
  filter_upwards [r.frame.hc.close D hd.open_fit hd.around] with n hn t _
  change r.sample n 0 ∈ D at hn
  rw [r.at_zero] at hn
  have y := k _ ⟨sub hn,mem _ hn⟩ t
  have d := e _ (inc (sub hn)) (inc (mem _ hn t))
  rw [← d] at y
  change ‖partials l (r.basisY i) (r.z n) (r.sample n t)‖ ≤ C*‖r.mass m n‖
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (r.positive _ _)]
  exact y

theorem basis_below {j : ℕ} (i) : r.Below (seq (r.mass (j-1))) j (r.basisY i) :=
  ⟨r.smooth_basis _,fun _ p => (r.basis_cost _ _).scale (r.m_le (by omega))⟩

theorem probe_below (j : ℕ) : r.Below (seq (r.mass (j-1))) j (r.probe (fixed r.frame.P)) := by
  have h := r.fixed_sm r.frame.sP
  have p (i) := (r.basis_below (j := j) i).mul (r.sm_coord h i)
  have q := ((p 0).add (p 1)).add (p 2)
  exact ⟨r.smooth_probe h,fun n hn => (q.jets n hn).eq (r.smooth_probe h)
    (fun _ hz => (r.probe_eq _ _ hz).symm)⟩

theorem probe_cost (j : ℕ) (l : 5 ≤ j) :
    r.Jet (seq (r.mass (j-1))) j (r.probe (r.turning (fixed r.frame.P))) := by
  have h := r.sm_turn r.frame.sP
  have p (i) := (r.basis_below (j := j) i).high (r.sm_coord h i) (r.turn_cost (by omega) i)
  exact (((p 0).add (p 1)).add (p 2)).eq (r.smooth_probe h)
    fun _ hz => (r.probe_eq _ _ hz).symm

def projected : Field := fun z => dot (r.b.departure z) r.L

theorem smErr : r.Sm r.b.err := by
  have a : r.Sm (fun z _ => fitAxis r.b.K z) :=
    r.hw.axis.comp contDiffOn_fst (fun _ hp => hp.1.1)
  have o : r.Sm (fun z _ => fitOrigin r.b.K z) :=
    r.hw.origin.comp contDiffOn_fst (fun _ hp => hp.1.1)
  exact (r.fixed_sm r.frame.sK).sub (contDiffOn_cross a (contDiffOn_snd.sub o))

theorem sProjected : r.Sm r.projected := by
  refine ((r.fixed_sm r.frame.sP).inner ℝ r.smErr).congr ?_
  exact fun p hp => (r.frame.project p.1 hp.2).symm

theorem primitive (j : ℕ) (l : 5 ≤ j) :
    r.Primitive (seq (r.mass (j-1))) j r.projected := by
  have h := r.fixed_sm r.frame.sP
  have s := r.smooth_probe h
  refine ⟨r.sProjected,_,r.probe_below j,(r.probe_cost j l).eq
    ((r.sm_move (r.fixed_sm r.frame.sK) s).sub r.sProjected) ?_⟩
  intro z hz x hx
  change r.probe (r.turning (fixed r.frame.P)) z x =
    D r.b.K (r.probe (fixed r.frame.P) z) x - r.projected z x
  rw [r.probe_rate h hz hx]
  have e : inner ℝ (fixed r.frame.P z x) (r.b.err z x) = r.projected z x :=
    r.frame.project z hx
  rw [e,add_sub_cancel_left]


theorem period_cost {m : ℕ} {f : Field} (h : r.Primitive (seq (r.mass m)) 0 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      |total (f (r.z i) ∘ r.sample i)| ≤ C*r.mass m i := by
  obtain ⟨u,hu,p⟩ := h.witness
  obtain ⟨C,hc,hp⟩ := p.base.uniform
  refine ⟨period*C,mul_pos period_pos hc,?_⟩
  filter_upwards [hp] with i hi
  have s := r.section_sm hu.sm (r.base i)
  have c := r.cont (r.section_sm h.sm (r.base i)) i
  have l := r.loop s i
  have k : ∀ t ∈ time,
      |deriv (u (r.z i) ∘ r.sample i) t - (f (r.z i) ∘ r.sample i) t| ≤ C*r.mass m i := by
    intro t ht
    have d := hi t ht
    simp only [seq,abs_of_nonneg (r.positive _ _)] at d
    rw [(r.vel s i ht).deriv]
    exact d
  have w := (abs_total_le _).trans (total_mono (l.cont.sub c).abs continuousOn_const k)
  change |total (fun t => deriv (u (r.z i) ∘ r.sample i) t - (f (r.z i) ∘ r.sample i) t)| ≤ _ at w
  rw [total_sub l.cont c,l.zero,zero_sub,abs_neg,total_const,← mul_assoc] at w
  exact w

theorem trace_primitive (j : ℕ) (lo : 5 ≤ j) :
    r.Primitive (seq (r.mass (j-1))) 0 (fun z => r.tr (r.projected z) j) := by
  have d := r.primitive j lo
  have x := r.goodN (m := j-1) (by omega)
  have y := r.goodL (m := j-1) (by omega)
  exact (d.slot x y (Nat.zero_le _)).add (d.slot x y (by omega : 2 ≤ j))

theorem mean : ∃ C : ℝ, 0 < C ∧ ∀ D, C ≤ D → r.Mean D := by
  apply finite_constants (l := 5) (h := 17)
  intro j lo _
  obtain ⟨C,hc,b⟩ := r.period_cost (r.trace_primitive j lo)
  refine ⟨C,fun D hd => ?_⟩
  filter_upwards [b] with i hi
  exact hi.trans (mul_le_mul hd
    (le_add_of_nonneg_right (mul_nonneg (r.sigma_nn i) (r.positive _ _)))
      (r.positive _ _) (hc.le.trans hd))

end Run
end
end QS.CoreZero.Orbit
