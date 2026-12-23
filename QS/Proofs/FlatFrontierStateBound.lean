module

public import QS.Proofs.FlatFrontierState
public import QS.Proofs.FlatFrontierHighSum
public import QS.Proofs.FlatFrontierGain

/-! The transverse derivative R of the slow component has order one
along any sequence on which n has order zero. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq FlatFixed

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} {S : Plane → ℝ}
  (q : Sample d) (m : ℕ → ℝ)

include hv

theorem periodic_jet {f : Field} (he : 0 < ε) (hf : SmoothPeriod ε d.L f) :
    q.scale.Jet q.x 0 (fun i z => f (z,m i)) := by
  refine ⟨(q.levels he).mono fun i hi => smooth_level (hf.smooth (q.x i,m i) hi),fun j => ?_⟩
  have hh (k : ℕ) : SmoothPeriod ε d.L (fun y =>
      iteratedDeriv k (fun z => f (z,y.2)) y.1) := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ih.lift.X he
  obtain ⟨K,-,hb⟩ := (hh j).bound hv.length
  exact q.scale.bounded (C := K) ((q.levels he).mono fun i hi => hb _ hi _)

theorem R_bound (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hh : Gain d (d.sourceMode G)) (hn : q.scale.Ord 0 (fun i => (q.n i : ℂ))) :
    q.scale.Ord 1 (fun i => (orbit d G S (q.n i) (q.x i)).R (m i)) := by
  have hu := q.mode zero_lt_one (field_bound hC hv hj 2) m
  have hd := q.mode zero_lt_one (field_bound hC hv hj 1) m
  have hc := periodic_jet hv q m hv.width (coeff_period hv le_rfl)
  have hD := ((hn.const_mul Complex.I).jet q.x)
  have hs : q.scale.Jet q.x 1 (fun i z => Sfield d (q.n i) (z,m i)) :=
    hu.diff.sub (hd.left (hc.right hD))
  obtain ⟨k,hk,-,hh⟩ := hh
  have ha := periodic_jet hv q m hv.width (pair_period hv le_rfl)
  have hw := ((hh q m).weaken hk.le).diff.add (hs.diff.left ha)
  have hf : q.scale.Ord 0 (fun i => freq (q.n i)) := by
    apply q.scale.bounded (C := 1)
    exact Eventually.of_forall fun i => by
      simpa [disk,Metric.mem_closedBall] using freq_disk (q.ne i)
  have hw' : q.scale.Jet q.x 1 (fun i z => slow d G (q.n i) (z,m i)) := by
    refine (hw.right ((hf.pow 5).jet q.x)).congr (Eventually.of_forall fun i =>
      Eventually.of_forall fun z => ?_)
    rw [slow_eq (q.ne i)]
    simp only [div_eq_mul_inv,freq,inv_pow]
    rfl
  exact hw'.diff.value

end QS.FrontierOrbit
