module

public import QS.Proofs.FlatFrontierDriving

/-! All residual requirements of the full system follow from the quadratic errors of the forced
rows and the estimates on the sources. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit FrontierSeq

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) (h : s.Driving hG) {N : ℕ} {a : ℝ}

theorem forceW_small
    (hf : ∀ i, s.Small (highZone N) a (fun n => s.measured hG n i))
    (hh : s.Small (highZone N) a (s.h0 hG)) :
    s.Small (highZone N) a (s.forceW hG) := by
  have hp := positive_high N
  have hr : s.Small (highZone N) a (s.r0 hG) := (hh.X hp).left hp s.g.A
  have hc := (hr.lin hp (s.g.δ*s.g.B) (s.g.py*s.g.δ-s.g.bar)).add hp (smallW hp hf)
  apply hc.convert
  intro n
  rw [s.measuredW,forceW,← add_sub_assoc]

include h

theorem drive_full (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hσ : Gain d (d.sigmaMode G)) (hh : Gain d (d.sourceMode G)) :
    ∃ N a, 1 < a ∧ FullBase s.system d G N a := by
  obtain ⟨N,a,ha,ha',hσ',hh'⟩ := err_sources s.valid hG hC hj hσ hh
  have hp := positive_high N
  have hs : s.Small (highZone N) a (s.sig hG) :=
    s.restrict_err hp hσ' (fun _ _ _ _ hy => s.read_sigma hG _ hy)
  have he : s.Small (highZone N) a (s.h0 hG) :=
    s.restrict_err hp hh' (fun _ _ _ _ hy => s.read_h hG _ hy)
  have hf := s.full_forces hG h ha ha' hs he
  refine ⟨N,a,ha,fun j => ?_,?_,?_⟩
  · have hu := smallU hp hf j
    apply s.within hp (Err.power hu (weight j))
    intro r n hn y hy
    have hy' := Ioo_subset_Icc_self hy
    simp only [s.fast_eq hG hn hy',s.measuredU,s.read _ hy']
  · apply s.within hp (Err.power (s.forceW_small hG hf he) 5)
    intro r n hn y hy
    have hy' := Ioo_subset_Icc_self hy
    rw [s.slow_eq hG hn hy',s.read _ hy']
  · apply s.within hp (Err.power (smallC hp hf) 5).neg
    intro r n hn y hy
    have hy' := Ioo_subset_Icc_self hy
    simp only [s.constraint_eq hG hn hy',s.measuredC,s.read _ hy']

end QS.FrontierRows.Strip
