module

public import QS.Proofs.FlatFrontierErrProduct
public import QS.Proofs.FlatFrontierErrGain
import Mathlib.Tactic.Ring

/-! Dropping the Hw column in the reduced system costs a quadratic
error on each open component, uniformly over all components. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip FrontierSeq FrontierOrbit FlatFixed

noncomputable def HField (d : FlatCollar) : Field := value d d.Hcoef
noncomputable def wField (d : FlatCollar) (G : E3 → E3) (n : ℤ) : Field :=
  chartX (d.sourceMode G n) + pairField d * chartX (Sfield d n)

theorem w_eq {n : ℤ} (hn : n ≠ 0) (d : FlatCollar) (G : E3 → E3) (y : Plane) :
    modeRoot n ^ 5 * slow d G n y = wField d G n y := by
  rw [slow_eq hn,mul_div_cancel₀ _ (pow_ne_zero _ (root_ne hn))]
  rfl

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} {Ω : Zone} (hC : FlatFrontierEstimates)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)

include hv hC hj

theorem err_S : Err d Ω 1 (fun _ => Sfield d) := by
  have hd := Err.of_mode (Ω := Ω) (field_bound hC hv hj 1) le_rfl
  have hu := Err.of_mode (Ω := Ω) (field_bound hC hv hj 2) le_rfl
  apply (hu.x.sub (hd.D.period hv.width hv.length (coeff_period hv le_rfl))).congr
  refine Eventually.of_forall fun _ _ n _ _ _ _ => Eventually.of_forall fun z => ?_
  change chartX (field d 2 n) z - coeffField d z * (Complex.I*n) * field d 1 n z = _
  rw [mul_assoc]

include hG

theorem err_W : Err d Ω 1 (fun _ => wField d G) := by
  obtain ⟨_,_,_,_,_,hs,hc,_⟩ := hC d hv hj
  have hm : d.ModeBound 1 {d.sourceMode G} := read_modes hv hG hc hv.source_smooth hs
  exact (Err.of_mode hm le_rfl).x.add
    ((err_S hv hC hj).x.period hv.width hv.length (pair_period hv le_rfl))

theorem err_HW (hJ2 : IsodynamicJoinShear) :
    Err d (slopes d ε k) 2 (fun _ n y => HField d y * wField d G n y) := by
  apply Err.product hv (FlatFrontierComponents.H_on_active (ε₀ := ε) hC hJ2 d hv hj)
    (err_W hv hG hC hj)
  rintro r n y ⟨_,hJ,hy⟩
  exact hJ.sub hy

theorem err_sources (hσ : Gain d (d.sigmaMode G)) (hh : Gain d (d.sourceMode G)) :
    ∃ N a, 1 < a ∧ a ≤ 2 ∧ Err d (highZone N) a (fun _ => d.sigmaMode G) ∧
      Err d (highZone N) a (fun _ => d.sourceMode G) := by
  obtain ⟨hF,_,_,_,h₁,h₂,hc,_⟩ := hC d hv hj
  have hs : d.ModeBound 1 {d.sigmaMode G} := read_modes hv hG hc hv.sigma_smooth h₁
  have hm : d.ModeBound 1 {d.sourceMode G} := read_modes hv hG hc hv.source_smooth h₂
  obtain ⟨N,a,ha,hs'⟩ := err_gain hv hF hs hσ
  obtain ⟨M,b,hb,hm'⟩ := err_gain hv hF hm hh
  have hg := lt_min (lt_min ha hb) (by norm_num : (1:ℝ) < 2)
  refine ⟨max N M,_,hg,min_le_right _ _,?_,?_⟩
  · apply (hs'.lower hv ((min_le_left _ _).trans (min_le_left _ _)) hg.le).restrict
    exact fun _ _ _ hy => le_trans (by exact_mod_cast le_max_left N M) hy.2
  · apply (hm'.lower hv ((min_le_left _ _).trans (min_le_right _ _)) hg.le).restrict
    exact fun _ _ _ hy => le_trans (by exact_mod_cast le_max_right N M) hy.2

end QS.FrontierRows
