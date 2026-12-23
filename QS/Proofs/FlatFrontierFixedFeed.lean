module

public import QS.Proofs.FlatFrontierFixedActive
public import QS.Proofs.FlatFrontierFixedTangent
import QS.Proofs.FlatFrontierFixedStrength
import QS.Proofs.FlatFrontierModeLocal

/-! Closing the active-level hypothesis of the system with `H_on_active`. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

theorem feed_error {d : FlatCollar} (hv : d.Valid)
    (hC : FlatFrontierEstimates) (hj : IsodynamicJoinShear)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {δ : ℝ} {P : Budget} (hp : Pays d δ P) {n : ℤ} (hn : n ≠ 0) :
    Error (cut P d.active) (feed d * d.fieldMode (d.frame.u d.departure) n) := by
  let k := scale d * value d (fun x => -d.frame.L x / d.frame.ρ x)
  let H := value d d.Hcoef
  let u := d.fieldMode (d.frame.u d.departure) n
  have he : Near (feed d * u) (k * (H*u)) := by
    filter_upwards [Ioc_mem_nhdsGT hv.width] with ψ hψ
    intro m
    have hc : couple d (d.base (ψ,m)) = _ :=
      coupling hv (base_mem hv (y := (ψ,m)) (box_of hv le_rfl ⟨hψ.1.le,hψ.2⟩))
    simp only [feed,k,H,Pi.mul_apply,value,hc,Complex.ofReal_mul,mul_assoc]
  obtain ⟨-,hv',-⟩ := hC d hv hjet
  have hu := cost_mode ((small_u hv hv').modes hv) rfl hn hp.delta
  have hh := cost_H hv hp.delta
    (FlatFrontierComponents.H_on_active hC hj d hv hjet)
  have hr := hv.regular
  have hk : SmoothPeriod d.ε d.L k := (reg_scale hv hv.width le_rfl).mul
    (reg_value hv le_rfl (hr.smooth_L.neg.div hr.smooth_rho (fun _ hx => (hr.rho_pos hx).ne')))
  have rH := reg_value hv le_rfl (H_smooth hv)
  have ru := field_period hv le_rfl (hr.smooth_u (smooth_v hv)) n
  have hx := Error.product hv.width rH ru hh hu (product_cost hv hp)
  exact (Error.scale hv.width hv.length hk (rH.mul ru) hx).replace he

end QS.FlatFixed
