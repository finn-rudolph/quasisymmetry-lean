module

public import QS.Proofs.FlatFrontierFixedFeed
public import QS.Proofs.FlatFrontierFixedSharp
import QS.Proofs.FlatFrontierPhaseSource
import Mathlib.Tactic.FieldSimp

/-! Construction of the fixed-mode system on the actual collar. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip

theorem normalC_ne {d : FlatCollar} (hv : d.Valid) {ε : ℝ} (hl : ε ≤ d.ε)
    (y : Plane) (hy : y.1 ∈ Icc 0 ε) : normalC d y ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
    (hv.regular.ell_pos (base_mem hv (box_of hv hl hy))).ne')) (inv_ne_zero (scale_ne hv hl hy))

theorem normalF_eq {d : FlatCollar} (hv : d.Valid) :
    Near (normalF d) (-normalC d * pivot d) := by
  filter_upwards [Ioc_mem_nhdsGT hv.width] with ψ hψ
  intro m
  have hn := scale_ne hv le_rfl (y := (ψ,m)) ⟨hψ.1.le,hψ.2⟩
  simp only [normalF,normalC,pivot,Pi.neg_apply,Pi.mul_apply,Pi.inv_apply,value]
  push_cast
  field_simp

theorem derive_system {d : FlatCollar} (hv : d.Valid)
    (hC : FlatFrontierEstimates) (hj : IsodynamicJoinShear)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {δ : ℝ} {P : Budget} (hp : Pays d δ P) {n : ℤ} (hn : n ≠ 0)
    (hy : Est P (fields d G n).y) (hd : Est P (fields d G n).d) (he : Est P (fields d G n).e)
    (hpe : Est P (fields d G n).p) (hs : Est P (fields d G n).s) :
    ∃ H : System ε d.L P d.active (fields d G n),
      Sharp H (normalC d) (normalF d) (scale d * force d G) := by
  obtain ⟨-, -,-,-,-,hsrc,-⟩ := hC d hv hjet
  obtain ⟨ht,hu,hy',hx⟩ := quad_rows hv hC hjet
  obtain ⟨h₁,h₂⟩ := shear hv (advance hv hG hk hθ hj hjet) hn
  have hw := hG.width
  have hl := hG.le_width
  have hr := hv.regular
  have hv' := smooth_v hv
  have hy₀ := field_period hv hl (hr.smooth_y hv') n
  have hd₀ := field_period hv hl (hr.smooth_d hv') n
  have he₀ := field_period hv hl (smooth_e hv) n
  have hp₀ := field_period hv hl (hr.smooth_along hr.smooth_P (smooth_e hv)) n
  have hF := feed_error hv hC hj hjet hp hn
  have hP := pressure_error hv hG hk hθ hj hjet hn hp hsrc
  have rg := (reg_scale hv hw hl).mul (reg_force hv hG)
  refine ⟨⟨hw,hv.length,⟨hy₀,hy⟩,⟨hd₀,hd⟩,⟨he₀,he⟩,⟨hp₀,hpe⟩,
    ⟨pulled_period hv hG hv.sigma_smooth n,hs⟩,field_period hv hl (hr.smooth_u hv') n,
    pulled_period hv hG hv.source_smooth n,pu d n,ph d n,pivot d,feed d,
    reg_pu hv hw hl n, reg_ph hv hw hl n,reg_pivot hv hw hl,reg_feed hv hw hl,
    pivot_ne hv hl,h₁,h₂,?_,fun {_} h => rowPu hv hG hn hp h hu,
    fun {_} h => rowPy hv hG hn hp h hy',fun {_} h => rowXy hv hG hn hp h hx,
    fun {_} h => rowXd hv hG hn hp h ht,?_,?_,hF.X,?_⟩,
    reg_normalC hv hw hl,reg_normalF hv hl,rg,normalC_ne hv hl,normalF_eq hv,
    fun {_} h => rowXy_split hv hG hn hp h hx,
    fun {_} h => rowXd_split hv hG hn hp h ht,hF,hP⟩
  · refine Est.glue ?_ (pressure_inactive hv hG hk hj hjet hs)
    have hσ : Est P (d.sigmaMode G n) := hs
    simpa only [fields,sub_add_cancel] using hP.val.add ((hσ.mul rg hw hv.length).cut d.active)
  · exact chain_iff hv hw hl hd₀ he₀ ((projects (hr.smooth_d hv') n).P hv hn).proj
  · exact chain_iff hv hw hl he₀ hp₀ ((projects (smooth_e hv) n).P hv hn).proj
  · refine Est.vanish (nonneg_of_est hs) ?_
    filter_upwards [Ioo_mem_nhdsGT hw] with ψ hψ
    exact fun h => sigma_x_zero hv hG hψ h n

end QS.FlatFixed
