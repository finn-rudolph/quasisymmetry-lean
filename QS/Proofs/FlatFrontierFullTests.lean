module

public import QS.Proofs.FlatFrontierFullUniform
public import QS.Proofs.FlatFrontierForceBound

/-! Differentiated constraints and transport, uniformly in the angle. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ Icc 0 ε) {S : Plane → ℝ}
    {W : Full} (hw : Smooth W ε d.L) {D e r : ℝ} (hb : BoundsAt W (freq n) y D)
    (hc : Cost W d G n y e)

include hv hG hn hy hw hb hc

theorem cost_V :
    let f := orbit d G S n y.1
    ‖f.dV y.2 - modeRoot n • W.A (freq n,y) (f.V y.2)‖ ≤ D * ‖modeRoot n‖ * ‖f.U y.2‖ + e := by
  let f := orbit d G S n y.1
  let a := chartX (fun z => W.A (freq n,z)) y
  have he : f.dV y.2 - modeRoot n • W.A (freq n,y) (f.V y.2) =
      modeRoot n • a (f.U y.2) + chartX (W.fast d G n) y := by
    unfold chartX
    rw [(xder_fast (S := S) hv hG hn hy hw).deriv,smul_add]
    dsimp only [f,a,chartX]
    abel
  dsimp only
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ hc.V)
  rw [norm_smul,mul_comm D,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((a.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hb.A.2 (norm_nonneg _))) (norm_nonneg _)

theorem cost_R :
    let f := orbit d G S n y.1
    ‖f.dR y.2 - (W.b (freq n,y) (f.V y.2) + W.p (freq n,y) * f.R y.2)‖ ≤
      D * (‖f.U y.2‖ + ‖f.W y.2‖) + e := by
  let f := orbit d G S n y.1
  let b := chartX (fun z => W.b (freq n,z)) y
  let p := chartX (fun z => W.p (freq n,z)) y
  have he : f.dR y.2 - (W.b (freq n,y) (f.V y.2) + W.p (freq n,y) * f.R y.2) =
      (b (f.U y.2) + p * f.W y.2) + chartX (W.slowEq d G n) y := by
    unfold chartX
    rw [(xder_slow (S := S) hv hG hn hy hw).deriv]
    dsimp only [f,b,p,chartX]
    abel
  dsimp only
  rw [he,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hc.R)
  · exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb.b.2 (norm_nonneg _))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb.p.2 (norm_nonneg _)

theorem cost_rowX :
    let f := orbit d G S n y.1
    ‖W.L (freq n,y) (f.V y.2) + f.R y.2 • W.h (freq n,y)‖ ≤
      D * (‖f.U y.2‖ + ‖f.W y.2‖) + e := by
  let f := orbit d G S n y.1
  let a := chartX (fun z => W.L (freq n,z)) y
  let p := chartX (fun z => W.h (freq n,z)) y
  have he : W.L (freq n,y) (f.V y.2) + f.R y.2 • W.h (freq n,y) =
      chartX (W.row d G n) y - (a (f.U y.2) + f.W y.2 • p) := by
    unfold chartX
    rw [(xder_row (S := S) hv hG hn hy hw).deriv]
    dsimp only [f,a,p,chartX]
    abel
  dsimp only
  rw [he,add_comm (_ * _),mul_add]
  refine (norm_sub_le _ _).trans (add_le_add hc.rowX ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb.L.2 (norm_nonneg _))
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hb.h.2 (norm_nonneg _)

theorem full_raw (hr : ‖W.rem (freq n,y)‖ ≤ r) :
    Nonempty (Raw (orbit d G S n y.1) D ‖modeRoot n‖ y.2 e r (W.top y) (W.H y)) := by
  refine ⟨⟨modeRoot n • (W.A (freq n,y)).toLinearMap,(W.b (freq n,y)).toLinearMap,
    W.p (freq n,y),(W.L (freq n,y)).toLinearMap,W.h (freq n,y),fun v => ?_,fun v => ?_,
    hb.p.1,hb.next hn,(h_diff hn).le.trans hr,hc.U,hc.W',hc.row,
    cost_V hv hG hn hy hw hb hc,cost_R hv hG hn hy hw hb hc,cost_rowX hv hG hn hy hw hb hc⟩⟩
  · change ‖modeRoot n • W.A (freq n,y) v‖ ≤ _
    rw [norm_smul,mul_comm D,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((W.A _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hb.A.1 (norm_nonneg _))) (norm_nonneg _)
  · exact ((W.b _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb.b.1 (norm_nonneg _))

omit hn hy hb hc in
theorem driven (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (hh : Gain d (d.sourceMode G)) (hf : Forcing W d G) :
    Driven d G S W.top W.H := by
  obtain ⟨D,hD,ha⟩ := hw.uniform hG.width hv.length
  refine ⟨D,hD,fun q hq m => ⟨R_bound hv q m hC hj hh hq,?_⟩⟩
  obtain ⟨k,hk,e,he,hb⟩ := hf.bound q hq m
  refine ⟨k,hk,e,he,fun r hr => ?_⟩
  filter_upwards [q.levels hG.width,symbol_small hw.rem hG.width hv.length q hw.small hr] with i hi hi'
  exact full_raw (y := (q.x i,m i)) hv hG (q.ne i) hi hw (ha _ (freq_disk (q.ne i)) _ hi)
    (hb i) (hi' _)

end QS.FrontierOrbit
