module

public import QS.Proofs.FlatFrontierUnscaled
import Mathlib.Tactic.FinCases

/-! Evaluate the strip fields, keeping the column normalizations. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) (n : ℤ) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

omit hy in
theorem e_adv : (fun z => d.chartT (d.fieldMode (d.frame.d d.departure) n) z +
    d.omega z * (Complex.I * n) * d.fieldMode (d.frame.d d.departure) n z) =
    adv d n (d.fieldMode (d.frame.d d.departure) n) := by
  funext z
  simp [adv,FlatFixed.scale,rot,D,value,FlatCollar.omega,scaleT,chartT,dm,Complex.real_smul]

theorem e_name : s.e0 n = s.name (reg_adv s.valid s.width s.le n
    (field_period s.valid s.le (s.valid.regular.smooth_d (smooth_v s.valid)) n)) :=
  s.P_name _ _

include hG hy

include s
theorem U :
    let a := s.ev y hy
    let l := modeRoot n
    d.obsU G n y = ![a (s.y0 n),a (s.d0 n)/l,a (s.u0 n)/l,a (s.e0 n)/l^2,
      a (s.s0 n)/l^3,a (s.h0 hG n)/l] := by
  simp only [s.read_y,s.read_d,s.read_u,s.read_e,s.read_s,s.read_h,← e_adv]
  rfl

theorem PU :
    let a := s.ev y hy
    let l := modeRoot n
    actP d n (d.obsU G n) y =
      ![a (s.P n (s.y0 n)),a (s.P n (s.d0 n))/l,a (s.P n (s.u0 n))/l,
        a (s.P n (s.e0 n))/l^2,a (s.P n (s.s0 n))/l^3,a (s.P n (s.h0 hG n))/l] := by
  dsimp only
  rw [s.e_name,s.S_name,y0,d0,u0,h0]
  simp only [s.read_P hy]
  funext i
  fin_cases i
  · rfl
  · exact P_div _ _ _ _ _
  · exact P_div _ _ _ _ _
  · rw [← e_adv]
    exact P_div _ _ _ _ _
  · exact P_div _ _ _ _ _
  · exact P_div _ _ _ _ _

omit hy in
theorem w_period : SmoothPeriod ε d.L (wField d G n) :=
  (((pulled_period s.valid hG s.valid.source_smooth n).lift.X s.width).add
    ((pair_period s.valid s.le).mul ((S_period s.valid s.width s.le n).lift.X s.width)))

theorem PW (hn : n ≠ 0) : adv d n (slow d G n) y =
    s.ev y hy (s.P n (s.w0 hG n)) / modeRoot n^5 := by
  have he : s.w0 hG n = s.name (s.w_period hG n) := s.ext fun _ h => s.read_w _ _ h
  rw [slow_eq hn,he,s.read_P _ _ _]
  exact P_div _ _ _ _ _

end QS.FrontierRows.Strip
