module

public import QS.Proofs.FlatFrontierReadSigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The L matrix supplies exactly the pure fast forcing. The identity uses no slope hypothesis. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

theorem srcL_eq (r : ℝ) {n : ℤ} (hn : n ≠ 0) {y : Plane} (hy : y.1 ∈ Icc 0 ε) (j : Fin 6) :
    (slopeNorm r:ℂ) * (s.srcL hG (param r n,y) j ⬝ᵥ d.obsV G r n y) =
      freq n ^ weight j * s.ev y hy (s.uSrc n (s.pure hG) j) := by
  have hb := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  have hl := root_ne hn
  have hm : modeMu r n = (slopeNorm r:ℂ)*modeRoot n^2 := by rw [modeMu,sq_root]
  simp only [uSrc,s.pureE,s.pureS]
  fin_cases j <;> simp [srcL,param,direction,dotProduct,Fin.sum_univ_succ,obsV,
    paramCf,pure,s.read _ hy,s.read_Xsig,s.read_sigma,weight,freq,hm] <;> field_simp <;> ring

include hk hθ

theorem drive_fast (h : s.Driving hG) (hC : FlatFrontierEstimates)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (j : Fin 6) :
    Err d (slopes d ε k) 2 (fun r n y => (s.input hG θ γ).EU s.system d G r n y j) := by
  have hp := positive_slopes d ε k
  have hf := s.reduced_forces hG hk hθ hC hj h
  apply s.within hp (Err.power (smallU hp hf j) (weight j))
  intro r n hn y hy
  have hx := Ioo_subset_Icc_self hy
  simp only [Input.EU,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,s.fast_eq hG hn hx,
    input,s.srcL_eq hG r hn hx,s.uSrc_sub,s.measuredU,s.read _ hx,map_sub,mul_sub]

end QS.FrontierRows.Strip
