module

public import QS.Proofs.FlatFrontierLeadingPair
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Leading coefficients at t = 0. Only the s coefficient of the differentiated constraint
involves the derivative of J. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε : ℝ} (s : Strip d ε) {y : Plane} (hy : y.1 ∈ Icc 0 ε)

theorem fast_zero (v : Vec) :
    let a := s.ev y hy
    op (s.fast (0,y)) v =
      ![a s.g.β*v 1 + a s.g.ga*v 2, v 3, a s.g.B*v 0,
        a (s.g.ga*s.g.B)*v 1 + a s.g.J*v 2 + a (s.g.A*s.g.H)*v 4,0,0] := by
  funext i
  change s.fast (0,y) i ⬝ᵥ v = _
  fin_cases i <;> simp [fast,rowY,rowU,rowE,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy]
  ring

theorem rest_zero (v : Vec) : s.rest (0,y) ⬝ᵥ v = s.ev y hy s.p.CY*v 0+s.ev y hy s.g.CE*v 3 := by
  simp [rest,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy]

theorem rowS_zero (v : Vec) :
    let a := s.ev y hy
    s.rowS (0,y) ⬝ᵥ v =
      a s.p.Cd*v 1 + a s.g.V1*v 2 + a s.g.pu*v 4 + a (s.g.δ*s.g.B)*v 5 := by
  simp [rowS,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy]
  ring

theorem slow_zero (v : Vec) :
    let a := s.ev y hy
    s.slowRow (0,y) ⬝ᵥ v = a s.g.A *
      (a (s.g.V1*s.g.c*s.g.B)*v 1 + a (s.p.Cd*s.g.f)*v 2 + a (s.g.V1-s.g.m)*v 4) := by
  simp [slowRow,dotProduct,Fin.sum_univ_succ,cf,s.read _ hy]
  ring

theorem top_C (y : Plane) : s.system.C (0,y) = s.rep s.g.J y • basisS := by
  simp [system,cf]

include hy in
theorem dC : meriv d s.system.C (0,y) = d.chartT (s.rep s.g.J) y • basisS := by
  have he := ((smooth_meridian ((s.reg s.g.J).smooth y hy)).differentiableAt
    (by simp)).hasDerivAt.smul_const basisS
  simp only [meriv,chartT,s.top_C,he.deriv,smul_assoc]

include hy in
theorem first :
    ∃ c : ℂ, ∀ v, s.system.row d true 1 (0,y) ⬝ᵥ v =
      (s.firstD y:ℂ)*v 1 + (s.firstU y:ℂ)*v 2 + c*v 4 +
        J d (d.base y)*I' d (d.base y)*v 5 := by
  let a := s.ev y hy
  refine ⟨d.chartT (s.rep s.g.J) y + a s.g.J * a s.g.pu +
    a s.g.H * a s.g.A * a (s.g.V1-s.g.m) + a s.g.CE * a (s.g.A*s.g.H),fun v => ?_⟩
  simp only [Kernel.row,s.dC hy]
  simp only [system,↓reduceIte,add_dotProduct,smul_dotProduct,smul_eq_mul,basisS_apply,
    composeRow_apply,s.rowS_zero hy,s.slow_zero hy]
  change _ + (_ + s.rest (0,y) ⬝ᵥ op (s.fast (0,y)) v) + _ = _
  rw [s.rest_zero hy,s.fast_zero hy,← s.firstD_read hy,← s.firstU_read hy,
    ← s.read_J hy,← s.read_I hy]
  simp [Frame.Ld,Frame.Lu,cf,s.read _ hy,a,g]
  ring

theorem leading (c : ∀ m, d.Hcoef (center d m) = 0) : Leading s.system d ε s.firstD s.firstU := by
  refine ⟨s.firstD_period,s.axis c,fun _ h => s.first h,?_,?_,?_⟩
  · intro y hy v
    change op (s.fast _) v 4 = 0 ∧ op (s.fast _) v 5 = 0
    rw [s.fast_zero hy]
    exact ⟨rfl,rfl⟩
  · intro m v
    rw [s.top_C,smul_dotProduct,smul_eq_mul,basisS_apply,
      s.read _ (show (0:ℝ) ∈ Icc 0 ε from ⟨le_rfl,s.width.le⟩),s.read_J]
    rfl
  · intro m v
    have h : (0:ℝ) ∈ Icc 0 ε := ⟨le_rfl,s.width.le⟩
    have hh := s.central_H c m
    rw [s.read _ h] at hh
    change op (s.fast _) v = _
    rw [s.fast_zero h]
    simp only [Data.ga,map_mul,hh,mul_zero,zero_mul,add_zero,zero_add,s.read_J,s.read_B,s.read_β]
    rfl

end QS.FrontierRows.Strip
