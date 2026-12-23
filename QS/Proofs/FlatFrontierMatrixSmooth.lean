module

public import QS.Proofs.FlatFrontierMatrices
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.FinCases

/-! Smoothness of the homogeneous matrices. -/

public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε L : ℝ} (s : Strip d ε)

theorem six {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d e f : Z → E}
    (ha : Symbol ε L disk a) (hb : Symbol ε L disk b) (hc : Symbol ε L disk c)
    (hd : Symbol ε L disk d) (he : Symbol ε L disk e) (hf : Symbol ε L disk f) :
    Symbol ε L disk (fun z => ![a z,b z,c z,d z,e z,f z]) := by
  apply Symbol.pi
  intro i
  fin_cases i <;> assumption

theorem sym (a : s.C) : Symbol ε d.L disk (s.cf a) := Symbol.field (s.reg a)

theorem two (a b : s.C) :
    Symbol ε d.L disk (fun z => s.cf a z + z.1^2 * s.cf b z) :=
  (s.sym a).add ((param_symbol.pow 2).mul (s.sym b))

theorem three (a b c : s.C) :
    Symbol ε d.L disk (fun z => s.cf a z + z.1^2 * (s.cf b z + z.1^2 * s.cf c z)) :=
  (s.sym a).add ((param_symbol.pow 2).mul (s.two b c))

theorem symY : Symbol ε d.L disk s.rowY :=
  six (param_symbol.mul (s.sym _)) (s.sym _) (s.sym _) (Symbol.const 0) (Symbol.const 0) (Symbol.const 0)

theorem symU : Symbol ε d.L disk s.rowU :=
  six (s.two _ _) (param_symbol.mul (s.sym _)) (param_symbol.mul (s.sym _))
    (Symbol.const 0) (Symbol.const 0) (Symbol.const 0)

theorem symE : Symbol ε d.L disk s.rowE :=
  six (param_symbol.mul (s.two _ _)) (s.two _ _) (s.two _ _) (param_symbol.mul (s.sym _))
    (s.sym _) ((param_symbol.pow _).mul (s.sym _))

theorem symS : Symbol ε d.L disk s.rowS :=
  six (param_symbol.mul (s.two _ _)) (s.two _ _) (s.two _ _) (param_symbol.mul (s.sym _))
    (s.sym _) (s.two _ _)

theorem symA : Symbol ε d.L disk s.fast :=
  six s.symY (Symbol.const _) s.symU s.symE (param_symbol.smul s.symS) (Symbol.const _)

theorem symRest : Symbol ε d.L disk s.rest :=
  six (s.three _ _ _) (param_symbol.mul (s.two _ _)) (param_symbol.mul (s.two _ _))
    (s.two _ _) (param_symbol.mul (s.sym _)) (param_symbol.mul (s.two _ _))

theorem symW : Symbol ε d.L disk s.slowRow := by
  have ha := s.sym s.g.A
  have hb := param_symbol.mul ha
  have hsub {a b : Z → ℂ} (ha : Symbol ε d.L disk a) (hb : Symbol ε d.L disk b) :
      Symbol ε d.L disk (fun z => a z - b z) := by
    simpa only [sub_eq_add_neg] using ha.add hb.neg
  exact six (hb.mul (s.three _ _ _)) (ha.mul (s.three _ _ _)) (ha.mul (s.three _ _ _))
    (hb.mul (s.two _ _)) (ha.mul (s.two _ _))
    ((param_symbol.pow 2).mul (hsub (ha.mul (s.two _ _)) (s.sym _)))

include s in
/-- The zeroth jet alone gives the vanishing needed in the leading row. -/
theorem H_zero {G : E3 → E3} (hG : d.IsLevelMap ε G)
    (hj : HasFluxStrengthJet d.B d.X d.t₀ 0) (m : ℝ) : d.Hcoef (center d m) = 0 := by
  have he (t : ℝ) : ‖d.frame.star (center d t)‖ ^ 2 = strengthSq d.B (d.X d.t₀ 0) := by
    rw [FlatFixed.center,join_strength s.valid hG]
    have ht := join_mem s.valid t
    rw [← (s.valid.frontier.translation.family.chart d.t₀ s.valid.frontier.mem).range_eq] at ht
    obtain ⟨u,hu⟩ := ht
    rw [← hu]
    simpa only [iteratedDeriv_zero] using hj 0 le_rfl u 0
  have hd := along0 s.valid (s.valid.regular.smooth_star.norm_sq ℝ) m
  have hz := hd.unique ((hasDerivAt_const m _).congr_of_eventuallyEq (Eventually.of_forall he))
  have ht := (mul_eq_zero.mp hz).resolve_left (s.valid.scaleT_ne (y := (0,m)) (center_box s.valid))
  rw [Hcoef,show fderiv ℝ (fun z => ‖d.frame.star z‖ ^ 2) (center d m)
    (d.frame.T (center d m)) = 0 from ht,mul_zero,zero_div]

theorem central_H (c : ∀ m, d.Hcoef (center d m) = 0) (m : ℝ) : s.rep s.g.H (0,m) = 0 := by
  rw [s.read _ (show (0:ℝ) ∈ Icc 0 ε from ⟨le_rfl,s.width.le⟩),s.read_H]
  change (d.Hcoef (center d m):ℂ) = _
  rw [c,Complex.ofReal_zero]

theorem regular (c : ∀ m, d.Hcoef (center d m) = 0) : Regular s.system d ε := by
  have hj := s.sym s.g.J
  exact ⟨⟨s.width,s.le⟩,s.symA,s.symW,s.reg _,
    (hj.smul (Symbol.const basisS)).add (param_symbol.smul s.symRest),
    (hj.smul s.symS).add (s.symRest.mixRow s.symA),s.reg _,s.central_H c⟩

end QS.FrontierRows.Strip
