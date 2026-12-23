module

public import QS.Proofs.FlatFrontierPure
import Mathlib.Tactic.FinCases

/-! Source terms divided by bᵣ in the evolution and μ² in the constraint. The pole and its
derivative have bounded smooth extensions in the normalized slope parameters. -/

@[expose] public section

namespace QS.FrontierRows.Strip

open Set Filter Topology FlatCollar FrontierStrip FlatFixed FlatRows FrontierOrbit

variable {d : FlatCollar} {ε L : ℝ} (s : Strip d ε) {G : E3 → E3}
    (hG : d.IsLevelMap ε G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

noncomputable section

def paramCf (a : s.C) (z : Y) := s.rep a z.2

def srcL (z : Y) : Fin 6 → RowV :=
  let t := z.1.1
  let b := (z.1.2.2:ℂ)
  ![![b*s.paramCf s.Q z,0,0], 0, ![t*b*(-s.paramCf s.omega z),0,0],
    ![t^2*b*s.paramCf (s.lowerE hG) z,s.paramCf s.principalE z,0],
    ![t^3*b*s.paramCf s.lowerS z,t*(-s.paramCf s.omega z),0],
    ![t*b*s.paramCf (s.drive hG) z,0,0]]

def srcB (θ γ : Plane → ℝ) (z : Y) : RowV :=
  let t := z.1.1
  let b := (z.1.2.2:ℂ)
  ![t*(s.paramCf s.lowerD1 z*b+s.paramCf s.lowerP1 z*pole d θ γ z +
       (-s.paramCf s.halfF z)*meriv d (pole d θ γ) z+t^2*b*s.paramCf (s.lower0 hG) z),
    t*s.paramCf (s.lowerX1 hG) z,0]

def input (θ γ : Plane → ℝ) : Input :=
  ⟨s.srcL hG,shiftN d θ γ,s.srcB hG θ γ⟩

theorem param3 {a b c : Y → ℂ} (ha : Symbol ε L boxP a) (hb : Symbol ε L boxP b)
    (hc : Symbol ε L boxP c) : Symbol ε L boxP (fun z => ![a z,b z,c z]) := by
  apply Symbol.pi
  intro i
  fin_cases i <;> assumption

theorem param6 {a b c d e f : Y → RowV} (ha : Symbol ε L boxP a) (hb : Symbol ε L boxP b)
    (hc : Symbol ε L boxP c) (hd : Symbol ε L boxP d) (he : Symbol ε L boxP e)
    (hf : Symbol ε L boxP f) : Symbol ε L boxP (fun z => ![a z,b z,c z,d z,e z,f z]) := by
  apply Symbol.pi
  intro i
  fin_cases i <;> assumption

theorem symCf (a : s.C) : Symbol ε d.L boxP (s.paramCf a) := Symbol.field (s.reg a)

theorem symL : Symbol ε d.L boxP (s.srcL hG) := by
  have ht := (param_symbol (ε := ε) (L := d.L)).extend
  have hb := right_symbol (ε := ε) (L := d.L)
  have hz : Symbol ε d.L boxP (fun _ => (0:ℂ)) := Symbol.const 0
  exact param6 (param3 (hb.mul (s.symCf _)) hz hz) (Symbol.const 0)
    (param3 ((ht.mul hb).mul (s.symCf _).neg) hz hz)
    (param3 (((ht.pow 2).mul hb).mul (s.symCf _)) (s.symCf _) hz)
    (param3 (((ht.pow 3).mul hb).mul (s.symCf _)) (ht.mul (s.symCf _).neg) hz)
    (param3 ((ht.mul hb).mul (s.symCf _)) hz hz)

include s hG hk hθ

theorem symPole : Symbol ε d.L boxP (pole d θ γ) :=
  (slope_symbols s.valid hG hk hθ).1.up.neg

theorem symB : Symbol ε d.L boxP (s.srcB hG θ γ) := by
  have ht := (param_symbol (ε := ε) (L := d.L)).extend
  have hb := right_symbol (ε := ε) (L := d.L)
  have hp := s.symPole hG hk hθ
  have hm := hp.T s.valid s.width s.le
  have h₁ := ((s.symCf s.lowerD1).mul hb).add ((s.symCf s.lowerP1).mul hp)
  have h₂ := (h₁.add ((s.symCf s.halfF).neg.mul hm)).add
    (((ht.pow 2).mul hb).mul (s.symCf (s.lower0 hG)))
  exact param3 (ht.mul h₂) (ht.mul (s.symCf _)) (Symbol.const 0)

theorem bounded : Bounded (s.input hG θ γ) d ε :=
  ⟨s.symL hG,shiftN_symbol s.valid hG hk hθ,s.symB hG hk hθ⟩

end
end QS.FrontierRows.Strip
