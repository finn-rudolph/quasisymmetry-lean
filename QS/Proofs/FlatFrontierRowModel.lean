module

public import QS.Proofs.FlatFrontierFrequency
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The dependence on a frequency and a slope is given by smooth symbols
on compact sets. A single vanishing factor is retained in the source rows. -/

@[expose] public section

namespace QS.FrontierRows

open FlatCollar FrontierStrip Set Filter Topology
open scoped ContDiff

abbrev Param := ℂ × Plane
abbrev RowU := Fin 6 → ℂ
abbrev RowV := Fin 3 → ℂ

structure Model where
  a : Fin 7 → ℂ × Plane → RowU
  lead : Fin 7 → Plane × Plane → RowV
  rem : Fin 7 → Param × Plane → RowV

noncomputable section

def Model.b (W : Model) (i : Fin 7) (z : Param × Plane) : RowV :=
  W.lead i (z.1.2,z.2) + (z.1.1 * z.1.2.2) • W.rem i z

def Model.rows (W : Model) : ObservationRows where
  A i n y := modeRoot n ^ deg i • W.a i (freq n,y)
  B i r n y := modeMu r n ^ (i.val+2) • W.b i (param r n,y)

def Model.corner (W : Model) (z : ℂ × Plane) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i => W.a i.castSucc z

def Model.res (W : Model) (d : FlatCollar) (G : E3 → E3) (i : Fin 7) (r : ℝ) : Modes :=
  fun n y => W.rows.A i n y ⬝ᵥ d.obsU G n y + W.rows.B i r n y ⬝ᵥ d.obsV G r n y

end

structure Symbol {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ε L : ℝ) (K : Set P) (f : P × Plane → E) : Prop where
  smooth : ∀ p ∈ K, ∀ y : Plane, y.1 ∈ Icc 0 ε → ContDiffAt ℝ ∞ f (p,y)
  step : ∀ p ∈ K, ∀ y : Plane, y.1 ∈ Icc 0 ε → f (p,y+(0,L)) = f (p,y)

structure Valid (W : Model) (d : FlatCollar) (ε₀ ε : ℝ) (G : E3 → E3)
    (k : ℤ × ℤ) (θ γ : Plane → ℝ) : Prop where
  width : ε ∈ Ioc 0 ε₀
  a : ∀ i, Symbol ε d.L disk (W.a i)
  lead : ∀ i, Symbol ε d.L square (W.lead i)
  rem : ∀ i, Symbol ε d.L boxP (W.rem i)
  leading : ∀ i r, ∀ y : Plane, y.1 ∈ Icc 0 ε →
    (fun z => W.lead i (direction r,z)) =ᶠ[𝓝 y] d.obsLeading θ γ i.val r
  residual : d.ModeBoundOn 2 {p | ∃ J r, d.IsSlopeComponent ε₀ k J r ∧
    ∃ i, p = (J, W.res d G i r)}

def Pivot (W : Model) (d : FlatCollar) : Prop :=
  ∀ m : ℝ, d.frame.t (d.base (0,m)) ≠ 0 → (W.corner (0,0,m)).det ≠ 0

end QS.FrontierRows
