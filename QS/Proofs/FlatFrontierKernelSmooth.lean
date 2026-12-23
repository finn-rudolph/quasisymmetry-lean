module

public import QS.Proofs.FlatFrontierSymbol
public import QS.Proofs.FlatFrontierSymbolBound
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Regularity of all normalized homogeneous rows, and vanishing of the slow column on the join. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip

structure Regular (R : Kernel) (d : FlatCollar) (ε : ℝ) : Prop where
  width : ε ∈ Ioc 0 d.ε
  A : Symbol ε d.L disk R.A
  b : Symbol ε d.L disk R.b
  p : SmoothPeriod ε d.L R.p
  C : Symbol ε d.L disk R.C
  cancel : Symbol ε d.L disk R.cancel
  H : SmoothPeriod ε d.L R.H
  zero : ∀ m : ℝ, R.H (0,m) = 0

theorem param_symbol {ε L : ℝ} : Symbol ε L disk (fun z => z.1) :=
  Symbol.scalar fun _ _ => contDiffAt_id

namespace Regular

variable {R : Kernel} {d : FlatCollar} {ε : ℝ} (h : Regular R d ε) (hv : d.Valid)

include h

theorem zero_column (i : ℕ) (m : ℝ) : R.column d i (0,m) = 0 := by
  induction i generalizing m with
  | zero => exact h.zero m
  | succ i ih =>
    simp only [Kernel.column,ih,mul_zero,add_zero,chartT]
    simp only [deriv_const,smul_zero]

include hv

theorem column (i : ℕ) : SmoothPeriod ε d.L (R.column d i) := by
  induction i with
  | zero => exact h.H
  | succ i ih =>
    rw [Kernel.column]
    have ha := ((FlatFixed.reg_scale hv h.width.1 h.width.2).inv
      (fun _ => FlatFixed.scale_ne hv h.width.2)).mul (ih.lift.partialM h.width.1)
    have hh := ha.add (h.p.mul ih)
    convert hh using 1
    funext y
    simp [FlatFixed.scale,scaleT,chartT,dm,Complex.real_smul]

theorem weight (i : ℕ) : Symbol ε d.L disk (R.weight d i) :=
  (param_symbol.pow _).mul (Symbol.field (h.column hv i))

theorem row (full : Bool) (i : ℕ) : Symbol ε d.L disk (R.row d full i) := by
  induction i with
  | zero => exact h.C
  | succ i ih =>
    cases i with
    | zero =>
      rw [Kernel.row]
      refine ((h.C.T hv h.width.1 h.width.2).add h.cancel).add ?_
      cases full
      · exact Symbol.const 0
      · exact (Symbol.field h.H).smul h.b
    | succ i =>
      rw [Kernel.row]
      refine (ih.mixRow h.A).add (param_symbol.smul ((ih.T hv h.width.1 h.width.2).add ?_))
      cases full
      · exact Symbol.const 0
      · exact (h.weight hv (i+1)).smul h.b

theorem bundle : Smooth (R.bundle d) ε d.L := by
  have ha := Symbol.field (K := disk) (FlatFixed.reg_scale hv h.width.1 h.width.2)
  have hl : Symbol ε d.L disk (R.matrix d true) := Symbol.pi fun i => h.row hv true i.val
  refine ⟨ha.smul (h.A.apply op),ha.smul (h.b.apply form),ha.mul (Symbol.field h.p),
    hl.apply op,?_,?_,?_⟩
  · have hs (i : Fin 6) : SmoothPeriod ε d.L (fun y => (R.bundle d).H y i) := by
      simp only [Kernel.bundle]
      by_cases hi : i.val < 2
      · simp only [ite_eq_left hi]
        exact h.column hv i.val
      · simp only [ite_eq_right hi]
        exact SmoothPeriod.const _
    exact ⟨fun _ hy => contDiffAt_pi.mpr fun i => (hs i).smooth _ hy,
      fun _ hy => funext fun i => (hs i).step _ hy⟩
  · apply Symbol.pi
    intro i
    simp only [Kernel.bundle]
    by_cases hi : i.val < 2
    · simp only [ite_eq_left hi]
      exact Symbol.const _
    · simp only [ite_eq_right hi]
      exact (param_symbol.pow _).mul (Symbol.field (h.column hv i.val))
  · intro t _ m
    funext i
    simp [Kernel.bundle,h.zero_column]

end Regular

end QS.FrontierRows
