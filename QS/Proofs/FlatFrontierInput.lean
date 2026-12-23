module

public import QS.Proofs.FlatFrontierKernelSmooth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Inhomogeneous recurrence. L is the source-to-U transport divided
by bᵣ. N is the remaining transport of the three scaled components of
the source jet after removing their common scalar phase. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip

abbrev Y := Param × Plane

structure Input where
  L : Y → Fin 6 → RowV
  N : Y → Fin 3 → RowV
  base : Y → RowV

structure Bounded (I : Input) (d : FlatCollar) (ε : ℝ) : Prop where
  L : Symbol ε d.L boxP I.L
  N : Symbol ε d.L boxP I.N
  base : Symbol ε d.L boxP I.base

noncomputable section

def leadN (d : FlatCollar) (θ γ : Plane → ℝ) (i : ℕ) (z : Plane × Plane) : RowV :=
  let α : ℂ := ((-slopeC d θ γ z.1 z.2) ^ i * slopeQ d z.2 : ℝ)
  ![α * slopeG d θ γ z.1 z.2,0,α]

def pole (d : FlatCollar) (θ γ : Plane → ℝ) (z : Y) : ℂ :=
  -slopeC d θ γ z.1.2 z.2

def blend (d : FlatCollar) (θ γ : Plane → ℝ) (i : ℕ) (g : Y → RowV) (z : Y) : RowV :=
  leadN d θ γ i (z.1.2,z.2) + (z.1.1 * z.1.2.2) • g z

def count (i : ℕ) : ℕ := 2*i+5-max 5 (i+4)

namespace Input

variable (I : Input) (R : Kernel) (d : FlatCollar) (θ γ : Plane → ℝ)

def rem : ℕ → Y → RowV
  | 0 => I.base
  | i+1 => fun z =>
    let t := z.1.1
    let a : ℂ := z.1.2.2
    let u := R.row d false i (t,z.2)
    let g := rem i
    let b := blend d θ γ i g
    pole d θ γ z • g z + t • (meriv d b z + composeRow (b z) (I.N z)) +
      (t ^ count i * a ^ (i+1)) • composeRow u (I.L z)

def model : Model where
  a i := R.row d false i.val
  lead := principal d θ γ
  rem i := I.rem R d θ γ i.val

theorem lead_succ (i : ℕ) (z : Y) :
    leadN d θ γ (i+1) (z.1.2,z.2) = pole d θ γ z • leadN d θ γ i (z.1.2,z.2) := by
  funext j
  fin_cases j <;> simp [leadN,pole,pow_succ] <;> ring

def B (i : ℕ) := blend d θ γ i (I.rem R d θ γ i)

theorem B_succ (i : ℕ) (z : Y) :
    let b := I.B R d θ γ i
    let t := z.1.1
    let a : ℂ := z.1.2.2
    I.B R d θ γ (i+1) z = pole d θ γ z • b z +
      (t^2 * a) • (meriv d b z + composeRow (b z) (I.N z)) +
      (t ^ (count i + 1) * a ^ (i+2)) • composeRow (R.row d false i (t,z.2)) (I.L z) := by
  change blend d θ γ (i+1) _ z = _
  rw [blend,rem,lead_succ]
  dsimp only [B,blend]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ]
  ring

end Input
end

end QS.FrontierRows
