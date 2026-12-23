module

public import QS.Lib.ClockColumnRead
public import QS.Lib.ClockColumnTable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Read all four first variations with free log derivatives. The
entries use the absolute spin, so there is no division by its limit. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry)
open Cert PressurePlace PressurePlace.Face

noncomputable section

structure Base (M : Type) where
  R : M
  T : M
  E : M
  B : M
  d : M
  F : M
  W : M
  b : M
  c₁₂ : M
  G : M

variable {M : Type} [Field M]

def Base.r (z : Base M) := z.d - 3*z.B

def Base.sample (z : Base M) (δ : ℕ → M) : ℕ → M
  | 0 => z.R
  | 1 => z.T
  | 2 => z.E
  | 3 => z.B
  | 4 => z.d
  | 5 => z.F
  | 6 => z.W
  | 7 => z.b
  | 8 => z.c₁₂
  | 9 => z.G
  | 10 => δ 4
  | 11 => δ 5
  | 12 => δ 6
  | 13 => δ 7
  | 14 => δ 12
  | 15 => δ 13
  | 16 => 1
  | 17 => δ 14
  | _ => δ 15

def Base.variation (z : Base M) (δ : ℕ → M) : Corner.Col M :=
  let v := z.sample δ
  ⟨Taylor.q.val v,Taylor.curl.val v,Taylor.m.val v,Taylor.n.val v⟩

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {a : p.Pair M} {c : Chart a} {i k : ℕ}

def point (a : p.Pair M) (ep : u.EndPoint) : Base M :=
  ⟨incl a ep.speed,incl a ep.spin,params a 2,params a 3,params a 4,params a 5,
    params a 6,params a 7,params a 8,params a 9⟩

def delta (c : Chart a) (i k j : ℕ) := entry (c.y j) i a.b k

private theorem fixed_test (a : p.Pair M) (ep : u.EndPoint) (δ : ℕ → M)
    (ρ : Formula) (j : ℕ) (hj : Station.used j) (hf : ¬(4 ≤ j ∧ j ≤ 15)) :
    (Taylor.model ρ j).val (Square.insert ((point a ep).sample δ)) = PowerSeries.C (fixed a j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨
      j = 29 ∨ j = 30 ∨ j = 35 ∨ j = 37 by unfold Station.used at hj;omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Taylor.model,fixed,Station.model,Station.e,Station.B,Station.q₀,Station.W,Station.d,
      Formula.val,Edge.sum,Square.insert,Base.sample,point,map_ofNat]

variable [CharZero M]

theorem test (g : Given c ep) (hi : 0 < i) (k : ℕ) {ρ : Formula}
    (hρ : ρ.val (Square.insert ((point a ep).sample (delta c i k))) =
      PowerSeries.C (incl a ep.speed)) (j : ℕ) (hj : Station.used j) :
    Line (Support.column ep.speed a.bp hi) k (coord c j)
      ((Taylor.model ρ j).val (Square.insert ((point a ep).sample (delta c i k)))) := by
  by_cases hf : 4 ≤ j ∧ j ≤ 15
  · rw [coord,ite_eq_left hf]
    have hn : Near (Support.column ep.speed a.bp hi) (c.y j) (anchor a ep j) :=
      g.jets j hf.1 (by omega)
    have hv : Var (Support.column ep.speed a.bp hi) k (c.y j) (anchor a ep j)
        (delta c i k j) := ⟨hn,rfl⟩
    have hn3 (v : M) : (-v)^3 = -(v^3) := by ring
    have hp (v : M) (l : ℕ) : PowerSeries.coeff 1 ((PowerSeries.C v)^l) = 0 := by
      rw [← map_pow,PowerSeries.coeff_C,ite_eq_right one_ne_zero]
    rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15
        by unfold Station.used at hj;omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Taylor.model,Taylor.X,Taylor.U,Taylor.D,Taylor.D₂,Taylor.t,Taylor.V,Taylor.A,
        Taylor.L,Taylor.z,Station.T,Edge.prod,Edge.sum,Formula.val,val_power,hρ] <;>
      unfold Line <;>
      simpa [Square.insert,Base.sample,point,anchor,PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C,PowerSeries.coeff_one_mul,sub_eq_add_neg,hp,hn3] using hv
  rw [fixed_test a ep _ ρ j hj hf,coord,ite_eq_right hf]
  exact .const _ _ _

theorem variation (g : Given c ep) (hi : 0 < i) (k : ℕ) {ρ F H : Formula}
    {w : ℤ} {q : CPoly}
    (hρ : ρ.val (Square.insert ((point a ep).sample (delta c i k))) =
      PowerSeries.C (incl a ep.speed)) (h : Station.ok w q H = true)
    (hc : Taylor.agrees ρ (Station.change q) F = true) :
    entry (eval (Harmonic.inputs c.y) q) i a.b k =
      rate a ^ w * F.val ((point a ep).sample (delta c i k)) := by
  rw [read (test g hi k hρ) h,Taylor.read hc (by rfl)]

end
end QS.ClockExclusion.Column
