module

public import QS.Lib.ClockOppositeJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Match Resonance.row on the chart. The three exceptional profile
slots are fixed by the two endpoint equations and the first-column
value of d₀−3jB₁₁. The remaining slots retain their actual values. -/

@[expose] public section

namespace QS.ClockExclusion.Opposite

open Site Site.Fibre Site.Fibre.Watch Support Column
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}

structure Profiles (p : ℕ → M) : Prop where
  shift : p 2 = 5/2
  d : p 4 = 26/3 + 3*p 3
  cubic : p 5 = 17/2

theorem Full.profiles (h : Full c ep)
    (hd : u.d₀-3*orientation ep.rev*u.B₁₁ = 26/3) : Profiles (params a) := by
  constructor
  · have hh := h.given.chi
    rw [h.R,h.G] at hh
    change Support.shift a = _
    linear_combination hh/2
  · rw [h.given.place.1] at hd
    have hh := congrArg (incl a) hd
    rw [map_sub,map_mul,map_mul,map_ofNat,map_div₀,map_ofNat,map_ofNat] at hh
    change incl a u.d₀ = 26/3 + 3*incl a (orientation f.r*u.B₁₁)
    rw [map_mul]
    linear_combination hh
  have hh := h.given.mRem
  dsimp only at hh
  rw [h.R,h.G] at hh
  change cubicProfile a = _
  linear_combination -hh/12

open PowerSeries (C coeff constantCoeff)

def test (T : M) (g : ℕ → M) := Resonance.restore (C T) (C (6:M)⁻¹)
  (fun j => (Resonance.model j).val (Square.insert g))

private theorem fixed (hp : Profiles (params a)) (T x y v l : M)
    (j : ℕ) (hj : Station.used j) (hf : ¬(4 ≤ j ∧ j ≤ 15)) :
    test T (Resonance.args (params a) x y v l) j = C (Column.fixed a j) := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨
      j = 29 ∨ j = 30 ∨ j = 35 ∨ j = 37 by unfold Station.used at hj;omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [test,Resonance.restore,Resonance.slot,Resonance.model,Resonance.args,Resonance.B,
      Station.model,Station.e,Station.B,Station.q₀,Station.W,Station.d,Column.fixed,
      Formula.val,Edge.prod,Edge.sum,Square.insert,hp.shift,hp.d,hp.cubic]
  all_goals
    simp only [← map_ofNat (C (R := M)),← map_mul,← map_neg,← map_add]
    congr 1
    ring

theorem Full.line (h : Full c ep) (hi : i ≤ a.e) (hp : Profiles (params a))
    (k : ℕ) (l : M) (hl : Level (incl a ep.spin) (values c i k) (l/3))
    (j : ℕ) (hj : Station.used j) :
    let y := values c i k
    let T := incl a ep.spin
    Column.Line (pairProbe a.ep a.bp hi) k (Column.coord c j)
      (test T (Resonance.args (params a) (y 4) (y 5) (T*y 12) l) j) := by
  dsimp only
  by_cases hf : 4 ≤ j ∧ j ≤ 15
  · rw [Column.coord,ite_eq_left hf]
    have hv : Var (pairProbe a.ep a.bp hi) k (c.y j) (anchor a ep j)
        (values c i k j) := ⟨(h.low hi).jet j hf.1 (by omega),rfl⟩
    rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15
        by unfold Station.used at hj;omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold Column.Line <;>
      simp [test,Resonance.restore,Resonance.slot,Resonance.model,Resonance.args,
        Resonance.X,Resonance.Y,Resonance.V,Resonance.L,Resonance.z,Resonance.oddJet,
        Resonance.vary,Resonance.minus,Formula.val,Edge.prod,Edge.sum,Square.insert,
        PowerSeries.coeff_C_mul,PowerSeries.coeff_C,map_ofNat] <;>
      convert hv using 1 <;> try norm_num [anchor,h.R]
    · exact hl.du.symm
    · exact hl.ddu.symm
    · simpa only [mul_neg] using hl.spin.symm
    · rw [hl.v];ring
    · rw [hl.w];ring
    rw [hl.z];ring
  rw [fixed hp _ _ _ _ _ j hj hf,Column.coord,ite_eq_right hf]
  exact .const _ _ _

end
end QS.ClockExclusion.Opposite
