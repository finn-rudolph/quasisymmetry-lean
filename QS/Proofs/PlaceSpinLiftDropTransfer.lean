module

public import QS.Proofs.PlaceSpinLiftDropInterval
import QS.Lib.CertSum
import Mathlib.Tactic.IntervalCases

/-! No seventh derivative is needed in the germ comparison. The only
new slot beyond the coefficients of `PlaceProjection` is the constant B₄₀ at 39. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Drop

open Cert Face Rows PressureInput PressureRowModel PressureQuartic Quartic

noncomputable section

open Pressure
open scoped LaurentSeries ContDiff

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {p : CPoly}

def coeff (d : PressureData) (s : ℝ) (i : ℕ) : ℂ :=
  if i = 39 then (d.profiles.b 4 0 : ℂ) else Lift.coefficients d s i

theorem old (d : PressureData) (s : ℝ) (i : ℕ) (hi : i < 39) :
    constants d s i = coeff d s i := by
  unfold coeff Lift.coefficients Lift.args
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rfl

theorem jet_coeff (a : Orbit d J s) (i : ℕ) (hi : i ∈ List.range 40 ++ [44,45,46,47]) :
    (jet a.curve (d.germX s) (d.coord s 2) (d.coord s 3) (coeff d s) i : ℂ⸨X⸩) =
      taylorAt (expanded d i) s := by
  by_cases h : i = 39
  · subst i
    change _ = taylorAt (fun _ => d.profiles.b 4 0) s
    rw [taylor_const]
    rfl
  have ha : expanded d i = Lift.args d i := by
    unfold Lift.args
    split
    · rfl
    have hh := List.mem_append.mp hi
    simp only [List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hh
    exact expanded_lt (by omega)
  rw [ha,← Lift.extended_jet a.reg a.mem a.part a.curve i]
  by_cases hj : i < 25
  · interval_cases i <;> rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
  rw [Nat.add_comm] at h ⊢
  change ((algebraMap ℂ (d.germField s) (coeff d s (i+25)) : d.germField s) : ℂ⸨X⸩) = _
  rw [coeff,ite_eq_right h]
  rfl

def supported (p : CPoly) := RowLift.suppOk (List.range 40 ++ [44,45,46,47]) 48 (orAll p)

theorem transfer (a : Orbit d J s) (hp : supported p = true) :
    (d.germField s).val.toRingHom (eval (jet a.curve (d.germX s) (d.coord s 2) (d.coord s 3) (coeff d s)) p) =
      taylorAt (fun l => val (expanded d) l p) s := by
  have hu := fun i => (Quartic.smooth a.reg i).contDiffAt (a.reg.isOpen.mem_nhds a.mem)
  change (d.germField s).val (eval _ p) = taylorAt (fun l => eval (fun i => expanded d i l) p) s
  rw [map_eval,(transfer_eval hu p).2]
  unfold eval
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  unfold mono
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : digit t.2 i = 0
  · rw [hi,pow_zero,pow_zero]
  have hs := RowLift.suppOk_spec hp i (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (digit_le_orAll ht i)))
  exact congrArg (· ^ digit t.2 i) (jet_coeff a i hs)

theorem band_support : supported band = true := by decide +kernel

theorem at_germ (a : Orbit d J s) (hp : supported residual = true)
    (hz : Vanishes (expanded d) J lowerRows) (hc : Vanishes (expanded d) J row42) :
    let y := jet a.curve (d.germX s) (d.coord s 2) (d.coord s 3) (coeff d s)
    eval y residual = -2 * eval y band := by
  dsimp only
  apply (d.germField s).val.injective
  rw [map_mul,map_neg,map_ofNat,transfer a hp,transfer a band_support]
  have hu := fun i => (Quartic.smooth a.reg i).contDiffAt (a.reg.isOpen.mem_nhds a.mem)
  have he := taylor_congr (s := s) (f := fun l => val (expanded d) l residual)
    (g := fun l => -2 * val (expanded d) l band)
    (Filter.eventually_of_mem (a.reg.isOpen.mem_nhds a.mem) fun l hl =>
      band_value a.reg a.part a.rows.1 hz hl (hc l hl))
  rw [he,taylor_mul (f := fun _ => -2) (g := fun l => val (expanded d) l band) contDiffAt_const (transfer_eval hu band).1,taylor_const]
  rw [Complex.ofReal_neg,Complex.ofReal_ofNat,map_neg,map_ofNat]

end
end QS.PressurePlace.LiftJet.Spin.Drop
