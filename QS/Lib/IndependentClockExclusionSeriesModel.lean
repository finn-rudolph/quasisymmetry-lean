module

public import QS.Lib.IndependentClockExclusionSeriesRow
import Mathlib.Tactic.Ring

/-! Input for a finite calculation. Slot i < 39 holds the constant
coefficient of the corresponding normalized input. Later slots hold
the nine entries X,V,U and the six mode coefficients in order at
each positive degree. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock PowerSeries Packed Edge

noncomputable section

def code (i n : ℕ) := 39+9*n+i

def unknown (p : Packed) (i : ℕ) : Seq
  | 0 => p
  | n+1 => v (code i n)

def tilt := unknown empty 0
def speed := unknown (Packed.const 1) 1
def spin := unknown empty 2

def jets (f : Seq) : ℕ → Seq
  | 0 => f
  | n+1 => mul speed (scale (jets f n) (n+1))

def model (i : ℕ) : Seq :=
  if i = 4 then tilt
  else if 5 ≤ i ∧ i < 12 then jets (add tilt speed) (i-5)
  else if 12 ≤ i ∧ i < 19 then jets spin (i-12)
  else if 19 ≤ i ∧ i < 25 then unknown (v i) (i-16)
  else fixed (v i)

def Q := row model 4 RowLift.jet_Q2_0
def CRow := row model 5 RowLift.jet_C_0
def M := row model 5 RowLift.jet_M_0
def N := row model 7 RowLift.jet_N_0

end
end QS.ClockExclusion.Series

namespace QS.ClockExclusion.Rapid

open ActiveClock PowerSeries Packed Edge Series

noncomputable section

variable {u : Site} (w : Rapid u)

def source (i : ℕ) : u.Reg :=
  if i = 0 then w.X₀ else if i = 1 then w.V₀ else if i = 2 then w.U₀ else w.input (16+i)

def env (k : ℕ) : u.Res :=
  if k < 39 then u.res (w.input k)
  else coeff ((k-39)/9+1) (w.series (w.source ((k-39)%9)))

theorem env_low {k : ℕ} (hk : k < 39) : w.env k = u.res (w.input k) := by
  rw [env,ite_eq_left hk]

theorem env_code {i : ℕ} (hi : i < 9) (n : ℕ) :
    w.env (Series.code i n) = coeff (n+1) (w.series (w.source i)) := by
  rw [env,ite_eq_right (by unfold Series.code; omega),
    show (code i n - 39)/9 = n by unfold Series.code; omega,
    show (code i n - 39)%9 = i by unfold Series.code; omega]

theorem unknown_val {i : ℕ} {p : Packed} (hi : i < 9) (h : Gives w.env p (u.res (w.source i))) :
    Represents w.env (unknown p i) (w.series (w.source i)) := by
  rintro (_|n)
  · rw [coeff_zero_eq_constantCoeff_apply]
    have he : constantCoeff (w.series (w.source i)) = u.res (w.source i) := w.dev.start _
    rw [he]
    exact h
  rw [← w.env_code hi]
  exact Packed.var _ _

theorem tilt_val : Represents w.env Series.tilt (w.series w.X₀) := by
  apply w.unknown_val (i := 0) (by decide)
  change Gives _ _ (u.res w.X₀)
  rw [w.resX]
  exact zero_val _

theorem speed_val : Represents w.env Series.speed (w.series w.V₀) := by
  apply w.unknown_val (i := 1) (by decide)
  change Gives _ _ (u.res w.V₀)
  rw [w.resV]
  simpa only [Int.cast_one] using num w.env 1

theorem spin_val : Represents w.env Series.spin (w.series w.U₀) := by
  apply w.unknown_val (i := 2) (by decide)
  change Gives _ _ (u.res w.U₀)
  rw [w.resU]
  exact zero_val _

theorem jets_val {k : ℕ} {p : Seq} (hk : k = 5 ∨ k = 12)
    (h : Represents w.env p (w.series (w.input k))) {n : ℕ} (hn : n ≤ 6) :
    Represents w.env (Series.jets p n) (w.series (w.input (k+n))) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Series.jets,w.step hn _ hk,prop,map_add,map_mul,map_mul,map_mul,w.delta,w.z_eq,
      w.const,map_add,map_natCast,map_one,map_add,map_natCast,map_one]
    convert w.speed_val.mul ((ih (by omega)).scale (n+1)) using 1
    push_cast
    ring

end
end QS.ClockExclusion.Rapid
