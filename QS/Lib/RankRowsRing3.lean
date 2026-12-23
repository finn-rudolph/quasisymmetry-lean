module

public import QS.Lib.RankRowsTwo
public import QS.Lib.RankRowsShape3
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! **Differential generators** of the ring `smooth J` for the rows of `RankOneDisk` with `b = 0`
under the tilt law:
`w = k²`, `iw = 1/k²`, `xₙ = Dⁿ(Dk/k)`, `y₀ = τ - I`, `yₙ = Dⁿτ`, `s`, `fₙ = Dⁿf₂`, with
`Dw = 2 w x₀`, `D iw = -2 iw x₀` (from `k · (1/k) = 1`) and `Ds = -h - 2 y₀ iw` (tilt law).
Every coefficient of the recursion through degree three is a polynomial in these generators
(`RankMixedCubic`). -/

@[expose] public section

namespace QS.RankRows

open QS.Pressure QS.RankOne QS.PressureRowModel QS.RankDisk

noncomputable section

variable {d : Data} {J : Set ℝ}

def gw (d : Data) (J : Set ℝ) : smooth J := gk d J ^ 2

def gv (d : Data) (J : Set ℝ) : smooth J := gi d J ^ 2

def gf (d : Data) (J : Set ℝ) : smooth J := lift J (d.f 2)

def gx (d : Data) (hJ : IsOpen J) (n : ℕ) : smooth J := (δ hJ)^[n] (eL d hJ)

def gy (d : Data) (hJ : IsOpen J) : ℕ → smooth J
  | 0 => gt d J - cst J d.c.I
  | n + 1 => (δ hJ)^[n + 1] (gt d J)

def gF (d : Data) (hJ : IsOpen J) (n : ℕ) : smooth J := (δ hJ)^[n] (gf d J)

theorem δ_gx (hJ : IsOpen J) (n : ℕ) : δ hJ (gx d hJ n) = gx d hJ (n + 1) := by
  simp only [gx, Function.iterate_succ_apply']

theorem δ_gy (hJ : IsOpen J) (n : ℕ) : δ hJ (gy d hJ n) = gy d hJ (n + 1) := by
  cases n with
  | zero => simp only [gy, map_sub, δ_cst, sub_zero, zero_add, Function.iterate_one]
  | succ n => simp only [gy, Function.iterate_succ_apply']

theorem δ_gF (hJ : IsOpen J) (n : ℕ) : δ hJ (gF d hJ n) = gF d hJ (n + 1) := by
  simp only [gF, Function.iterate_succ_apply']

section regular

variable (hreg : d.RegularOn J)
include hreg

theorem δ_gw : δ hreg.isOpen (gw d J) = 2 * gw d J * gx d hreg.isOpen 0 := by
  have h1 := gk_mul_gi hreg
  simp only [gw, gx, Function.iterate_zero, id, eL, Derivation.leibniz_pow, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination (-2 * gk d J * δ hreg.isOpen (gk d J)) * h1

theorem δ_gv : δ hreg.isOpen (gv d J) = -2 * gv d J * gx d hreg.isOpen 0 := by
  simp only [gv, gx, Function.iterate_zero, id, eL, Derivation.leibniz_pow, nsmul_eq_mul,
    smul_eq_mul, δ_gi hreg, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem δ_gs₀ (hric : d.RiccatiOn J) (hb : d.c.b = 0) :
    δ hreg.isOpen (gs d J) = cst J (-d.c.h) - 2 * gy d hreg.isOpen 0 * gv d J := by
  have h2 : cst J (2 : ℝ) = (2 : smooth J) := map_ofNat _ 2
  rw [δ_gs hreg hric hb, h2]
  simp only [gy, gv]

theorem ev_gw (x : J) : ev x (gw d J) = d.K x := by
  simp only [gw, map_pow, rep_k hreg x, Data.K]

theorem ev_gv (x : J) : ev x (gv d J) = (d.K x)⁻¹ := by
  simp only [gv, map_pow, rep_i hreg x, Data.K, inv_pow]

theorem ev_gx0 (x : J) : ev x (gx d hreg.isOpen 0) = d.L₀ x := rep_L hreg x

theorem ev_gx1 (x : J) : ev x (gx d hreg.isOpen 1) = deriv d.L₀ x :=
  RankDisk.Rep.deriv hreg.isOpen (rep_L hreg) x

theorem ev_gy0 (x : J) : ev x (gy d hreg.isOpen 0) = d.τ x - d.c.I := by
  simp only [gy, map_sub, rep_t hreg x, ev_cst]

theorem ev_gy1 (x : J) : ev x (gy d hreg.isOpen 1) = deriv d.τ x :=
  RankDisk.Rep.deriv hreg.isOpen (rep_t hreg) x

theorem ev_gy2 (x : J) : ev x (gy d hreg.isOpen 2) = deriv (deriv d.τ) x :=
  RankDisk.Rep.deriv hreg.isOpen (RankDisk.Rep.deriv hreg.isOpen (rep_t hreg)) x

theorem ev_gs (x : J) : ev x (gs d J) = d.s x := rep_s hreg x

theorem rep_f (hb : d.c.b = 0) : RankDisk.Rep (gf d J) (d.f 2) :=
  ev_lift (hreg.free hb 2 (by norm_num) (by norm_num))

theorem ev_gF0 (hb : d.c.b = 0) (x : J) : ev x (gF d hreg.isOpen 0) = d.f 2 x := rep_f hreg hb x

theorem ev_gF1 (hb : d.c.b = 0) (x : J) : ev x (gF d hreg.isOpen 1) = deriv (d.f 2) x :=
  RankDisk.Rep.deriv hreg.isOpen (rep_f hreg hb) x

end regular
/-- Shared gauge for both binormal cases. Leave the mixed coefficient and all
derivatives of the free quadratic term arbitrary. -/
structure LFrame (d : Data) (J : Set ℝ) : Prop where
  reg : d.RegularOn J
  ric : d.RiccatiOn J
  hL : d.c.InL
  hd : d.c.d₃ = 0

namespace LFrame

variable (H : LFrame d J)

theorem hh (H : LFrame d J) : d.c.h = 1 := H.hL.1
theorem hb (H : LFrame d J) : d.c.b = 0 := H.hL.2.1
theorem hj (H : LFrame d J) : d.c.j = 0 := H.hL.2.2.1

include H

theorem tau (p : J) : d.τ p = ev p (gy d H.reg.isOpen 0) + d.c.I := by
  rw [ev_gy0 H.reg p, sub_add_cancel]

theorem tilt (p : J) :
    deriv d.s p = -1 - 2 * ev p (gy d H.reg.isOpen 0) * (d.K p)⁻¹ := by
  rw [H.ric p p.2, H.hh, H.hb, ev_gy0 H.reg p, div_eq_mul_inv]
  ring

end LFrame


end

end QS.RankRows
