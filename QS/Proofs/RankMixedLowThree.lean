module

public import QS.Proofs.RankMixedJets
public import QS.Data.RankMixedCubic
import QS.Proofs.RankMixedLowTwo
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! **`RankMixed.Row32Identity`** (degree three of `BinormalMixedRigidity`).

`row32_exact`: on an open set of smooth data in L with `e ≠ 0` and the tilt law, **exactly**
`R₃₂ + 4(Da - φ) + 2I DQ + (2y DQ - (2xy - Dy)Q)/3 = (w/6) D²R₂₀`. The rows are the actual
rows of `QS.RankOne.Data.row`:
`R₃₂` by `RankRows.rep_eR32` in `QS.Data.RankMixedCubic` (see `gen/rank_mixed_disk.py`),
`R₂₀` by `RankRows.row_two_zero_closed`. Clear only powers of the positive `K`. -/

@[expose] public section

namespace QS.RankMixed

open QS.Pressure QS.RankOne QS.PressureRowModel QS.RankDisk QS.RankRows

noncomputable section

set_option linter.unusedSimpArgs false

variable {d : RankOne.Data} {J : Set ℝ}

/-- `E = x² + y² + w/4`. -/
def eE (d : RankOne.Data) (hJ : IsOpen J) : smooth J :=
  gx d hJ 0 ^ 2 + gy d hJ 0 ^ 2 + cst J (1 / 4) * gw d J

/-- `Q = 4 DE + 2 e w m`, `m = -s`. -/
def eQ (d : RankOne.Data) (hJ : IsOpen J) : smooth J :=
  cst J 4 * δ hJ (eE d hJ) - cst J (2 * d.c.e) * gw d J * gs d J

def eS (d : RankOne.Data) (hJ : IsOpen J) : smooth J :=
  gx d hJ 0 * gy d hJ 1 - gy d hJ 0 * gx d hJ 1 + (eE d hJ + gx d hJ 0 ^ 2 + gy d hJ 0 ^ 2) * gy d hJ 0

def ea (d : RankOne.Data) (hJ : IsOpen J) : smooth J :=
  δ hJ (eS d hJ) + cst J (3 * d.c.e / 2) * (-(gw d J * gs d J * gy d hJ 0) - gx d hJ 0)

/-- `R₂₀ = 2w Df₂ + initialTwoZero` in the generators. -/
def e20 (d : RankOne.Data) (hJ : IsOpen J) : smooth J :=
  cst J 2 * gw d J * gF d hJ 1 + (cst J (4 * d.c.I - 2 * d.c.P) + cst J (6 * d.c.P * d.c.h - 10) * gy d hJ 0 +
    gw d J * (cst J d.c.a₃ - cst J (3 * d.c.d₃) * gs d J + cst J (3 * d.c.e) * gs d J ^ 2 -
      cst J d.c.j * gs d J ^ 3) +
    (cst J (8 * d.c.I ^ 2) * gy d hJ 0 - cst J (2 * d.c.I) * gx d hJ 1 - cst J (8 * d.c.I) * gy d hJ 0 ^ 2 +
      cst J d.c.e - cst J d.c.j * gs d J - cst J 8 * gx d hJ 0 ^ 2 * gy d hJ 0 -
      cst J 2 * gx d hJ 0 * gy d hJ 1 + cst J 2 * gx d hJ 1 * gy d hJ 0 - cst J 16 * gy d hJ 0 ^ 3 -
      gy d hJ 2) * gv d J)

/-- Numerals are constants of the derivation (the product rule leaves `δ 2`, `δ 3`, ...). -/
theorem δ_ofNat (hJ : IsOpen J) (n : ℕ) [n.AtLeastTwo] :
    δ hJ (no_index (OfNat.ofNat n : smooth J)) = 0 := by
  exact (δ hJ).map_natCast n

theorem deriv_x (d : RankOne.Data) : deriv (x d) = deriv d.L₀ := rfl

theorem rep_eE (hreg : d.RegularOn J) : RankDisk.Rep (eE d hreg.isOpen) (E d) := fun p => by
  simp only [eE, E, G, x, y, w, map_add, map_mul, map_pow, ev_cst, ev_gx0 hreg p, ev_gy0 hreg p,
    ev_gw hreg p]
  ring

theorem rep_eQ (hreg : d.RegularOn J) : RankDisk.Rep (eQ d hreg.isOpen) (Q d) := fun p => by
  simp only [Q, ← RankDisk.Rep.deriv hreg.isOpen (rep_eE hreg) p]
  simp only [eQ, m, w, map_add, map_sub, map_mul, ev_cst, ev_gw hreg p, ev_gs hreg p]
  ring

theorem rep_eS (hreg : d.RegularOn J) : RankDisk.Rep (eS d hreg.isOpen) (S d) := fun p => by
  simp only [S, deriv_y, deriv_x, ← ev_gy1 hreg p, ← ev_gx1 hreg p, ← rep_eE hreg p]
  simp only [eS, G, x, y, map_add, map_sub, map_mul, map_pow, ev_gx0 hreg p, ev_gy0 hreg p]
  ring

theorem rep_ea (hreg : d.RegularOn J) : RankDisk.Rep (ea d hreg.isOpen) (a d) := fun p => by
  simp only [a, ← RankDisk.Rep.deriv hreg.isOpen (rep_eS hreg) p]
  simp only [ea, w, m, y, x, map_add, map_sub, map_mul, map_neg, ev_cst, ev_gw hreg p, ev_gs hreg p,
    ev_gy0 hreg p, ev_gx0 hreg p]
  ring

theorem rep_e20 (hreg : d.RegularOn J) (hric : d.RiccatiOn J) (hb : d.c.b = 0) :
    RankDisk.Rep (e20 d hreg.isOpen) (d.row 2 0) := fun p => by
  rw [row_two_zero_closed hreg hric hb p p.2, initialTwoZero]
  simp only [← ev_gy2 hreg p, ← ev_gy1 hreg p, ← ev_gx1 hreg p, ← ev_gF1 hreg hb p]
  simp only [e20, map_add, map_sub, map_mul, map_pow, ev_cst, ev_gw hreg p, ev_gv hreg p, ev_gx0 hreg p,
    ev_gy0 hreg p, ev_gs hreg p]
  ring

-- Expand the shared cubic and the product rules for the two derivatives of R₂₀.
set_option maxHeartbeats 6000000 in
/-- **The undivided identity of `R₃₂`**, exactly, with the second-derivative term `(w/6) D²R₂₀`. -/
theorem row32_exact (hL : d.c.InL) (he : d.c.e ≠ 0) (hreg : d.RegularOn J) (hric : d.RiccatiOn J)
    (p : J) :
    d.row 3 2 p + 4 * (deriv (a d) p - φ d p) + 2 * d.c.I * deriv (Q d) p +
      (2 * y d p * deriv (Q d) p - (2 * x d p * y d p - deriv (y d) p) * Q d p) / 3 =
      w d p / 6 * deriv (deriv (d.row 2 0)) p := by
  have hFrame : LFrame d J := ⟨hreg, hric, hL, hL.2.2.2.2 he⟩
  obtain ⟨hh, hb, hj, _, hd⟩ := hL
  have hd3 := hd he
  have hK := K_ne hreg p
  rw [← rep_eR32 hFrame p, ← RankDisk.Rep.deriv hreg.isOpen (rep_ea hreg) p,
    ← RankDisk.Rep.deriv hreg.isOpen (rep_eQ hreg) p, ← rep_eQ hreg p,
    ← RankDisk.Rep.deriv hreg.isOpen (RankDisk.Rep.deriv hreg.isOpen (rep_e20 hreg hric hb)) p,
    deriv_y, ← ev_gy1 hreg p]
  simp only [φ, y, x, w, m, G]
  simp only [eR32, ea, eS, eE, eQ, e20, map_zero, map_add, map_sub, map_mul, map_neg, map_pow,
    map_ofNat, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, δ_cst,
    δ_ofNat, Derivation.map_one_eq_zero,δ_gw hreg, δ_gv hreg, δ_gs₀ hreg hric hb, δ_gx, δ_gy, δ_gF,
    ev_cst, ev_gw hreg p, ev_gv hreg p, ev_gx0 hreg p, ev_gy0 hreg p, ev_gs hreg p, ev_gF0 hreg hb
    p, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, Nat.reduceAdd, pow_one, pow_zero, one_mul,
    mul_one, zero_add, mul_zero, zero_mul, add_zero, sub_zero, neg_zero]
  simp only [hh, hj, hd3]
  field_simp
  ring

/-- If `f = 0` on an open set, so is `D²f`. -/
theorem deriv_deriv_eq_zero {f : ℝ → ℝ} (hJ : IsOpen J) (hf : ∀ t ∈ J, f t = 0) {l : ℝ} (hl : l ∈ J) :
    deriv (deriv f) l = 0 := by
  have h1 : ∀ t ∈ J, deriv f t = 0 := fun t ht => by
    have e : f =ᶠ[nhds t] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hJ.mem_nhds ht) hf
    rw [e.deriv_eq, deriv_const]
  have e : deriv f =ᶠ[nhds l] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hJ.mem_nhds hl) h1
  rw [e.deriv_eq, deriv_const]

/-- `RankMixed.Row32Identity`: `R₂₀ = 0` on the open set, so `D²R₂₀ = 0` there. -/
theorem row32_identity_proof : Row32Identity := by
  intro d J hL he reg ric h20 l hl
  have h := row32_exact hL he reg ric ⟨l, hl⟩
  simp only at h
  rw [h, deriv_deriv_eq_zero reg.isOpen h20 hl, mul_zero]

end

end QS.RankMixed
