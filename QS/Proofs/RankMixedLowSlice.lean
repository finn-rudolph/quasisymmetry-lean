module

public import QS.Proofs.RankMixedFourSliceJets
public import QS.Proofs.RankMixedLowThreeOne
import QS.Proofs.RankMixedLowThree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! **`RankSlice.row_jets` for `BinormalSliceRigidity`** (L with `e = d₃ = 0`), from the
differential-ring forms of the two free cubic rows in `QS.Data.RankMixedCubic`
(`gen/rank_mixed_disk.py`). The scales are K, 3K and 6K respectively. No R₂₀ or R₃₀ vanishing
is used here. -/

@[expose] public section

namespace QS.RankMixed

open QS.Pressure QS.RankOne QS.PressureRowModel QS.RankDisk QS.RankRows

noncomputable section

set_option linter.unusedSimpArgs false

variable {d : RankOne.Data} {J : Set ℝ}

theorem xL (hreg : d.RegularOn J) (p : J) (n : ℕ) : deriv^[n] d.L₀ p = ev p (gx d hreg.isOpen n) :=
  (rep_gx hreg n p).symm

theorem yD (hreg : d.RegularOn J) (p : J) (n : ℕ) : deriv^[n] d.y p = ev p (gy d hreg.isOpen n) :=
  (rep_gy hreg n p).symm

theorem yD1 (hreg : d.RegularOn J) (p : J) : ev p (gy d hreg.isOpen 1) = deriv d.y p :=
  rep_gy hreg 1 p

theorem rep_gF (hreg : d.RegularOn J) (hb : d.c.b = 0) (n : ℕ) :
    RankDisk.Rep (gF d hreg.isOpen n) (deriv^[n] (d.f 2)) := by
  induction n with
  | zero => exact fun p => ev_gF0 hreg hb p
  | succ n ih =>
    intro p
    rw [← δ_gF, Function.iterate_succ_apply']
    exact RankDisk.Rep.deriv hreg.isOpen ih p

theorem fF (hreg : d.RegularOn J) (hb : d.c.b = 0) (p : J) (n : ℕ) :
    deriv^[n] (d.f 2) p = ev p (gF d hreg.isOpen n) :=
  (rep_gF hreg hb n p).symm

-- Evaluate the whole row on the slice and clear the nonzero curvature denominator.
set_option maxHeartbeats 5000000 in
theorem slice20 (hL : d.c.InL) (he : d.c.e = 0) (hd : d.c.d₃ = 0) (hreg : d.RegularOn J)
    (hric : d.RiccatiOn J) (p : J) : d.K p * d.row 2 0 p = RankSlice.n20 (RankSlice.realJets d p) := by
  obtain ⟨hh, hb, hj, _, _⟩ := hL
  have hK := (hreg.positive p p.2).ne'
  rw [← rep_e20 hreg hric hb p]
  simp only [RankSlice.n20, RankSlice.realJets, Data.y, xL hreg p, yD hreg p, fF hreg hb p, ← ev_gx1
    hreg p, ← yD1 hreg p, ← ev_gF1 hreg hb p]
  simp only [e20, map_zero, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, δ_cst, δ_gw hreg, δ_gv
    hreg, δ_gs₀ hreg hric hb, δ_gx, δ_gy, δ_gF, ev_cst, ev_gw hreg p, ev_gv hreg p, ev_gx0 hreg p,
    ev_gy0 hreg p, ev_gs hreg p, ev_gF0 hreg hb p, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
    Nat.reduceAdd, pow_one, pow_zero, one_mul, mul_one, zero_add, mul_zero, zero_mul, add_zero,
    sub_zero, neg_zero, δ_ofNat, Derivation.map_one_eq_zero]
  simp only [Data.K, hh, hj, he, hd]
  field_simp
  ring

-- Evaluate the whole row on the slice and clear the nonzero curvature denominator.
set_option maxHeartbeats 5000000 in
theorem slice31 (hL : d.c.InL) (he : d.c.e = 0) (hd : d.c.d₃ = 0) (hreg : d.RegularOn J)
    (hric : d.RiccatiOn J) (p : J) :
    3 * d.K p * d.row 3 1 p = RankSlice.n31 (RankSlice.realJets d p) := by
  have hFrame : LFrame d J := ⟨hreg, hric, hL, hd⟩
  obtain ⟨hh, hb, hj, _, _⟩ := hL
  have hK := (hreg.positive p p.2).ne'
  rw [← rep_eR31 hFrame p]
  simp only [RankSlice.n31, RankSlice.realJets, Data.y, xL hreg p, yD hreg p, fF hreg hb p, ← ev_gx1
    hreg p, ← yD1 hreg p, ← ev_gF1 hreg hb p]
  simp only [eR31, map_zero, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, δ_cst, δ_gw hreg, δ_gv
    hreg, δ_gs₀ hreg hric hb, δ_gx, δ_gy, δ_gF, ev_cst, ev_gw hreg p, ev_gv hreg p, ev_gx0 hreg p,
    ev_gy0 hreg p, ev_gs hreg p, ev_gF0 hreg hb p, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
    Nat.reduceAdd, pow_one, pow_zero, one_mul, mul_one, zero_add, mul_zero, zero_mul, add_zero,
    sub_zero, neg_zero, δ_ofNat, Derivation.map_one_eq_zero]
  simp only [Data.K, hh, hj, he, hd]
  field_simp
  ring

-- Evaluate the whole row on the slice and clear the nonzero curvature denominator.
set_option maxHeartbeats 5000000 in
theorem slice32 (hL : d.c.InL) (he : d.c.e = 0) (hd : d.c.d₃ = 0) (hreg : d.RegularOn J)
    (hric : d.RiccatiOn J) (p : J) :
    6 * d.K p * d.row 3 2 p = RankSlice.n32 (RankSlice.realJets d p) := by
  have hFrame : LFrame d J := ⟨hreg, hric, hL, hd⟩
  obtain ⟨hh, hb, hj, _, _⟩ := hL
  have hK := (hreg.positive p p.2).ne'
  rw [← rep_eR32 hFrame p]
  simp only [RankSlice.n32, RankSlice.realJets, Data.y, xL hreg p, yD hreg p, fF hreg hb p, ← ev_gx1
    hreg p, ← yD1 hreg p, ← ev_gF1 hreg hb p]
  simp only [eR32, map_zero, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, δ_cst, δ_gw hreg, δ_gv
    hreg, δ_gs₀ hreg hric hb, δ_gx, δ_gy, δ_gF, ev_cst, ev_gw hreg p, ev_gv hreg p, ev_gx0 hreg p,
    ev_gy0 hreg p, ev_gs hreg p, ev_gF0 hreg hb p, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
    Nat.reduceAdd, pow_one, pow_zero, one_mul, mul_one, zero_add, mul_zero, zero_mul, add_zero,
    sub_zero, neg_zero, δ_ofNat, Derivation.map_one_eq_zero]
  simp only [Data.K, hh, hj, he, hd]
  field_simp
  ring

/-- The jet evaluations of `QS.RankSlice.row_jets` for `BinormalSliceRigidity`. -/
theorem row_jets_proof (d : RankOne.Data) (hL : d.c.InL) (he : d.c.e = 0) (hd : d.c.d₃ = 0)
    (reg : d.RegularOn Set.univ) (ric : d.RiccatiOn Set.univ) (l : ℝ) :
    d.K l * d.row 2 0 l = RankSlice.n20 (RankSlice.realJets d l) ∧
      3 * d.K l * d.row 3 1 l = RankSlice.n31 (RankSlice.realJets d l) ∧
      6 * d.K l * d.row 3 2 l = RankSlice.n32 (RankSlice.realJets d l) :=
  ⟨slice20 hL he hd reg ric ⟨l, trivial⟩, slice31 hL he hd reg ric ⟨l, trivial⟩,
    slice32 hL he hd reg ric ⟨l, trivial⟩⟩

end

end QS.RankMixed
