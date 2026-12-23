module

public import QS.Proofs.RankMixedJets
public import QS.Data.RankMixedCubic
import QS.Proofs.RankMixedLowTwo
public import QS.Proofs.RankMixedLowThree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! **`RankMixed.Row31Reduced`** (degree three of `BinormalMixedRigidity`).

`R₃₁` (`RankMixedCubic.rep_eR31`, the two curl coefficients of `before 3` for `b = 0`) is
compared with `Data.r31` at each point of the open set, modulo the prescription `Df₂ = fd₂`
(from `R₂₀ = 0` and the proved `row20_identity_proof`, pivot `2w`) and its derivatives, which
hold as identities of `smooth J` (`gF_eq_iter`). The shared expansion comes from
`gen/rank_mixed_disk.py`. -/

@[expose] public section

namespace QS.RankMixed

open QS.Pressure QS.RankOne QS.PressureRowModel QS.RankDisk QS.RankRows

noncomputable section

set_option linter.unusedSimpArgs false

variable {d : RankOne.Data} {J : Set ℝ}

theorem δ_alg (hJ : IsOpen J) (r : ℝ) : δ hJ (algebraMap ℝ (smooth J) r) = 0 := δ_cst hJ r

/-- Elements of `smooth J` with the same values are equal. -/
theorem smooth_ext {a b : smooth J} (h : ∀ l : J, ev l a = ev l b) : a = b :=
  Subtype.ext (funext h)

theorem rep_gx (hreg : d.RegularOn J) (n : ℕ) : RankDisk.Rep (gx d hreg.isOpen n) (deriv^[n] d.L₀) := by
  induction n with
  | zero => exact fun p => ev_gx0 hreg p
  | succ n ih =>
    intro p
    rw [← δ_gx, Function.iterate_succ_apply']
    exact RankDisk.Rep.deriv hreg.isOpen ih p

theorem rep_gy (hreg : d.RegularOn J) (n : ℕ) : RankDisk.Rep (gy d hreg.isOpen n) (deriv^[n] (y d)) := by
  induction n with
  | zero => exact fun p => ev_gy0 hreg p
  | succ n ih =>
    intro p
    rw [← δ_gy, Function.iterate_succ_apply']
    exact RankDisk.Rep.deriv hreg.isOpen ih p

theorem xj_ev (hreg : d.RegularOn J) (p : J) (n : ℕ) : xj d p n = ev p (gx d hreg.isOpen n) :=
  (rep_gx hreg n p).symm

theorem yj_ev (hreg : d.RegularOn J) (p : J) (n : ℕ) : yj d p n = ev p (gy d hreg.isOpen n) :=
  (rep_gy hreg n p).symm

/-- `fd₂` in the generators. -/
def efd2 (d : RankOne.Data) (hJ : IsOpen J) : smooth J :=
  Data.fd2 d.c (gw d J) (gv d J) (-gs d J) (gF d hJ 0) (gx d hJ) (gy d hJ)

theorem rep_efd2 (hreg : d.RegularOn J) (hb : d.c.b = 0) :
    RankDisk.Rep (efd2 d hreg.isOpen)
      (fun l => Data.fd2 d.c (w d l) (w d l)⁻¹ (m d l) (d.f 2 l) (xj d l) (yj d l)) := fun p => by
  have hx : (fun i => ev p (gx d hreg.isOpen i)) = xj d p := funext fun i => (xj_ev hreg p i).symm
  have hy : (fun i => ev p (gy d hreg.isOpen i)) = yj d p := funext fun i => (yj_ev hreg p i).symm
  rw [efd2, Data.fd2_map, hx, hy, map_neg, ev_gw hreg p, ev_gv hreg p, ev_gs hreg p, ev_gF0 hreg hb p]
  rfl

/-- Under `R₂₀ = 0` on the open set, `Df₂ = fd₂` there, so `δⁿ f₂ = δⁿ⁻¹ fd₂` in `smooth J`. -/
theorem gF_eq_iter (hreg : d.RegularOn J) (hric : d.RiccatiOn J) (hb : d.c.b = 0) (hL : d.c.InL)
    (he : d.c.e ≠ 0) (h20 : ∀ l ∈ J, d.row 2 0 l = 0) (n : ℕ) :
    gF d hreg.isOpen (n + 1) = (δ hreg.isOpen)^[n] (efd2 d hreg.isOpen) := by
  have h1 : gF d hreg.isOpen 1 = efd2 d hreg.isOpen := by
    refine smooth_ext fun p => ?_
    rw [ev_gF1 hreg hb p, rep_efd2 hreg hb p]
    have e := row20_identity_proof d J hL he hreg hric p p.2
    rw [h20 p p.2] at e
    have hw : w d p ≠ 0 := K_ne hreg p
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h (mul_ne_zero two_ne_zero hw)
    · exact sub_eq_zero.mp h
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [← δ_gF, ih, Function.iterate_succ_apply']

-- Insert the prescribed derivative and its first derivative throughout the free cubic row.
set_option maxHeartbeats 6000000 in
/-- `R₃₁ = r₃₁` at each point of the open set where `R₂₀ = 0`. -/
theorem row31_point (hL : d.c.InL) (he : d.c.e ≠ 0) (hreg : d.RegularOn J) (hric : d.RiccatiOn J)
    (h20 : ∀ l ∈ J, d.row 2 0 l = 0) (p : J) :
    d.row 3 1 p = Data.r31 d.c (w d p) (w d p)⁻¹ (m d p) (d.f 2 p) (xj d p) (yj d p) := by
  have hL' := hL
  obtain ⟨hh, hb, hj, _, hd⟩ := hL'
  have hd3 := hd he
  have hK := K_ne hreg p
  have hFrame : LFrame d J := ⟨hreg, hric, hL, hd3⟩
  rw [← rep_eR31 hFrame p]
  simp only [eR31, gF_eq_iter hreg hric hb hL he h20 0, gF_eq_iter hreg hric hb hL he h20 1,
    Function.iterate_succ_apply', Function.iterate_zero_apply, efd2, Data.fd2, Data.r31, w, m,
    xj_ev hreg p, yj_ev hreg p, map_zero, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, δ_cst, δ_gw hreg, δ_gv hreg,
    δ_gs₀ hreg hric hb, δ_gx, δ_gy, δ_gF, ev_cst, ev_gw hreg p, ev_gv hreg p, ev_gx0 hreg p,
    ev_gs hreg p, ev_gF0 hreg hb p, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, Nat.reduceAdd,
    pow_one, pow_zero, one_mul, mul_one, zero_add, mul_zero, zero_mul, add_zero, sub_zero, neg_zero,
    δ_ofNat, Derivation.map_one_eq_zero, δ_alg, AlgHom.commutes, map_one, Algebra.algebraMap_self_apply, hh]
  field_simp
  ring

theorem row31_reduced_proof : Row31Reduced := by
  intro d J hL he hreg hric h20 l hl
  exact row31_point hL he hreg hric h20 ⟨l, hl⟩

end

end QS.RankMixed
