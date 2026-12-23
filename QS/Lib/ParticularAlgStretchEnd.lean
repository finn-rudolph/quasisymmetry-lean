module

public import QS.Lib.ParticularAlgStretchJets
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}

namespace Stretch


variable (w : Deep V k x p T j) (r : Forced k n x p T i b pp 3 f H)
  (hi : i^2=H) (hb : b=0)


open Cert Symbols Rows

include w r hi hb in
theorem finish {c : ℕ → ℂ} (he : eval (initial c k n x p T) Mrow = 0) : False := by
  obtain ⟨z,hz,h1,h4,h5,h6,h7,h8⟩ := actual w r hi hb c
  let u : ℕ → Germ
    | 9 => Tilt.norm p T
    | 16 | 17 | 18 => 0
    | m => z m
  have hu (m : ℕ) : Pair V p⁻¹ (p*x⁻¹) (band m) (count m)
      (grouped (initial c k n x p T) m) (u m) := by
    match m with
    | 0 => exact hz 0
    | 1 => exact hz 1
    | 2 => exact hz 2
    | 3 => exact hz 3
    | 4 => exact hz 4
    | 5 => exact hz 5
    | 6 => exact hz 6
    | 7 => exact hz 7
    | 8 => exact hz 8
    | 9 => exact Pair.plain (by
      change Near V.valuation (p*p+T*T) (Tilt.norm p T)
      rw [← pow_two,← pow_two]
      exact w.pole.base r.hG)
    | 10 => exact hz 10
    | 11 => exact hz 11
    | 12 => exact hz 12
    | 13 => exact hz 13
    | 14 => exact hz 14
    | 15 => exact hz 15
    | 16 => exact markZero w (m := 1) (a := spin p T) (a' := 0) (by rw [pow_one];exact spinL w r hi hb)
    | 17 => exact markZero w (spin₂ w r hi hb)
    | 18 => exact markZero w (spin₃ w r hi hb (radial w r hi hb).2.1)
    | m+19 => exact hz (m+19)
  have h := BandM.zero w.pole w.toCone.c.near w.small hz hu he
  rw [BandM.formula (w := u) (k := k) (p := p) (T := T) (Y := Y k p T)
    h1 h4 h5 h6 h7 h8 rfl rfl rfl rfl] at h
  have hy := ymem r
  have hk := inv_mem (self_mem k)
  have hq := pow_mem hy 2
  exact impossible r (w.pole.eq (mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 12)
    (pow_mem hk 2)) r.hG) hq) (add_mem (add_mem (one_mem _) (mul_mem (ofNat_mem _ 14) hy))
      (mul_mem (ofNat_mem _ 16) hq))) (zero_mem _) h)

theorem no_faster (r : Forced k n x p T i b pp d f H)
    (v : Pole k x V) (hl : 1 < V.valuation p) (ha : IsAlgebraic (extended k x) p)
    {c : ℕ → ℂ} (he : eval (initial c k n x p T) Mrow = 0) :
    V.valuation x ≤ V.valuation p := by
  by_contra! hx
  have hu : Near V.valuation (p*x⁻¹) 0 := by
    apply Near.zero
    rw [map_mul,map_inv₀,← div_eq_mul_inv]
    exact (div_lt_one₀ (zero_lt_one.trans v.large)).mpr hx
  obtain ⟨j,hj,ht⟩ := sign_at_pole v hl r.hG
  have w : Deep V k x p T j := ⟨⟨v,hj,hl,ht,hu,Or.inr (Or.inr rfl)⟩⟩
  obtain ⟨hd,hi,hb⟩ := w.toCone.third r ha rfl
  subst d
  exact finish w r hi hb he

end Stretch

end

end QS.ParticularAlg.Signed
