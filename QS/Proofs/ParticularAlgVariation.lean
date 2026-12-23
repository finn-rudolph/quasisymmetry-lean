module

public import QS.Proofs.ParticularAlgShift
public import QS.Lib.ParticularAlgFastTop
import Mathlib.Tactic.Ring

/-! The two components of a differentiated jet and the shifts in the leading forms. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open Cert RowLift Symbols TrivSqZeroExt

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {K : IntermediateField ℂ F}
  {d : PressureData} {s : ℝ} {w : Frame d s F} {r : ℤ}

def variation (w : Frame d s F) (r : ℤ) (i : ℕ) : DualNumber F :=
  let j := jetD w.L r (w.V.coeff r)
  let p := pair 1 (w.X.coeff r + w.V.coeff r)
  let t := pair 0 (w.U.coeff r)
  match i with
  | 0 => pair (algebraMap ℂ F w.κ) 0
  | 1 => 0
  | 2 => pair (algebraMap ℂ F (d.profiles.n : ℂ)) 0
  | 4 => pair 0 (w.X.coeff r)
  | 5 => p
  | 6 => j 1 p
  | 7 => j 2 (j 1 p)
  | 8 => j 3 (j 2 (j 1 p))
  | 12 => t
  | 13 => j 1 t
  | 14 => j 2 (j 1 t)
  | 15 => j 3 (j 2 (j 1 t))
  | i => pair (algebraMap ℂ F (constants d s i)) 0

theorem jet_fst (L : Derivation ℂ F F) (r : ℤ) (v : F) (n : ℕ) (a : DualNumber F) :
    (jetD L r v n a).fst = (n:F)*a.fst := by
  rw [jetD, fst_mul, fst_pair, factor, fst_pair, one_mul]

theorem jet_snd (L : Derivation ℂ F F) (r : ℤ) (v : F) (n : ℕ) (a : DualNumber F) :
    (jetD L r v n a).snd = -shift L (r-n) a.snd + v*((n:F)*a.fst) := by
  rw [jetD, DualNumber.snd_mul, fst_pair, snd_pair, factor, fst_pair, snd_pair, one_mul]

private theorem q_shift (L : Derivation ℂ F F) (r : ℤ) (x v : F) :
    let p := pair 1 (x+v)
    let j := jetD L r v
    16*x - 16*p.snd - 8*(j 1 p).snd + 8*(j 2 (j 1 p)).snd =
      8*(shift L (r-1) (shift L (r-1) x) + shift L (r-1) (shift L (r-2) v)) := by
  simp only [jet_fst, jet_snd, snd_pair, fst_pair, shift, map_add, map_neg, L.leibniz,
    L.map_intCast, L.map_natCast, smul_eq_mul, mul_zero, add_zero]
  simp only [L.map_one_eq_zero, Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  ring

private theorem c_shift (L : Derivation ℂ F F) (r : ℤ) (u v : F) :
    let t := pair 0 u
    let j := jetD L r v
    (-48)*(j 1 t).snd - 48*(j 2 (j 1 t)).snd - 24*(j 3 (j 2 (j 1 t))).snd =
      24*(shift L (r-1) (shift L (r-3) (shift L (r-4) u))) := by
  simp only [jet_fst, jet_snd, snd_pair, fst_pair, shift, map_add, map_neg, L.leibniz,
    L.map_intCast, smul_eq_mul, mul_zero, add_zero]
  simp only [Int.cast_sub, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
  ring

end

end QS.ParticularAlg.Fast
