module

public import QS.Proofs.AlgSignedLimitSlots
public import QS.Proofs.AlgSignedLimitPoly
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Checked evaluation of the complete leading rows. The first chart
uses the full top form, the second its top derivative count alone. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open Signed Cert RowLift Weight Symbols Form

def cornerC : Form := (add (add
  (scale (-60) (mul (mul (v 4) (v 4)) (mul (v 5) (mul (v 5) (v 16)))))
  (scale (-60) (mul (mul (v 4) (v 5)) (mul (v 5) (v 17))))) (add
  (scale (-24) (mul (v 5) (mul (v 5) (v 18)))) (add
  (scale (-24) (mul (v 5) (mul (v 6) (v 17))))
  (scale (24) (mul (v 5) (mul (v 7) (v 16)))))))

theorem c_low : fits count 3 BandC.lower = true := by decide +kernel
theorem c_reg : fits count 3 BandC.regrouped.poly = true := by decide +kernel
theorem c_check : cornerC.checks (top count 3 (top band 5 BandC.regrouped.poly)) = true := by
  decide +kernel

variable {R : Type} [Field R] [Algebra ℂ R]

def prof (R : Type) [Field R] [Algebra ℂ R] (c : ℕ → ℂ) :=
  2 - 4*algebraMap ℂ R (c 25) + 2*algebraMap ℂ R (c 27) - algebraMap ℂ R (c 37)

def twist (c : ℕ → ℂ) (t : R) := (algebraMap ℂ R (c 35))^2+3*t*algebraMap ℂ R (c 26)

variable (c : ℕ → ℂ) (K N b t G : R) (P S : ℕ → R) (hk : K ≠ 0) (ht : t^2 = -1)
  (h₀ : c 19 = 0)

include hk ht

-- Expanding the thirty terms of the top angular form and clearing K².
set_option maxHeartbeats 1200000 in
theorem normal_c :
    let u := slot c K N b t G P S
    value u BandC.face + u 4 * value u BandC.rest =
      6*t*K^2*C 1 b (P 1) (P 2) (P 3) (S 1) (S 2) (S 3) (G/K^2)
        (prof R c) (twist c t/K^2) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  simp only [BandC.face,BandC.rest,value,scale,slot,raw,C,pc,sc,prof,twist]
  field_simp
  ring_nf
  rw [ht]
  ring

include h₀ in
-- The full 71-term magnetic form has two layers of products of the slots.
set_option maxHeartbeats 3000000 in
theorem normal_m :
    let u := slot c K N b t G P S
    value u BandM.face + u 4 * value u BandM.rest =
      2*M 1 b (P 1) (P 2) (P 3) (S 1) (S 2) (S 3) (G/K^2)
        (prof R c) (twist c t/K^2) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  simp only [BandM.face,BandM.rest,value,scale,slot,raw,M,pm,sm,prof,twist,h₀,map_zero,mul_zero]
  field_simp
  ring_nf
  rw [ht]
  ring

omit ht in
theorem huge_c :
    value (slot c K N b t G P S) cornerC =
      6*t*K^2*C 0 b (P 1) (P 2) (P 3) (S 1) (S 2) (S 3) (G/K^2)
        (prof R c) (twist c t/K^2) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  simp only [cornerC,value,scale,slot,raw,C,pc,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  field_simp
  ring

theorem huge_m :
    value (slot c K N b t G P S) BandM.corner =
      2*M 0 b (P 1) (P 2) (P 3) (S 1) (S 2) (S 3) (G/K^2)
        (prof R c) (twist c t/K^2) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  simp only [BandM.corner,value,scale,slot,raw,M,pm,zero_mul,mul_zero]
  field_simp
  ring_nf
  rw [ht]
  ring


end

end QS.ParticularAlg.ConicEnd
