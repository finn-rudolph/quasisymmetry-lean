module

public import QS.Proofs.TransversePolarJets
public import QS.Data.TransverseInvCorrections
public import QS.Lib.LargeTiltRowsCode
import Mathlib.Tactic.Ring

/-! Read the corrected Q, DQ, C and M of `TransverseKernelRigidity` in polar coordinates.
Leave Dα, D²β and D²α free until the successive solves. Lean infers each
packed polynomial from its evaluation proof against the actual row. -/

@[expose] public section

namespace QS.RankTransverse.V.TiltRows

open ActiveClock ActiveClock.Packed Fast.Projective LargeTilt.Rows

noncomputable section

def inp {F : Type} [Field F] [Algebra ℝ F] (z : Jet F) : ℕ → F
  | 0 => z.K
  | 1 => z.r
  | 2 | 3 => 1
  | 4 => z.X
  | 5 => z.p
  | 12 => z.T
  | 25 => algebraMap ℝ F z.c.e
  | 26 => algebraMap ℝ F z.c.j
  | 28 => algebraMap ℝ F (z.c.higher 2 2)
  | 29 => algebraMap ℝ F (z.c.higher 1 3)
  | 30 => algebraMap ℝ F (z.c.higher 0 4)
  | 31 => algebraMap ℝ F (z.c.higher 4 0)
  | 32 => algebraMap ℝ F z.c.A₁
  | 33 => algebraMap ℝ F z.c.P₁
  | 35 => algebraMap ℝ F z.c.I
  | 37 => algebraMap ℝ F z.c.P
  | 40 => radial z
  | 41 => angular z
  | 42 => second z
  | 43 => (24*z.G)⁻¹
  | 44 => z.D (radial z)
  | 45 => z.D (second z)
  | 46 => z.D (z.D (radial z))
  | _ => 0

set_option maxRecDepth 8192

-- Normalize the corrected Q row with its polar jets and infer the packed expression.
set_option maxHeartbeats 16000000 in
def rowQ : {p : Packed // ∀ {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F},
    Correct z → Gives (inp z) p (3*z.Q)} := by
  apply Subtype.mk
  intro F _ _ _ z h
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  rw [Jet.Q,hp₂,ht₂,hp,ht,radial₂,angular₂]
  ring_nf
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply power | apply Gives.neg | apply nat
    | exact var (inp z) 5 | exact var (inp z) 12 | exact var (inp z) 4 | exact var (inp z) 1
    | exact var (inp z) 40 | exact var (inp z) 41 | exact var (inp z) 44 | exact var (inp z) 35
    | exact var (inp z) 0 | exact var (inp z) 25 | exact var (inp z) 26 | exact var (inp z) 37

-- Normalize the corrected Qd row with its polar jets and infer the packed expression.
set_option maxHeartbeats 16000000 in
def rowQd : {p : Packed // ∀ {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F},
    Correct z → Gives (inp z) p (3*z.Qd)} := by
  apply Subtype.mk
  intro F _ _ _ z h
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.Qd]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht,radial₂,angular₂,radial₃,angular₃]
  ring_nf
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply power | apply Gives.neg | apply nat
    | exact var (inp z) 5 | exact var (inp z) 12 | exact var (inp z) 4 | exact var (inp z) 1
    | exact var (inp z) 40 | exact var (inp z) 41 | exact var (inp z) 44 | exact var (inp z) 35
    | exact var (inp z) 0 | exact var (inp z) 25 | exact var (inp z) 26
    | exact var (inp z) 42 | exact var (inp z) 46

-- Normalize the corrected C row with its polar jets and infer the packed expression.
set_option maxHeartbeats 16000000 in
def rowC : {p : Packed // ∀ {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F},
    Correct z → Gives (inp z) p (24*z.C)} := by
  apply Subtype.mk
  intro F _ _ _ z h
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.C]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht,radial₂,angular₂,radial₃,angular₃]
  ring_nf
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply power | apply Gives.neg | apply nat
    | exact var (inp z) 5 | exact var (inp z) 12 | exact var (inp z) 4 | exact var (inp z) 1
    | exact var (inp z) 40 | exact var (inp z) 41 | exact var (inp z) 44 | exact var (inp z) 35
    | exact var (inp z) 0 | exact var (inp z) 25 | exact var (inp z) 26 | exact var (inp z) 37
    | exact var (inp z) 42 | exact var (inp z) 45
    | exact var (inp z) 28 | exact var (inp z) 29 | exact var (inp z) 30
    | exact var (inp z) 32 | exact var (inp z) 33

-- Normalize the corrected M row with its polar jets and infer the packed expression.
set_option maxHeartbeats 48000000 in
def rowM : {p : Packed // ∀ {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F},
    Correct z → Gives (inp z) p (12*z.M)} := by
  apply Subtype.mk
  intro F _ _ _ z h
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  simp only [Jet.M]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht,radial₂,angular₂,radial₃,angular₃]
  ring_nf
  repeat' first
    | apply Gives.add | apply sub | apply Gives.mul | apply power | apply nat
    | exact var (inp z) 5 | exact var (inp z) 12 | exact var (inp z) 4 | exact var (inp z) 1
    | exact var (inp z) 40 | exact var (inp z) 41 | exact var (inp z) 44 | exact var (inp z) 35
    | exact var (inp z) 0 | exact var (inp z) 25 | exact var (inp z) 26 | exact var (inp z) 37
    | exact var (inp z) 42 | exact var (inp z) 45 | exact var (inp z) 46
    | exact var (inp z) 28 | exact var (inp z) 29 | exact var (inp z) 30 | exact var (inp z) 31
    | exact var (inp z) 32 | exact var (inp z) 33

end
end QS.RankTransverse.V.TiltRows
