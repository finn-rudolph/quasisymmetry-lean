module

public import QS.Lib.ParticularAlgCurve
public import QS.Proofs.TransverseAlgForced
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The graded fast branch in the Laurent series conventions of QS.ParticularAlg.Fast. The
logarithm acts on the coefficient field via L. No fractional powers occur in the grading. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F]

structure Frame (F : Type) [Field F] [Algebra ℂ F] where
  L : Derivation ℂ F F
  x : F⸨X⸩
  v : F⸨X⸩
  u : F⸨X⸩
  regular : QS.ParticularAlg.Fast.Regular x ∧ QS.ParticularAlg.Fast.Regular v ∧
    QS.ParticularAlg.Fast.Regular u
  center : x.coeff 0 = 0 ∧ v.coeff 0 = 1 ∧ u.coeff 0 = 0
  first : L (x.coeff 1) = 0 ∧ L (v.coeff 1) = 0 ∧ L (u.coeff 1) = 0
  nil : ∀ i, Ends L (x.coeff i) ∧ Ends L (v.coeff i) ∧ Ends L (u.coeff i)

def Frame.state (w : Frame F) (c : Profile) : Jet F⸨X⸩ where
  c := c
  D := fun a => -single (-1:ℤ) 1 * w.v * delta w.L a
  K := -4 * single (-2:ℤ) 1
  r := -single (2:ℤ) 1 / 4
  X := single (-1:ℤ) 1 * w.x
  p := single (-1:ℤ) 1 * (w.x + w.v)
  T := single (-1:ℤ) 1 * w.u

def profile (c : Profile) := 2 - c.e

def defect (c : Profile) := (4-9*profile c-8*c.higher 2 2)/8

/-- The exact finite equations in the graded ring. The geometry need
only transfer these four rows and Riccati. -/
structure Rows [Algebra ℝ F] [CharZero F⸨X⸩] (w : Frame F) (c : Profile) : Prop where
  gauge : c.InV
  tilt : let z := w.state c
         z.D z.X = z.X^2 + 2*z.r*z.T - z.r^2
  Q : (w.state c).Q = 0
  C : (w.state c).C = 0
  M : (w.state c).M = 0
  N : (w.state c).N = 0

variable [Algebra ℝ F] [IsScalarTower ℝ ℂ F] [CharZero F⸨X⸩] {w : Frame F} {c : Profile}

/-- Necessary comparisons from N₁, N₂ and the logarithmic part of N₃. -/
structure First (w : Frame F) (c : Profile) : Prop where
  v : w.v.coeff 1 = 0
  q : algebraMap ℝ F (profile c) * (w.x.coeff 1)^2 = 0
  r : (algebraMap ℝ F (profile c) + 4) * (w.x.coeff 1)^3 = 0

/-- After A=0, use M₃, N₄−16M₅/15, the two differentiated
comparisons M₅ and J₇, and L₆. -/
structure Second (w : Frame F) (c : Profile) : Prop where
  flat : c.higher 4 0 = 0
  n : algebraMap ℝ F (defect c) *
      (algebraMap ℝ F (9*c.I - 3*c.P) + w.u.coeff 1) = 0
  m : algebraMap ℝ F (defect c) *
      (algebraMap ℝ F (3*c.I - c.P) + w.u.coeff 1) = 0
  j : defect c * (34*profile c + 16*c.higher 2 2 + 16) = 0
  l : defect c ≠ 0 → c.P = 3*c.I → w.u.coeff 1 = 0 →
    34*profile c + 16*c.higher 2 2 + 16 = 0 →
    512*(profile c)^2 + 1415*profile c + 1008 = 0
  l' : defect c = 0 → profile c * (8*profile c + 7) = 0

theorem First.zero (h : First w c) : w.x.coeff 1 = 0 := by
  letI := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  by_contra hn
  have q := (mul_eq_zero.mp h.q).resolve_right (pow_ne_zero _ hn)
  have r := (mul_eq_zero.mp h.r).resolve_right (pow_ne_zero _ hn)
  rw [q,zero_add] at r
  exact (by norm_num : (4:F) ≠ 0) r

theorem Second.restrict (h : Second w c) :
    defect c = 0 ∧ (profile c = 0 ∨ profile c = -7/8) := by
  have hh : defect c = 0 := by
    by_contra hn
    have hm := (map_ne_zero (algebraMap ℝ F)).mpr hn
    have q := (mul_eq_zero.mp h.n).resolve_left hm
    have r := (mul_eq_zero.mp h.m).resolve_left hm
    have e := (algebraMap ℝ F).injective (add_right_cancel (q.trans r.symm))
    have ep : c.P = 3*c.I := by linarith
    have et : w.u.coeff 1 = 0 := by
      rw [ep,sub_self,map_zero,zero_add] at r
      exact r
    have b := h.l hn ep et ((mul_eq_zero.mp h.j).resolve_left hn)
    nlinarith [sq_nonneg (1024*profile c + 1415)]
  refine ⟨hh,?_⟩
  rcases mul_eq_zero.mp (h.l' hh) with q|q
  · exact Or.inl q
  · exact Or.inr (by linarith)

end

end QS.RankTransverse.V.Fast
