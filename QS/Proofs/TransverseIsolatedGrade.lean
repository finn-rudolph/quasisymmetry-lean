module

public import QS.Lib.AlgIsolatedOrbit
public import QS.Proofs.TransversePolarRadial
public import QS.Proofs.TransversePolarC
import Mathlib.Tactic.Ring

/-! Grading at isolated spin. Keep two degrees on a polynomial in the actual jet. Ordinary degree
pays a power of c = 1/T for each missing factor. The second degree counts additional small
factors. This allows inspection of C and M without computing all of their corrections of
next-to-highest ordinary degree. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective.Isolated

open QS.MomentField QS.Spin

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

structure Setup (z : Jet F) extends Correct z where
  o : F → ℚ
  v : Over o
  ord : o z.r = 0
  ne : z.T ≠ 0

namespace Setup

variable (h : Setup z)

def path : Orbit F where
  o := h.o
  v := h.v
  D := z.D
  d := h.der
  X := z.X
  p := z.p
  T := z.T
  A := radial z
  B := angular z
  N := z.r
  hT := h.ne
  hN := right_ne_zero_of_mul_eq_one h.unit
  no := h.ord
  dN := by rw [h.dr]; ring
  dp := by rw [(component_rates h.toFlow h.spin).1]; ring
  dT := by rw [(component_rates h.toFlow h.spin).2]; ring

theorem ct : h.path.c*z.T = 1 := h.path.ct

theorem inv : z.G⁻¹ = h.path.c^2*(1+h.path.chart.u^2)⁻¹ := h.path.invG

theorem k : Form h.path.chart 0 z.K := by
  rw [show z.K = z.r⁻¹ from eq_inv_of_mul_eq_one_left h.unit]
  exact h.path.invN

def Grade (n m : ℕ) (f : F) := Form h.path.chart m (h.path.c^n*f)

variable {h} {n m k l i : ℕ} {f g : F}

namespace Grade

theorem mul (hf : h.Grade n m f) (hg₂ : h.Grade k l g) : h.Grade (n+k) (m+l) (f*g) := by
  rw [Grade,pow_add,mul_mul_mul_comm]; exact Form.mul hf hg₂

theorem add (hf : h.Grade n m f) (hg₂ : h.Grade n m g) : h.Grade n m (f+g) := by
  rw [Grade,mul_add]; exact Form.add hf hg₂

theorem sub (hf : h.Grade n m f) (hg₂ : h.Grade n m g) : h.Grade n m (f-g) := by
  rw [Grade,mul_sub]; exact Form.sub hf hg₂

theorem minus (hf : h.Grade n m f) : h.Grade n m (-f) := by
  rw [Grade,mul_neg]; exact Form.neg hf

theorem frac (hf : h.Grade n m f) (d : ℕ) [d.AtLeastTwo] :
    h.Grade n m (f / OfNat.ofNat d) := by
  rw [Grade,← mul_div_assoc]; exact Form.div hf d

theorem pow (hf : h.Grade n m f) (d : ℕ) : h.Grade (n*d) (m*d) (f^d) := by
  rw [Grade,pow_mul,← mul_pow]; exact Form.pow hf d

theorem raise (q : Weight h.path.chart i) (hf : h.Grade n m f)
    (u : n ≤ k) (v : l ≤ (k-n)*i+m) : h.Grade k l f := by
  have hc := (h.path.cis q.z).pow (k-n)
  rw [Nat.mul_comm] at hc
  have hg := hc.mul hf
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel u] at hg
  exact hg.mono v

theorem const (hf : Form h.path.chart 0 f) : h.Grade 0 0 f := by
  rwa [Grade,pow_zero,one_mul]

theorem num (d : ℕ) [d.AtLeastTwo] : h.Grade 0 0 (OfNat.ofNat d) := const (.num d)
theorem real (d : ℝ) : h.Grade 0 0 (algebraMap ℝ F d) := const (.real d)
theorem one : h.Grade 0 0 1 := const .one
theorem r : h.Grade 0 0 z.r := const h.path.n
theorem K : h.Grade 0 0 z.K := const h.k
theorem x : h.Grade 1 1 z.X := by rw [Grade,pow_one]; exact .x
theorem p : h.Grade 1 1 z.p := by rw [Grade,pow_one]; exact .u
theorem t : h.Grade 1 0 z.T := by rw [Grade,pow_one,h.ct]; exact .one
theorem a : h.Grade 1 1 (radial z) := by rw [Grade,pow_one]; exact .a
theorem b (q : Weight h.path.chart i) : h.Grade 1 i (angular z) := by
  rw [Grade,pow_one]; exact q.b
theorem s (q : Weight h.path.chart i) : h.Grade 2 i (second z) := q.s

end Grade

theorem regular (h : Setup z) (u : Term z n f) : h.Grade n 0 f := by
  induction u with
  | x => exact Form.mono (Grade.x (h := h)) (by decide)
  | p => exact Form.mono (Grade.p (h := h)) (by decide)
  | t => exact .t
  | a => exact Form.mono (Grade.a (h := h)) (by decide)
  | b => rw [Grade,pow_one]; exact Form.b.mono (by decide)
  | s => exact Form.s.mono (by decide)
  | k => exact .K
  | r => exact .r
  | m =>
    apply Grade.const
    rw [h.inv]
    exact (((h.path.cis .z).pow 2).mul .guard).mono (by decide)
  | real c => exact .real c
  | add _ _ hf hg => exact hf.add hg
  | sub _ _ hf hg => exact hf.sub hg
  | mul _ _ hf hg => exact hf.mul hg
  | up _ hf =>
    rw [Grade,pow_succ',mul_assoc]
    exact ((h.path.cis .z).mul hf).mono (by decide)

theorem low (q : Weight h.path.chart i) (a : Lower z n f) : h.Grade (n+1) i f := by
  obtain ⟨u,v,hu,hv,rfl⟩ := a
  apply Grade.add
  · exact Grade.raise q (h.regular hu) (by omega) (by simp)
  have hc := h.path.cis q.z
  rw [Grade,h.inv,mul_left_comm]
  exact ((((hc.pow 2).mul .guard).mul (h.regular hv))).mono (by omega)

variable (q : Weight h.path.chart i)
include q

theorem da : h.Grade 2 i (z.D (radial z)) := by
  have hi := q.hi
  have ha : h.Grade 2 i (principalA z.X z.p (radial z)) := by
    unfold principalA
    repeat' first | apply Grade.add | apply Grade.sub
    all_goals apply Grade.raise q
    all_goals
      repeat' first
      | exact Grade.x | exact Grade.p | exact Grade.a
      | apply Grade.mul | apply Grade.pow | apply Grade.num | decide | omega
  have he := (low q (radialLow h.toCorrect)).add ha
  rw [sub_add_cancel,Grade,mul_left_comm] at he
  exact Form.unscale 2 he

theorem dda : h.Grade 3 i (z.D (z.D (radial z))) := by
  have hi := q.hi
  have ha : h.Grade 3 i (principalDA z.X z.p z.T (radial z) (angular z)) := by
    unfold principalDA principalA
    ring_nf
    repeat' first | apply Grade.add | apply Grade.sub
    all_goals apply Grade.raise q
    all_goals
      repeat' first
      | exact Grade.x | exact Grade.p | exact Grade.a | exact Grade.t | exact Grade.b q
      | apply Grade.mul | apply Grade.pow | apply Grade.frac
      | apply Grade.num | decide | omega
  have he := (low q (accelerationLow h.toCorrect)).add ha
  rw [accelerationError,sub_add_cancel,Grade,mul_left_comm] at he
  exact Form.unscale 2 he

theorem ddb : h.Grade 3 i (z.D (second z)) := by
  have hi := q.hi
  have ha : h.Grade 3 i (rate z.X z.p z.T (radial z) (angular z) (second z)) := by
    unfold rate
    repeat' first | apply Grade.add | apply Grade.sub
    all_goals apply Grade.raise q
    all_goals
      repeat' first
      | exact Grade.x | exact Grade.p | exact Grade.a | exact Grade.t | exact Grade.b q | exact Grade.s q
      | apply Grade.mul | apply Grade.pow | apply Grade.minus | apply Grade.num | decide | omega
  have he := (low q (angularLow h.toCorrect)).add ha
  rw [angularError,sub_add_cancel,Grade,mul_left_comm] at he
  exact Form.unscale 2 he

end Setup
end
end QS.RankTransverse.V.Fast.Projective.Isolated
