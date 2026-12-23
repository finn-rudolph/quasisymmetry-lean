module

public import QS.Proofs.TransverseAlgTerms
import Mathlib.Tactic.Ring

/-! Common polar calculation for the corrected C and M rows. We keep both third derivatives free
until the two highest weights in each row have been collected. In particular no derivative of
a residue is used.

For each remainder, `ring_nf` collects the polynomial and `Term.mono`
lets Lean infer the weight of each surviving monomial from its factors.
The weight rules include Dα via Q. There is no rule for D²α or Ds,
so both must cancel from the remainder. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] {z : Jet F}
variable {n m : ℕ} {f g : F}

theorem Term.one : Term z 0 1 := by
  simpa only [map_one] using (Term.real (z := z) 1)

theorem Term.pow (h : Term z n f) (i : ℕ) : Term z (n*i) (f^i) := by
  induction i with
  | zero => rw [pow_zero,mul_zero]; exact .one
  | succ i ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem Term.mono (h : Term z n f) (l : n ≤ m) : Term z m f := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.up

theorem Lower.add (hf : Lower z n f) (hg : Lower z n g) : Lower z n (f+g) := by
  obtain ⟨u,w,hu,hw,rfl⟩ := hf
  obtain ⟨v,y,hv,hy,rfl⟩ := hg
  exact ⟨_,_,hu.add hv,hw.add hy,by ring⟩

theorem Lower.mul (hf : Lower z n f) (hg : Term z m g) : Lower z (n+m) (f*g) := by
  obtain ⟨u,w,hu,hw,rfl⟩ := hf
  have hwg := hw.mul hg
  rw [Nat.add_right_comm n 1 m] at hwg
  exact ⟨_,_,hu.mul hg,hwg,by ring⟩

variable [CharZero F]

theorem Term.lower (hf : Term z n f) : Lower z n f :=
  ⟨_,_,hf,Term.zero _,by ring⟩

/-- Subtract the two highest weights in one step. The remainder can have
weight n+1 since it will be divided by G. The correction inside the
parentheses only needs to be lower at weight n+1. -/
theorem Lower.of_row {row : F} (ng : z.G ≠ 0) (eq : row = 0)
    (tail : Term z (n+1) (row - z.G * (f - g))) (hg : Lower z n g) :
    Lower z n f := by
  have low : Lower z n (f - g) := by
    refine ⟨0,_,Term.zero _,tail.minus,?_⟩
    rw [eq,zero_sub,neg_neg,zero_add,← mul_assoc,inv_mul_cancel₀ ng,one_mul]
  simpa only [sub_add_cancel] using low.add hg

/-- Errors in the doubled equations of the principal field. -/
def radialError (z : Jet F) :=
  2*z.D (radial z) - principalA z.X z.p (radial z)

def angularError (z : Jet F) :=
  2*z.D (second z) - rate z.X z.p z.T (radial z) (angular z) (second z)

/-- The principal derivative of the doubled radial rate uses
DX = X², the exact Dp and the principal part of Dα. -/
def principalDA (x p t a b : F) :=
  x^2*(p+a) + (p*a-t*b)*(x+4*a) + principalA x p a / 2 * (x+4*p-8*a)

def accelerationError (z : Jet F) :=
  2*z.D (z.D (radial z)) - principalDA z.X z.p z.T (radial z) (angular z)

theorem radialTerm (h : Correct z) : Term z 2 (z.D (radial z)) := by
  have ht : Term z 2 (principalA z.X z.p (radial z)) :=
    (((Term.x.mul .p).add (.mul .x .a)).add (((Term.num 4).mul .p).mul .a)).sub
      ((Term.num 4).mul Term.a.sq)
  apply Term.half
  simpa only [sub_add_cancel] using (radialLow h).term.add ht

/-- Radial and angular multipliers of the second and third component jets. -/
def radial₂ (z : Jet F) := z.D (radial z) + radial z ^ 2 - angular z ^ 2

def angular₂ (z : Jet F) := second z + 2*radial z*angular z

def radial₃ (z : Jet F) :=
  let a := radial z
  let b := angular z
  z.D (z.D a) + 3*a*z.D a - 3*b*second z + a^3 - 3*a*b^2

def angular₃ (z : Jet F) :=
  let a := radial z
  let b := angular z
  z.D (second z) + 3*a*second z + 3*b*z.D a + 3*a^2*b - b^3

theorem components₂ (h : Flow z) (ng : z.G ≠ 0) :
    z.D (z.D z.p) = z.p*radial₂ z - z.T*angular₂ z ∧
    z.D (z.D z.T) = z.p*angular₂ z + z.T*radial₂ z := by
  obtain ⟨hp,ht⟩ := component_rates h ng
  constructor
  · rw [hp,h.der.sub,h.der.mul,h.der.mul,hp,ht,radial₂,angular₂,second]
    ring
  · rw [ht,h.der.add,h.der.mul,h.der.mul,hp,ht,radial₂,angular₂,second]
    ring

theorem components₃ (h : Flow z) (ng : z.G ≠ 0) :
    z.D (z.D (z.D z.p)) = z.p*radial₃ z - z.T*angular₃ z ∧
    z.D (z.D (z.D z.T)) = z.p*angular₃ z + z.T*radial₃ z := by
  obtain ⟨hp,ht⟩ := component_rates h ng
  obtain ⟨hp₂,ht₂⟩ := components₂ h ng
  rw [hp₂,ht₂]
  simp only [radial₂,angular₂,radial₃,angular₃,second,h.der.add,h.der.sub,h.der.mul,
    h.der.sq,h.der.ofNat,hp,ht]
  constructor <;> ring

end

end QS.RankTransverse.V.Fast.Projective
