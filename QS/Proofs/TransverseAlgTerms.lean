module

public import QS.Proofs.TransverseAlgFamilies
public import Mathlib.RingTheory.PowerSeries.Derivative
public import QS.Proofs.TransverseAlgForced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Weights for the polar equations before taking a place. Errors have smaller weight or contain a
factor of 1/G. Differentiation raises the weight by one and preserves the errors. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}


def radial (z : Jet F) := z.D z.G/(2*z.G)
def angular (z : Jet F) := (z.p*z.D z.T-z.T*z.D z.p)/z.G
def second (z : Jet F) := z.D (angular z)

inductive Term (z : Jet F) : ℕ → F → Prop where
  | x : Term z 1 z.X
  | p : Term z 1 z.p
  | t : Term z 1 z.T
  | a : Term z 1 (radial z)
  | b : Term z 1 (angular z)
  | s : Term z 2 (second z)
  | k : Term z 0 z.K
  | r : Term z 0 z.r
  | m : Term z 0 z.G⁻¹
  | real (c : ℝ) : Term z 0 (algebraMap ℝ F c)
  | add {n f g} : Term z n f → Term z n g → Term z n (f+g)
  | sub {n f g} : Term z n f → Term z n g → Term z n (f-g)
  | mul {n m f g} : Term z n f → Term z m g → Term z (n+m) (f*g)
  | up {n f} : Term z n f → Term z (n+1) f

def Lower (z : Jet F) (n : ℕ) (f : F) :=
  ∃ u w, Term z n u ∧ Term z (n+1) w ∧ f = u+z.G⁻¹*w

def principalA {S : Type} [CommRing S] (x u a : S) :=
  x*u+x*a+4*u*a-4*a^2

/-- Purely polynomial obligations on the disk. The two rates and the
quartic are doubled. All terms containing 1/G may have full weight. -/
structure Polar (z : Jet F) : Prop where
  A : Lower z 1 (2*z.D (radial z) - principalA z.X z.p (radial z))
  S : Lower z 2 (2*z.D (second z) - rate z.X z.p z.T (radial z) (angular z) (second z))
  Q : Lower z 3 (quartic z.X z.p z.T (radial z) (angular z) (second z))

variable {n : ℕ} {f : F}

theorem Lower.term (h : Lower z n f) : Term z (n+1) f := by
  obtain ⟨u,w,hu,hw,rfl⟩ := h
  exact hu.up.add (by simpa only [zero_add] using Term.m.mul hw)

theorem component_rates (h : Flow z) (ng : z.G ≠ 0) :
    z.D z.p = z.p*radial z-z.T*angular z ∧ z.D z.T = z.p*angular z+z.T*radial z := by
  have r : z.D z.G = 2*z.p*z.D z.p+2*z.T*z.D z.T := by
    simp only [Jet.G,h.der.add,h.der.sq]
  unfold radial angular
  rw [r]
  constructor <;> field_simp [ng] <;> unfold Jet.G <;> ring

theorem dm (h : Flow z) (ng : z.G ≠ 0) : z.D z.G⁻¹ = -2*radial z*z.G⁻¹ := by
  rw [h.der.inv ng,radial]
  field_simp [ng]

namespace Term

theorem num (i : ℕ) [i.AtLeastTwo] : Term z 0 (OfNat.ofNat i) := by
  simpa only [map_ofNat] using (real (z := z) (OfNat.ofNat i))

theorem zero (n : ℕ) : Term z n 0 := by
  induction n with
  | zero => simpa only [map_zero] using (real (z := z) 0)
  | succ n ih => exact ih.up

theorem minus (h : Term z n f) : Term z n (-f) := by simpa using (zero n).sub h

theorem half (h : Term z n (2*f)) : Term z n f := by
  simpa only [map_inv₀,map_ofNat,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:F) ≠ 0),
    one_mul,zero_add] using (real ((2:ℝ)⁻¹)).mul h

theorem diff (h : Flow z) (ng : z.G ≠ 0) (q : Polar z) (l : Term z n f) :
    Term z (n+1) (z.D f) := by
  induction l with
  | x =>
    rw [h.dX,pow_two,pow_two]
    exact ((x.mul x).add ((((num 2).mul r).mul t).up)).sub (r.mul r).up.up
  | p => rw [(component_rates h ng).1]; exact (p.mul a).sub (t.mul b)
  | t => rw [(component_rates h ng).2]; exact (p.mul b).add (t.mul a)
  | a =>
    apply half
    have u : Term z 2 (principalA z.X z.p (radial z)) := by
      rw [principalA,pow_two]
      exact (((x.mul p).add (x.mul a)).add (((num 4).mul p).mul a)).sub ((num 4).mul (a.mul a))
    simpa only [sub_add_cancel] using q.A.term.add u
  | b => exact s
  | s =>
    apply half
    have u : Term z 3 (rate z.X z.p z.T (radial z) (angular z) (second z)) := by
      simp only [rate,pow_two]
      have l := (((((num (z := z) 8).minus.mul a).mul s).sub (((num 5).mul b).mul (x.mul x))).sub
        (((num 5).mul s).mul x)).sub (((num 5).mul t).mul (x.mul x))
      have g := (l.sub ((((num 20).mul a).mul b).mul p)).sub ((((num 13).mul a).mul t).mul x)
      have j := (g.add (((num 4).mul (b.mul b)).mul t)).sub (((num 4).mul s).mul p)
      exact (j.sub ((((num 12).mul a).mul b).mul x)).sub ((((num 9).mul b).mul p).mul x)
    simpa only [sub_add_cancel] using q.S.term.add u
  | k => rw [h.dK]; exact ((num 2).mul k).mul (p.sub x)
  | r => rw [h.dr]; exact (((num 2).mul r).mul (p.sub x)).minus
  | m => rw [dm h ng]; exact (((num 2).minus.mul a).mul m)
  | real => rw [h.der.const]; exact zero _
  | add _ _ ih jh => rw [h.der.add]; exact ih.add jh
  | sub _ _ ih jh => rw [h.der.sub]; exact ih.sub jh
  | @mul n m f g l r ih jh =>
    rw [h.der.mul]
    exact (by simpa only [Nat.add_right_comm n 1 m] using ih.mul r :
      Term z (n+m+1) (z.D f*g)).add (l.mul jh)
  | up _ ih => exact ih.up

end Term

theorem Lower.diff (h : Flow z) (ng : z.G ≠ 0) (q : Polar z) (l : Lower z n f) :
    Lower z (n+1) (z.D f) := by
  obtain ⟨u,w,hu,hw,rfl⟩ := l
  refine ⟨_,_,hu.diff h ng q,(hw.diff h ng q).add
    (hw.mul ((Term.num 2).minus.mul .a)),?_⟩
  rw [h.der.add,h.der.mul,dm h ng]
  ring

end Fast.Projective

end

end QS.RankTransverse.V

/-! First polar equation, obtained by collecting the norm derivatives in Q. Keep both sources of
lower weight separate. -/

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}


namespace Term

variable {f g : F} {n : ℕ}

theorem frac (h : Term z n f) (i : ℕ) [i.AtLeastTwo] : Term z n (f/OfNat.ofNat i) := by
  simpa only [Nat.add_zero,map_inv₀,map_ofNat,div_eq_mul_inv] using h.mul (real (OfNat.ofNat i : ℝ)⁻¹)

theorem sq (h : Term z n f) : Term z (n+n) (f^2) := by simpa only [pow_two] using h.mul h

end Term

theorem normRate (ng : z.G ≠ 0) : z.D z.G = 2*z.G*radial z := by
  rw [radial,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ng)]

def radialFirst (z : Jet F) :=
  z.r*angular z+3*z.r*z.T-2*z.r^2+2*algebraMap ℝ F z.c.I*z.r

def radialSecond (z : Jet F) :=
  let i := algebraMap ℝ F z.c.I
  let j := algebraMap ℝ F z.c.j
  z.X*z.p*i^2+j*z.X*z.T + (z.K/4)*(Tilt.d z*z.X^2-6*z.X*z.p+2*z.D z.p)
    - j*z.p*z.r+(i^2*z.r-Tilt.d z)*z.T+Tilt.d z*z.r/4+i-algebraMap ℝ F z.c.P/2-z.T

theorem radialLow (h : Correct z) :
    Lower z 1 (2*z.D (radial z)-principalA z.X z.p (radial z)) := by
  have ci := Term.real (z := z) z.c.I
  have cj := Term.real (z := z) z.c.j
  have d : Term z 0 (Tilt.d z) := (Term.num 2).sub (.real _)
  have t : Term z 2 (z.D z.p) := by
    rw [(component_rates h.toFlow h.spin).1]
    exact (Term.p.mul .a).sub (Term.t.mul .b)
  have u : Term z 1 (radialFirst z) := by
    have r := ((Term.r (z := z)).mul .b).add (((Term.num 3).mul .r).mul .t)
    exact (r.sub ((Term.num 2).mul Term.r.sq).up).add (((Term.num 2).mul ci).mul .r).up
  have w : Term z 2 (radialSecond z) := by
    have a := (Term.x.mul .p).mul ci.sq
    have b := a.add ((cj.mul .x).mul .t)
    have c := ((d.mul Term.x.sq).sub (((Term.num 6).mul .x).mul .p)).add ((Term.num 2).mul t)
    have f := (b.add ((Term.k.frac 4).mul c)).sub ((cj.mul .p).mul .r).up
    have g := f.add (((ci.sq.mul .r).sub d).mul .t).up
    have k := (g.add ((d.mul .r).frac 4).up.up).add ci.up.up
    exact (k.sub ((Term.real _).frac 2).up.up).sub Term.t.up
  refine ⟨radialFirst z,-radialSecond z,u,w.minus,?_⟩
  have eq := Tilt.radial h
  have r := normRate h.spin
  have a := congrArg z.D r
  rw [h.der.mul,h.der.mul,h.der.ofNat] at a
  conv at a => rhs; rw [r]
  have b : Tilt.area z = angular z*z.G := (div_mul_cancel₀ _ h.spin).symm
  rw [a,r,b] at eq
  apply mul_left_cancel₀ h.spin
  rw [mul_add,← mul_assoc z.G z.G⁻¹, mul_inv_cancel₀ h.spin]
  simp only [principalA,radialFirst,radialSecond,Tilt.low] at eq ⊢
  linear_combination eq/4

end Fast.Projective

end

end QS.RankTransverse.V
