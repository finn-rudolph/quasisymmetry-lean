module

public import QS.Proofs.TransversePolarRadial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! First variation at the angular conic, before choosing a projective chart. Ordinary weight
counts powers of the pole. Normal degree counts factors small at the conic. The norm G has
full weight two here, so division by G preserves normal degree. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective.SmallConic

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] {z : Jet F}

def ell (z : Jet F) := second z + 2*z.p*angular z
def defect (z : Jet F) := (angular z+2*z.T)^2 - 2*(z.p^2+z.T^2)

/-- The last two coordinates are 1/K and the real parameter I.
Both are assigned weight one in the normal equations. -/
def row {S : Type} [CommRing S] (u t b a l c x N I : S) :=
  4*(22*u^3-14*u*t^2-40*u*t*b+u*b^2)*a+(-64*t*u-20*b*u)*l+
  (16*u^2+4*t*b)*c+(20*u^3-20*u*t^2-54*u*t*b-2*u*b^2)*x+
  (-88*t^2*b-60*t*b^2-424*t*u^2-8*b^3-134*b*u^2)*N+
  (16*t^2*b+8*t*b^2+64*t*u^2+32*b*u^2)*I

def linearA (z : Jet F) :=
  4*z.p*radial z + z.p*z.X + (3*z.T+angular z)*z.r

def linearL (z : Jet F) :=
  z.p*angular z*z.X + (26*z.p^2-10*z.T^2-9*z.T*angular z-4*angular z^2)*z.r

def linearM (z : Jet F) :=
  row z.p z.T (angular z) (radial z) (ell z) (defect z) z.X z.r (algebraMap ℝ F z.c.I)

inductive Grade (z : Jet F) : ℕ → ℕ → F → Prop
  | x : Grade z 1 1 z.X
  | p : Grade z 1 0 z.p
  | t : Grade z 1 0 z.T
  | a : Grade z 1 1 (radial z)
  | b : Grade z 1 0 (angular z)
  | l : Grade z 2 1 (ell z)
  | c : Grade z 2 1 (defect z)
  | k : Grade z 0 0 z.K
  | r : Grade z 0 0 z.r
  | real (v : ℝ) : Grade z 0 0 (algebraMap ℝ F v)
  | add {n i f g} : Grade z n i f → Grade z n i g → Grade z n i (f+g)
  | sub {n i f g} : Grade z n i f → Grade z n i g → Grade z n i (f-g)
  | mul {n i m j f g} : Grade z n i f → Grade z m j g → Grade z (n+m) (i+j) (f*g)
  | up {n i f} : Grade z n i f → Grade z (n+1) (i+1) f
  | mono {n i j f} : Grade z n i f → j ≤ i → Grade z n j f
  | guard {n i f} : Grade z (n+2) i f → Grade z n i (z.G⁻¹*f)

variable {n m i j : ℕ} {f g : F}

namespace Grade

theorem num (k : ℕ) [k.AtLeastTwo] : Grade z 0 0 (OfNat.ofNat k) := by
  simpa only [map_ofNat] using real (z := z) (OfNat.ofNat k)

theorem one : Grade z 0 0 1 := by simpa using real (z := z) 1

theorem minus (h : Grade z n i f) : Grade z n i (-f) := by
  simpa only [Nat.add_zero,map_neg,map_one,mul_neg,mul_one] using h.mul (real (-1))

theorem frac (h : Grade z n i f) (k : ℕ) [k.AtLeastTwo] :
    Grade z n i (f/OfNat.ofNat k) := by
  simpa only [Nat.add_zero,map_inv₀,map_ofNat,div_eq_mul_inv] using
    h.mul (real (OfNat.ofNat k : ℝ)⁻¹)

theorem pow (h : Grade z n i f) (k : ℕ) : Grade z (n*k) (i*k) (f^k) := by
  induction k with
  | zero => rw [pow_zero,mul_zero,mul_zero]; exact one
  | succ k ih => rw [pow_succ,Nat.mul_succ,Nat.mul_succ]; exact ih.mul h

theorem raise (h : Grade z n i f) (u : n ≤ m) (v : j+n ≤ i+m) : Grade z m j f := by
  have e : Grade z (n+(m-n)) (i+(m-n)) f := by
    induction (m-n) with
    | zero => exact h
    | succ _ ih => exact ih.up
  rw [Nat.add_sub_of_le u] at e
  exact e.mono (by omega)

theorem divide (ng : z.G ≠ 0) (hg : g = 0)
    (h : Grade z (n+2) i (g-z.G*f)) : Grade z n i f := by
  rw [hg,zero_sub] at h
  simpa only [neg_neg,inv_mul_cancel_left₀ ng] using h.minus.guard

end Grade

variable [CharZero F]

def errA (z : Jet F) := 2*z.D (radial z)-linearA z
def errL (z : Jet F) := 2*z.D (ell z)-linearL z

theorem radial_row (h : Correct z) : Grade z 2 2 (errA z) := by
  have aux : Grade z 2 0 (radialSecond z) := by
    unfold radialSecond Tilt.d
    rw [(component_rates h.toFlow h.spin).1]
    ring_nf
    repeat' first | apply Grade.add | apply Grade.sub
    all_goals apply Grade.raise
    all_goals
      repeat' first
      | apply Grade.mul | apply Grade.pow | apply Grade.frac | apply Grade.minus
      | apply Grade.num | apply Grade.real
      | exact Grade.x | exact Grade.p | exact Grade.t | exact Grade.a | exact Grade.b
      | exact Grade.r | exact Grade.k | exact Grade.one | decide
  rw [show errA z = z.X*radial z - 4*radial z^2 +
      (-2*z.r^2+2*algebraMap ℝ F z.c.I*z.r) - z.G⁻¹*radialSecond z by
    have e := radialIdentity h
    unfold radialError principalA radialFirst at e
    unfold errA linearA
    linear_combination e]
  exact (((Grade.x.mul .a).sub ((Grade.num 4).mul (Grade.a.pow 2))).add
    ((((Grade.num 2).minus.mul (Grade.r.pow 2)).add
      (((Grade.num 2).mul (.real _)).mul .r)).up.up)).sub aux.guard.up.up

private theorem angular_eq (h : Correct z) :
    z.D (second z) = (errL z+linearL z)/2 -
      2*(z.p*radial z-z.T*angular z)*angular z - 2*z.p*second z := by
  simp only [errL,ell,h.der.add,h.der.mul,h.der.ofNat,(component_rates h.toFlow h.spin).1,
    second]
  ring

omit [Algebra ℝ F] in
private theorem radial_eq (z : Jet F) :
    z.D (radial z) = (errA z+linearA z)/2 := by rw [errA]; ring

omit [Algebra ℝ F] [CharZero F] in
private theorem second_eq (z : Jet F) : second z = ell z - 2*z.p*angular z := by
  rw [ell,add_sub_cancel_right]

set_option maxRecDepth 8192 in
-- Substitute the polar jets and collect the full corrected C row in both degrees.
set_option maxHeartbeats 10000000 in
theorem angular_row (h : Correct z) : Grade z 3 2 (errL z) := by
  apply Grade.divide h.spin (by rw [h.C,mul_zero] : -2*z.C = 0)
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
  obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
  have ha := radial_row h
  simp only [Jet.C]
  rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
  simp only [Jet.G,radial₂,angular₂,radial₃,angular₃]
  rw [angular_eq h,radial_eq z,second_eq z]
  simp only [linearA,linearL]
  ring_nf
  repeat' first | apply Grade.add | apply Grade.sub
  all_goals apply Grade.raise
  all_goals
    repeat' first
    | apply Grade.mul | apply Grade.pow | apply Grade.frac | apply Grade.minus
    | apply Grade.num | apply Grade.real
    | exact Grade.x | exact Grade.p | exact Grade.t | exact Grade.a | exact Grade.b
    | exact Grade.r | exact Grade.k | exact Grade.l | exact Grade.one | exact ha | decide

theorem defect_eq (h : Correct z) :
    z.D (defect z) = 2*(angular z+2*z.T)*(ell z-angular z*radial z) +
      2*radial z*defect z := by
  rw [defect,ell,h.der.sub,h.der.sq,h.der.add,h.der.mul,h.der.ofNat,
    h.der.mul,h.der.ofNat,h.der.add,h.der.sq,h.der.sq,
    (component_rates h.toFlow h.spin).1,(component_rates h.toFlow h.spin).2,second]
  ring

theorem da (h : Correct z) : Grade z 2 1 (z.D (radial z)) := by
  rw [radial_eq z,linearA]
  exact ((radial_row h).mono (by decide : 1 ≤ 2) |>.add
    ((((Grade.num 4).mul .p).mul .a).add (Grade.p.mul .x) |>.add
      (((Grade.num 3).mul .t).add .b |>.mul Grade.r.up))).frac 2

theorem dl (h : Correct z) : Grade z 3 1 (z.D (ell z)) := by
  rw [show z.D (ell z) = (errL z+linearL z)/2 by rw [errL]; ring,linearL]
  have e := (((Grade.num (z := z) 26).mul (Grade.p.pow 2)).sub
    ((Grade.num 10).mul (Grade.t.pow 2))).sub (((Grade.num 9).mul .t).mul .b)
  exact ((angular_row h).mono (by decide : 1 ≤ 2) |>.add
    (((Grade.p.mul .b).mul .x).add
      ((e.sub ((Grade.num 4).mul (Grade.b.pow 2))).mul Grade.r.up))).frac 2

theorem Grade.diff (h : Correct z) (d : Grade z n i f) : Grade z (n+1) i (z.D f) := by
  induction d with
  | x =>
    rw [h.dX]
    exact (((Grade.x.pow 2).mono (by decide : 1 ≤ 2)).add
      (((Grade.num 2).mul Grade.r.up).mul .t)).sub ((Grade.r.pow 2).up.up.mono (by decide))
  | p =>
    rw [(component_rates h.toFlow h.spin).1]
    exact ((Grade.p.mul .a).mono (by decide : 0 ≤ 1)).sub (Grade.t.mul .b)
  | t =>
    rw [(component_rates h.toFlow h.spin).2]
    exact (Grade.p.mul .b).add ((Grade.t.mul .a).mono (by decide))
  | a => exact da h
  | b =>
    rw [← second,second_eq]
    exact (Grade.l.mono (by decide : 0 ≤ 1)).sub (((Grade.num 2).mul .p).mul .b)
  | l => exact dl h
  | c =>
    rw [defect_eq h]
    exact (((Grade.num 2).mul (Grade.b.add ((Grade.num 2).mul .t))).mul
      (Grade.l.sub (Grade.b.mul .a))).add
        ((((Grade.num 2).mul .a).mul .c).mono (by decide))
  | k =>
    rw [h.dK]
    exact ((Grade.num 2).mul .k).mul (Grade.p.sub (Grade.x.mono (by decide)))
  | r =>
    rw [h.dr]
    exact (((Grade.num 2).mul .r).mul (Grade.p.sub (Grade.x.mono (by decide)))).minus
  | real c =>
    rw [h.der.const]
    simpa using (Grade.real (z := z) 0).up.mono (by decide : 0 ≤ 1)
  | add _ _ e q => rw [h.der.add]; exact e.add q
  | sub _ _ e q => rw [h.der.sub]; exact e.sub q
  | @mul n i m j f g e q de dq =>
    rw [h.der.mul]
    exact (by simpa only [Nat.add_right_comm n 1 m] using de.mul q :
      Grade z (n+m+1) (i+j) (z.D f*g)).add (e.mul dq)
  | up _ e => exact e.up
  | mono _ m e => exact e.mono m
  | @guard n i f d e =>
    rw [h.der.mul,dm h.toFlow h.spin,
      show -2*radial z*z.G⁻¹*f + z.G⁻¹*z.D f =
        z.G⁻¹*(z.D f-f*(2*radial z)) by ring]
    have q := e.sub (d.mul (((Grade.num 2).mul .a).mono (by decide : 0 ≤ 1)))
    rw [Nat.add_right_comm] at q
    exact q.guard

set_option maxRecDepth 8192 in
-- Compare the full M row with the homogeneous rank constraint after Q and C.
set_option maxHeartbeats 32000000 in
theorem pressure_row (h : Correct z) : Grade z 4 2 (linearM z) := by
  have scaled : Grade z 4 2 (z.r * linearM z) := by
    apply Grade.divide h.spin h.M
    obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
    obtain ⟨hp₂,ht₂⟩ := components₂ h.toFlow h.spin
    obtain ⟨hp₃,ht₃⟩ := components₃ h.toFlow h.spin
    have ha := radial_row h
    have hl := angular_row h
    have hd := (da h).diff h
    simp only [Jet.M]
    rw [hp₃,ht₃,hp₂,ht₂,hp,ht]
    simp only [Jet.G,radial₂,angular₂,radial₃,angular₃,linearM,row,defect]
    generalize he : z.D (z.D (radial z)) = v at hd ⊢
    rw [angular_eq h,radial_eq z,second_eq z]
    simp only [linearA,linearL]
    ring_nf
    repeat' first | apply Grade.add | apply Grade.sub
    all_goals apply Grade.raise
    all_goals
      repeat' first
      | apply Grade.mul | apply Grade.pow | apply Grade.frac | apply Grade.minus
      | apply Grade.num | apply Grade.real
      | exact Grade.x | exact Grade.p | exact Grade.t | exact Grade.a | exact Grade.b
      | exact Grade.r | exact Grade.k | exact Grade.l | exact Grade.one
      | exact ha | exact hl | exact hd | decide
  simpa only [← mul_assoc,h.unit,one_mul] using Grade.k.mul scaled

end
end QS.RankTransverse.V.Fast.Projective.SmallConic
