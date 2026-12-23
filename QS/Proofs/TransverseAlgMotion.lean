module

public import QS.Proofs.TransverseAlgStationaryList
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The formal principal flow, with constant scale before specialization. At a stationary
projective point weighted homogeneity evaluates every component jet. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}


structure Motion (R : Type) [Field R] where
  x : R⟦X⟧
  u : R⟦X⟧
  t : R⟦X⟧
  a : R⟦X⟧
  b : R⟦X⟧
  s : R⟦X⟧
  dx : derivative x = x^2
  du : derivative u = u*a-t*b
  dt : derivative t = u*b+t*a
  da : 2*derivative a = x*u+x*a+4*u*a-4*a^2
  db : derivative b = s
  ds : 2*derivative s = rate x u t a b s
  Q : quartic x u t a b s = 0

namespace Motion

inductive Weight (d : Motion R) : ℕ → R⟦X⟧ → Prop where
  | x : Weight d 1 d.x
  | u : Weight d 1 d.u
  | t : Weight d 1 d.t
  | a : Weight d 1 d.a
  | b : Weight d 1 d.b
  | s : Weight d 2 d.s
  | real (r : R) : Weight d 0 (C r)
  | zero (n) : Weight d n 0
  | add {n f g} : Weight d n f → Weight d n g → Weight d n (f+g)
  | sub {n f g} : Weight d n f → Weight d n g → Weight d n (f-g)
  | mul {n m f g} : Weight d n f → Weight d m g → Weight d (n+m) (f*g)

namespace Weight

variable {d : Motion R} {n : ℕ} {f : R⟦X⟧}

theorem num (i : ℕ) [i.AtLeastTwo] : Weight d 0 (OfNat.ofNat i) := by
  simpa only [map_ofNat] using (real (d := d) (OfNat.ofNat i))

theorem minus (h : Weight d n f) : Weight d n (-f) := by simpa using (zero n).sub h

theorem half (h : Weight d n (2*f)) : Weight d n f := by
  have p : C ((2:R)⁻¹)*2 = (1:R⟦X⟧) := by
    rw [← map_ofNat C 2,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  simpa only [← mul_assoc,p,one_mul,zero_add] using (real ((2:R)⁻¹)).mul h

theorem derive (h : Weight d n f) : Weight d (n+1) (derivative f) := by
  induction h with
  | x => rw [d.dx,pow_two]; exact x.mul x
  | u => rw [d.du]; exact (u.mul a).sub (t.mul b)
  | t => rw [d.dt]; exact (u.mul b).add (t.mul a)
  | a =>
    apply half
    rw [d.da,pow_two]
    exact (((x.mul u).add (x.mul a)).add (((num 4).mul u).mul a)).sub
      ((num 4).mul (a.mul a))
  | b => rw [d.db]; exact s
  | s =>
    apply half
    simp only [d.ds,rate,pow_two]
    have p := (((((num (d := d) 8).minus.mul a).mul s).sub (((num 5).mul b).mul (x.mul x))).sub
      (((num 5).mul s).mul x)).sub (((num 5).mul t).mul (x.mul x))
    have q := (p.sub ((((num 20).mul a).mul b).mul u)).sub ((((num 13).mul a).mul t).mul x)
    have r := (q.add (((num 4).mul (b.mul b)).mul t)).sub (((num 4).mul s).mul u)
    exact (r.sub ((((num 12).mul a).mul b).mul x)).sub ((((num 9).mul b).mul u).mul x)
  | real => rw [derivative_C]; exact zero _
  | zero => rw [map_zero]; exact zero _
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | sub _ _ ih jh => rw [map_sub]; exact ih.sub jh
  | @mul n m f g l r ih jh =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (l.mul jh).add (by rw [show n+(m+1)=m+(n+1) by omega]; exact r.mul ih)

variable {x₀ u₀ t₀ a₀ b₀ s₀ m : R}

def Initial (d : Motion R) (x u t a b s : R) :=
  constantCoeff d.x = x ∧ constantCoeff d.u = u ∧ constantCoeff d.t = t ∧
  constantCoeff d.a = a ∧ constantCoeff d.b = b ∧ constantCoeff d.s = s

variable (e : Initial d x₀ u₀ t₀ a₀ b₀ s₀) (p : Equilibrium x₀ u₀ t₀ a₀ b₀ s₀ m)

include e p

theorem evaluate (h : Weight d n f) :
    constantCoeff (derivative f) = n*m*constantCoeff f := by
  obtain ⟨cx,cu,ct,ca,cb,cs⟩ := e
  induction h with
  | x => rw [d.dx,map_pow,cx,Nat.cast_one,one_mul,p.X]
  | u => rw [d.du,map_sub,map_mul,map_mul,cu,ca,ct,cb,Nat.cast_one,one_mul,p.P]
  | t => rw [d.dt,map_add,map_mul,map_mul,cu,ca,ct,cb,Nat.cast_one,one_mul,p.T]
  | b => rw [d.db,cs,cb,Nat.cast_one,one_mul,p.B]
  | a =>
    have q := congrArg constantCoeff d.da
    simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,cx,cu,ca] at q
    rw [ca,Nat.cast_one]
    linear_combination (q+p.A)/2
  | s =>
    have q := congrArg constantCoeff d.ds
    simp only [rate,map_mul,map_add,map_pow,map_sub,map_neg,map_ofNat,cx,cu,ca,ct,cb,cs] at q
    have r := p.S
    unfold rate at r
    rw [cs,Nat.cast_ofNat]
    linear_combination (q+r)/2
  | real => simp
  | zero => simp
  | add _ _ ih jh => rw [map_add,map_add,ih,jh,map_add]; ring
  | sub _ _ ih jh => rw [map_sub,map_sub,ih,jh,map_sub]; ring
  | mul _ _ ih jh =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,ih,jh,
      map_mul,Nat.cast_add]
    ring

omit e p in
theorem iter (h : Weight d n f) (i : ℕ) : Weight d (n+i) (derivative^[i] f) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.derive

theorem component (h : Weight d 1 f) (i : ℕ) :
    constantCoeff (derivative^[i] f) = (i.factorial:R)*m^i*constantCoeff f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',evaluate e p (h.iter i),ih,Nat.factorial_succ,
      pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    ring

end Weight
end Motion

end Fast.Projective

end

end QS.RankTransverse.V
