module

public import QS.Proofs.PlaceMixtureSpinEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebraic substitution on the sinusoid. Differentiate using D t = n r z, D z = n r (1−2t)/2
and D k = k(p−x). Torsion comes from Riccati, with no division by a turning speed. All
substitutions use the original jet ordering. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull

open Cert Rows Formula Face
open scoped LaurentSeries WithZero

noncomputable section

def args {R : Type*} [Field R] [Algebra ℂ R] (e : ℕ → ℂ)
    (r V a : ℂ) (k t z : R) : ℕ → R
  | 0 => k
  | 1 => k⁻¹
  | 4 => t
  | 5 => z
  | 6 => algebraMap ℂ R r
  | 7 => algebraMap ℂ R V
  | 8 => algebraMap ℂ R a⁻¹
  | 9 => algebraMap ℂ R (1/2)
  | i => algebraMap ℂ R (e i)

def quotient := mul (mul (mul (x 2) (x 5)) (x 8)) (sqF (x 1))
def X := mul quotient (subF (x 4) (x 7))
def P := mul quotient (add (mul (add (c 1) (x 6)) (subF (x 4) (x 7)))
  (mul (mul (x 6) (x 7)) (x 9)))

def tangent : ℕ → Formula
  | 0 => mul (x 0) (subF P X)
  | 1 => sc (-1) (mul (x 1) (subF P X))
  | 4 => mul (mul (x 2) (x 6)) (x 5)
  | 5 => mul (mul (x 2) (x 6)) (mul (subF (c 1) (sc 2 (x 4))) (x 9))
  | _ => c 0

def D : Formula → Formula
  | .c _ => c 0
  | .x i => tangent i
  | .add f g => add (D f) (D g)
  | .mul f g => add (mul (D f) g) (mul f (D g))

def Yform := mul (mul (mul (sqF (x 0)) (x 3)) (x 9))
  (subF (subF (D X) (sqF X)) (mul (sqF (x 2)) (subF (c 1) (power (x 1) 4))))

def vector : ℕ → Formula
  | 4 => X
  | 5 => P
  | 6 => D P
  | 7 => D (D P)
  | 8 => D^[3] P
  | 9 => D^[4] P
  | 10 => D^[5] P
  | 11 => D^[6] P
  | 12 => Yform
  | 13 => D Yform
  | 14 => D (D Yform)
  | 15 => D^[3] Yform
  | 16 => D^[4] Yform
  | 17 => D^[5] Yform
  | 18 => D^[6] Yform
  | 19 | 20 | 21 | 22 | 23 | 24 => c 0
  | i => x i

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y t z : F} {h : Curve F k}
  {e : ℕ → ℂ} {r g a V M : ℂ}

theorem chain {u : ℕ → F} (hu : ∀ i, h.diff (u i) = (tangent i).val u) (f : Formula) :
    (D f).val u = h.diff (f.val u) := by
  induction f with
  | c i => simpa [D,val] using (h.diff_const (i:ℂ)).symm
  | x i => exact (hu i).symm
  | add f g hf hg => simp only [D,val,h.diff_add,hf,hg]
  | mul f g hf hg => simp only [D,val,h.diff_mul,hf,hg]

variable (l : Last h x p Y t z e r g a V M)
include l

theorem coordinates :
    X.val (args e r V a k t z) = x ∧ P.val (args e r V a k t z) = p := by
  have ha : algebraMap ℂ F a ≠ 0 := (map_ne_zero _).mpr l.sine.na
  have hk := l.motion.nk
  have hp := l.sine.pitch
  simp only [map_div₀,map_ofNat,map_mul] at hp
  norm_num [X,P,quotient,args,subF,sqF,val,map_ofNat]
  constructor
  · field_simp
    linear_combination -l.sine.tilt
  field_simp
  linear_combination -2*hp

theorem velocity (i : ℕ) :
    let u := args e r V a k t z
    h.diff (u i) = (tangent i).val u := by
  obtain ⟨hx,hp⟩ := coordinates l
  dsimp only
  match i with
  | 0 =>
    simp only [tangent,val,subF,hp,hx]
    simp [args,l.motion.speed,sub_eq_add_neg]
  | 1 =>
    simp only [tangent,sc,val,subF,hp,hx]
    rw [show args e r V a k t z 1 = k⁻¹ from rfl,h.diff_inv _ l.motion.nk,l.motion.speed,
      mul_div_cancel_left₀ _ l.motion.nk]
    push_cast
    ring
  | 4 => simp [tangent,val,args,l.sine.dt]
  | 5 => norm_num [tangent,subF,sc,val,args,l.sine.dz,map_ofNat]; ring
  | 2 | 3 | 6 | 7 | 8 | 9 =>
    simp only [args,tangent,h.diff_const,val,Int.cast_zero]
  | i + 10 =>
    change h.diff (algebraMap ℂ F (e (i+10))) = ((0:ℤ):F)
    rw [h.diff_const,Int.cast_zero]

theorem spin : Yform.val (args e r V a k t z) = Y := by
  have hn : algebraMap ℂ F (e 2) ≠ 0 := (map_ne_zero _).mpr l.motion.nn
  have hi : e 3 = (e 2)⁻¹ := eq_inv_of_mul_eq_one_right l.inv
  have hk := l.motion.nk
  simp only [Yform,subF,sqF,val,val_power,chain (velocity l),(coordinates l).1,l.motion.tilt]
  norm_num [args,hi,map_ofNat]
  field_simp
  <;> ring

theorem specialize (i : ℕ) :
    (vector i).val (args e r V a k t z) = jet h x p Y e i := by
  have it (f : Formula) (j : ℕ) :
      (D^[j] f).val (args e r V a k t z) = h.diff^[j] (f.val (args e r V a k t z)) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',chain (velocity l),ih,
        Function.iterate_succ_apply']
  have hx := (coordinates l).1
  have hp := (coordinates l).2
  have hy := spin l
  have ip (j : ℕ) := (it P j).trans (congrArg (h.diff^[j]) hp)
  have iy (j : ℕ) := (it Yform j).trans (congrArg (h.diff^[j]) hy)
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | 4 => exact hx
  | 5 => exact ip 0
  | 6 => exact ip 1
  | 7 => exact ip 2
  | 8 => exact ip 3
  | 9 => exact ip 4
  | 10 => exact ip 5
  | 11 => exact ip 6
  | 12 => exact iy 0
  | 13 => exact iy 1
  | 14 => exact iy 2
  | 15 => exact iy 3
  | 16 => exact iy 4
  | 17 => exact iy 5
  | 18 => exact iy 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simp only [vector,jet,val,Int.cast_zero]
  | _ + 25 => rfl

end
end QS.PressurePlace.LiftJet.Spin.Pull
