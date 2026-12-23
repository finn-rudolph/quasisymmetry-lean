module

public import QS.Proofs.AngularHOneSystem
import Mathlib.Tactic.Ring

/-! Eliminate A,B,S,t−1,W with the first five pressure rows.
The same row operations at orders five and six must remove every
correction column, with no restriction on ℓ or the pressure data. -/

@[expose] public section

namespace QS.AngularHOne.System

def eliminate (r : ℕ → Jet) (i : Fin 8) (n : ℕ) : Jet :=
  let p := Jet.sc ((r i).e i)⁻¹ (r i)
  if n = i.val then p else Jet.add (r n) (Jet.sc (-(r n).e i) p)

def pivots : ℕ → Jet :=
  eliminate (eliminate (eliminate (eliminate (eliminate row 0) 1) 2) 3) 4

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {u : Jet.Env A}

theorem eliminates {r : ℕ → Jet} (h : ∀ n, Jet.val u (r n) = 0)
    (i : Fin 8) (n : ℕ) : Jet.val u (eliminate r i n) = 0 := by
  unfold eliminate
  dsimp only
  split <;> simp only [Jet.val_add,Jet.val_sc,h,mul_zero,add_zero]

theorem vanishes (h : ∀ n, Jet.val u (row n) = 0)
    (n : ℕ) : Jet.val u (pivots n) = 0 :=
  eliminates (eliminates (eliminates (eliminates (eliminates h 0) 1) 2) 3) 4 n

end
end QS.AngularHOne.System

namespace QS.AngularHOne.Jet

def same (a b : Jet) : Bool :=
  a.k == b.k && a.y == b.y && a.t == b.t && a.yy == b.yy && a.yt == b.yt &&
    a.tt == b.tt && (List.finRange 8).all fun i => a.e i == b.e i

theorem same_eq {a b : Jet} (h : same a b = true) : a = b := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,
    forall_const] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hk,hy⟩,ht⟩,hyy⟩,hyt⟩,htt⟩,he⟩
  have he' := funext he
  cases a
  cases b
  simp_all

def tangent (a : Jet) : Jet :=
  ⟨a.k,fun i => if i.val < 5 then a.e i else 0,a.y,a.t,0,0,0⟩

theorem tangent_val {A : Type} [CommRing A] [Algebra ℂ A] {u : Env A}
    (hel : ∀ i : Fin 8, 5 ≤ i.val → u.e i = 0)
    (hy : u.y*u.y = 0) (ht : u.y*u.t = 0) (htt : u.t*u.t = 0) (a : Jet) :
    val u (tangent a) = val u a := by
  have he : lin u (tangent a) = lin u a := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val < 5
    · simp [tangent,h]
    simp [hel i (Nat.le_of_not_gt h)]
  unfold val
  rw [he]
  simp [hy,ht,htt,tangent]

def binary (a b c : ℚ) : Jet := ⟨0,fun _ => 0,0,0,a,b,c⟩

/-- Send two rows spanning the obstruction plane to a prescribed element
using their last two coefficients. The check compares all coefficients. -/
def project (p q f : Jet) :=
  let d := p.yt*q.tt - p.tt*q.yt
  add (sc ((f.yt*q.tt-f.tt*q.yt)/d) p) (sc ((p.yt*f.tt-p.tt*f.yt)/d) q)

theorem project_zero {A : Type} [CommRing A] [Algebra ℂ A] {u : Env A}
    {p q f : Jet} (h : same (project p q f) f = true)
    (hp : val u p = 0) (hq : val u q = 0) : val u f = 0 := by
  rw [← same_eq h]
  simp only [project,val_add,val_sc,hp,hq,mul_zero,add_zero]

end QS.AngularHOne.Jet
