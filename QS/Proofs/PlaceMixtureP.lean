module

public import QS.Proofs.PlaceMixtureLinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The three inputs to the half-speed series test. Keep the linear value λ free. No value at the
other pole is identified with n times the bounded half-speed spin. -/

@[expose] public section

namespace QS.PressurePlace.Pole.HalfSeries

open scoped LaurentSeries WithZero

noncomputable section

def FastCase (d H W C : ℂ) : Prop :=
  d = 7 ∧ H = -13/3 ∧ W = -35/3 ∧ C = -25/2

def Left (d H W C L : ℂ) : Prop :=
  d = -8/9 ∧ H = -131/108 ∧ W = -40/27 ∧ C = 22205/972-56*L/9

def Right (d H W C L : ℂ) : Prop :=
  d = 5064/583 ∧ H = -14148617/1359556 ∧ W = -8380520/339889 ∧
  C = -123744457415/792621148-17304*L/583

def LinearCase (p : PressureProfiles) (y L : ℂ) : Prop :=
  ((y = -1/9 ∧ Left (dCoef p) (Hcoef p) (Wcoef p) (starCoef p) L) ∨
   (y = 5/583 ∧ Right (dCoef p) (Hcoef p) (Wcoef p) (starCoef p) L)) ∧
  linearM y 0 (Wcoef p) (starCoef p) L (p.b 2 0) ((p.n:ℂ)^4) (iFour p) ∧
  linearN y 0 (Wcoef p) L ((p.n:ℂ)^4)

theorem fast {E d H W T C : ℂ} (hb : Half E T) (ht : ThreeRows d H W)
    (hf : FastProfile E d H T) (hc : FastFourth d H W C) : FastCase d H W C := by
  have hd : d = 7 := by rw [hf.1,hb.1]; norm_num
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · refine ⟨rfl,rfl,rfl,?_⟩
    unfold FastFourth at hc
    linear_combination hc/1980
  all_goals norm_num at hd

theorem linear {p : PressureProfiles} {y L : ℂ} (hb : Half (delta p) (Ccoef p))
    (ht : ThreeRows (dCoef p) (Hcoef p) (Wcoef p))
    (hf : TiltProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p) y)
    (hc : LinearRows p y L) : LinearCase p y L := by
  obtain ⟨hC,hM,hN⟩ := hc
  rw [hb.1] at hC hM hN
  refine ⟨?_,hM,hN⟩
  have hd := hf.1
  rcases hf.2 with ⟨rfl,_⟩|⟨rfl,_⟩
  · left
    rcases ht with ⟨h,_⟩|⟨h,h₁,h₂⟩|⟨h,_⟩
    · rw [h] at hd; norm_num at hd
    · refine ⟨rfl,h,h₁,h₂,?_⟩
      rw [h₁,h₂] at hC
      norm_num [linearC] at hC
      linear_combination hC/81
    rw [h] at hd; norm_num at hd
  right
  rcases ht with ⟨h,_⟩|⟨h,_⟩|⟨h,h₁,h₂⟩
  · rw [h] at hd; norm_num at hd
  · rw [h] at hd; norm_num at hd
  refine ⟨rfl,h,h₁,h₂,?_⟩
  rw [h₁,h₂] at hC
  norm_num [linearC] at hC
  linear_combination hC/339889

/-- Only the bounded pole is used to continue the P calculation. -/
structure Input {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    (v : Valuation (d.germField s) ℤᵐ⁰) (j : ℂ) : Prop where
  place : IsPlace v
  pole : 1 < v (d.coord s 0)
  hj : j^2 = -1
  tilt : HasLimit v (d.germX s) (j*d.profiles.n)
  speed : HasLimit v (d.coord s 2-d.germX s) (-j*d.profiles.n/2)
  bounded : v (d.coord s 3) ≤ 1
  b11 : d.profiles.b 1 1 = 0
  half : Half (delta d.profiles) (Ccoef d.profiles)

variable {d : PressureData} {S : Set ℝ} {s : ℝ}
  {v : Valuation (d.germField s) ℤᵐ⁰} {j : ℂ}

theorem extract (a : Orbit d S s) (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (h : BoundedInfinity v d.profiles (d.germX s) (d.coord s 2-d.germX s) (d.coord s 3))
    (hh : Half (delta d.profiles) (Ccoef d.profiles)) :
    ∃ j, Input a v j := by
  obtain ⟨_,_,hy,hb,j,hj,hx,hL⟩ := h
  rcases hL with ⟨hD,_⟩|⟨_,hL⟩
  · have he := hh.1
    unfold delta at he
    rw [hD] at he
    norm_num at he
  exact ⟨j,hv,hk,hj,hx,hL,hy,hb,hh⟩

end
end QS.PressurePlace.Pole.HalfSeries
