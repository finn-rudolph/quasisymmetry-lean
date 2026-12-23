module

public import QS.Proofs.AlgFastBranchConormal
public import QS.Proofs.AlgFastBranchLinear
public import QS.Proofs.AlgFastBranchCenter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A signed chart carrying an angular curve produces a fast frame. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Coordinates

open Pressure LaurentSeries

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {d : PressureData} {s : ℝ} {w : Coordinates A} {δ : Derivation ℂ A A}

structure Lift (d : PressureData) (s : ℝ) (w : Coordinates A) (δ : Derivation ℂ A A) where
  ι : A →ₐ[ℂ] Germ
  inj : Function.Injective ι
  j : ℂ
  sign : j^2 = -1
  r : ι w.r * taylorAt d.k s = taylorAt d.pD s
  c : ι w.c * taylorAt d.pD s = 1
  x : ι w.x = ι w.c * taylorAt d.x s
  t : ι w.t = algebraMap ℂ Germ j * ι w.c * taylorAt d.Yc s
  deriv : ∀ u, ι (δ u) = ι w.c * derivative ℂ (ι u)

namespace Center

variable (u : w.Center δ) (f : Lift d s w δ) (h : w.Flow δ) (ht : Two A)

def κ : ℂ := -4 * u.χ w.r

theorem constant : u.κ * u.χ w.r = 1 := by
  unfold κ
  linear_combination u.val.sq

theorem square : u.κ^2 = -4 := by
  unfold κ
  linear_combination -4*u.val.sq

theorem angular_sign : -f.j * u.κ ≠ 0 := by
  apply mul_ne_zero
  · apply neg_ne_zero.mpr
    intro e
    have he := f.sign
    rw [e] at he
    norm_num at he
  intro e
  have he := u.constant
  rw [e,zero_mul] at he
  exact zero_ne_one he

theorem parameter (a : ℂ) :
    (u.fixed h ht).D (algebraMap ℂ A a * w.r * w.c) = algebraMap ℂ A a * w.r * w.c := by
  change -w.i * δ _ = _
  rw [δ.leibniz,δ.leibniz,δ.map_algebraMap,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,h.dr,h.dc]
  linear_combination (algebraMap ℂ A a * w.r * w.c)*w.inv

def model : Model d s A where
  p := u.fixed h ht
  ι := f.ι
  inj := f.inj
  z := algebraMap ℂ A u.κ * w.r * w.c
  X := algebraMap ℂ A u.κ * w.r * w.x
  V := algebraMap ℂ A u.κ * w.r * (1-w.x)
  U := algebraMap ℂ A (-f.j * u.κ) * w.r * w.t
  κ := u.κ
  sq := u.square
  k := by
    simp only [map_mul,f.ι.commutes]
    linear_combination (algebraMap ℂ Germ u.κ * f.ι w.c)*f.r + (algebraMap ℂ Germ u.κ)*f.c
  x := by simp only [map_mul,f.x,mul_assoc]
  speed := by
    simp only [map_mul,map_add,map_sub,map_one]
    linear_combination (f.ι (algebraMap ℂ A u.κ) * f.ι w.r)*f.c
  normal := by
    have hj : algebraMap ℂ Germ f.j ^ 2 = -1 := by rw [← map_pow,f.sign,map_neg,map_one]
    simp only [map_mul,f.ι.commutes,map_neg,f.t]
    linear_combination (algebraMap ℂ Germ u.κ * f.ι w.r * f.ι w.c * taylorAt d.Yc s)*hj
  parameter := u.parameter h ht _
  scale := by
    intro a
    have hi := congrArg f.ι w.inv
    rw [map_mul,map_sub,map_one] at hi
    change _ = _ * f.ι (-w.i * δ a)
    simp only [map_mul,map_sub,map_one,map_neg,f.deriv]
    linear_combination -(f.ι (algebraMap ℂ A u.κ) * f.ι w.r * f.ι w.c * derivative ℂ (f.ι a))*hi
  center := by
    refine ⟨?_,?_,?_⟩
    · change u.χ _ = 0
      rw [map_mul,u.val.x,mul_zero]
    · change u.χ _ = 0
      rw [map_sub,map_one,map_mul,map_sub,map_one,u.val.x,sub_zero,mul_one,map_mul,
        u.χ.commutes]
      exact sub_eq_zero.mpr u.constant
    · change u.χ _ = 0
      rw [map_mul,u.val.t,mul_zero]

include u f h ht in
theorem finish [IsDomain A] : HasFrame d s := by
  let _ := w.finite
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  apply (u.model f h ht).complete
  · exact ht.surface _
  · exact (u.linear h ht).positive
  · exact u.boundary h ht _ (u.angular_sign f) (u.P.mul_mem_left _ u.c)

end Center

theorem construct [IsDomain A] (f : Lift d s w δ) (h : w.Flow δ) (ht : Two A)
    (curve : w.Section δ K) : HasFrame d s := by
  let _ := w.finite
  obtain ⟨u⟩ := curve.center
  exact u.finish f h ht

end

end QS.ParticularAlg.Fast.Branch.Coordinates
