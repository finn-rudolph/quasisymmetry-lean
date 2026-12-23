module

public import QS.Proofs.AlgFastConicRows
public import QS.Lib.IndependentClockDimensionShellSystem
public import QS.Lib.IndependentClockDimensionDoublePoint
import Mathlib.Tactic.Ring

/-! Two uses of the same corrected rows. In the compact chart clear
the norm guard before retaining the homogeneous terms. In the regular
p chart the guard has weight −2. Both the top and the next layer
there agree with the rows of `IndependentClockDimension`. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ActiveClock ActiveClock.Polar ActiveClock.Packed IndependentClock IndependentClock.Shell
  IndependentClock.Pole.Formula IndependentClock.Pole.Formula.Term

def extra := [31,32,33,34,38]
def rates := ratesState ++ extra
def piv := pivotState ++ extra
def quad := quadState ++ extra

theorem spin_ok : Verified fullB 2 3 rates (times (c 288) Shell.angular) :=
  verified (by decide +kernel)

def pressure := Packed.times fullM (Packed.v 43)

-- Three norm reductions on the full pressure row with its two jet substitutions.
set_option maxHeartbeats 2400000 in
theorem pressure_ok : Verified pressure 3 4 quad Shell.reduced :=
  verified (by decide +kernel)

def matchesLayers (p q : Packed) (d : ℕ) (is : List ℕ) :=
  uses p is && Pole.Double.test d p &&
  check (Pole.layer p d) (Pole.layer q d) &&
  check (Pole.layer p (d-1)) (Pole.layer q (d-1))

theorem spin_layers : matchesLayers fullB B 3 rates = true := by decide +kernel
theorem pressure_layers : matchesLayers fullM M 6 quad = true := by decide +kernel

end

/-! Specialize the four identities even if the normalized norm cancels.
Separate the algebraic identities from the differential law to allow
a scalar extension for the weight-two coordinate. The proof adapts
`IndependentClockDimensionShellMembership` and `IndependentClockDimensionShellRows`. -/

noncomputable section

open ActiveClock ActiveClock.Polar ActiveClock.Packed IndependentClock IndependentClock.Shell
  IndependentClock.Pole.Formula

variable {K S : Type*} [Field K] [CommRing S] {R : Subring K}
  {q : Packed} {f : Term} {k d : ℕ} {is : List ℕ} {e : R}
  {y : ℕ → R} {x : ℕ → K} {D : Derivation ℤ K K} {π : R →+* S}

structure Identities (x : ℕ → K) : Prop where
  guard : 24*x 43*(x 5^2+x 12^2) = 1
  curv : x 0*x 1 = 1
  rad : val x L = x 44
  spin : val x fullB = x 45
  tan : val x DL = x 46
  row : val x fullM = 0

theorem Orbit20.identities (h : Orbit20 x D) : Identities x :=
  ⟨h.guard,h.model.guard_k,h.L_val L_ok,h.B_val fullB_ok,h.DL_val,h.M_eq⟩

namespace Identities

theorem map {F : Type*} [Field F] (h : Identities x) (g : K →+* F) :
    Identities (g ∘ x) := by
  have he (p : Packed) : val (g ∘ x) p = g (val x p) :=
    (PressureRowModel.map_eval g x p.terms).symm
  refine ⟨?_,?_,by rw [he,h.rad];rfl,by rw [he,h.spin];rfl,by rw [he,h.tan];rfl,
    by rw [he,h.row,map_zero]⟩
  · simpa only [Function.comp_apply,map_mul,map_add,map_pow,map_one,map_ofNat] using congrArg g h.guard
  simpa only [Function.comp_apply,map_mul,map_one] using congrArg g h.curv

section

variable (w : Verified q k d is f) (h : Identities x)
include w h

private theorem identity (l : Lift e x y is) :
    (24:K)^k*(e.val^d*val x q) = (scaledVal e y d (lower q k)).val := by
  rw [← scaled_val l w.test,lower_val h.guard _ _ w.ok,mul_left_comm]

private theorem mem [CharZero K] (hc : (24:K)⁻¹ ∈ R)
    (hm : Contains R (point e.val x) is) : e.val^d*val x q ∈ R := by
  obtain ⟨y,hy⟩ := lift_of hm
  have hh := identity w h hy
  have ha := R.mul_mem (pow_mem hc k) (scaledVal e y d (lower q k)).property
  rw [← hh,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num : (24:K) ≠ 0))] at ha
  exact ha

private theorem at_zero (l : Lift e x y is) (g : Kill π e y)
    {u : R} (hu : u.val = e.val^d*val x q) :
    (24:S)^k*π u = value (π ∘ y) f := by
  have hh : (24:R)^k*u = scaledVal e y d (lower q k) := by
    apply Subtype.ext
    rw [Subring.coe_mul,Subring.coe_pow,hu,
      show (24:R).val = (24:K) from map_ofNat R.subtype 24]
    exact identity w h l
  have he := congrArg π hh
  rw [map_mul,map_pow,map_ofNat,collapse g w.test,Packed.check_eq _ w.check] at he
  exact he.trans (sound _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w.check).1).2)

end

theorem rates_quad : ∀ i ∈ rates, i ∈ quad := by decide +kernel

theorem extend [CharZero K] (h : Identities x) (hc : (24:K)⁻¹ ∈ R)
    (hm : Contains R (point e.val x) rates) : Contains R (point e.val x) quad := by
  have h₀ : Contains R (point e.val x) ratesState :=
    fun i hi => hm i (List.mem_append_left _ hi)
  have hp : Contains R (point e.val x) pivotState := by
    intro j hj
    simp only [pivotState,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with (rfl|rfl)|hj
    · have hh := mem radial_ok h hc h₀
      rw [h.rad] at hh
      exact hh
    · have hh := mem spin_ok h hc hm
      rw [h.spin] at hh
      exact hh
    exact h₀ _ hj
  intro j hj
  rcases List.mem_append.mp hj with hj|hj
  · rcases List.mem_cons.mp hj with rfl|hj
    · have hh := mem tangent_ok h hc hp
      rw [h.tan] at hh
      exact hh
    exact hp _ hj
  exact hm _ (List.mem_append_right _ hj)

private theorem doubled {a z : S} {m : ℕ} (hu : IsUnit (m:S))
    (h : ((m:S)*2)*a = (m:S)*z) : 2*a = z := by
  rw [mul_assoc] at h
  exact hu.mul_left_cancel h

theorem equations (h : Identities x) (l : Lift e x y quad) (g : Kill π e y)
    (hn : Numeric S) : Equations (π ∘ y) := by
  have lp : Lift e x y pivotState := fun j hj => l _ (List.mem_append_left _ (List.mem_cons_of_mem _ hj))
  have lr' : Lift e x y rates := fun j hj => l _ (rates_quad j hj)
  have lr : Lift e x y ratesState := fun j hj => lp _ (List.mem_append_right _ hj)
  have hr := at_zero radial_ok h lr g (u := y 44) (by rw [h.rad];exact l 44 (by decide))
  have hb := at_zero spin_ok h lr' g (u := y 45) (by rw [h.spin];exact l 45 (by decide))
  have hd := at_zero tangent_ok h lp g (u := y 46) (by rw [h.tan];exact l 46 (by decide))
  have hm := at_zero pressure_ok h l g (u := 0) (by
    have hz : Gives x pressure (0*x 43) := (show Gives x fullM 0 from fun _ => h.row).mul (Packed.var x 43)
    rw [hz (pressure_ok.ok 0 (by decide)),zero_mul,mul_zero]; rfl)
  have ha : 2*π (y 44) = value (π ∘ y) Shell.radial := by
    apply doubled (hn 12 (by decide))
    norm_num [value] at hr ⊢
    exact hr
  have hw : 2*π (y 45) = value (π ∘ y) angular := by
    apply doubled (hn 288 (by decide))
    norm_num [value] at hb ⊢
    exact hb
  have hu : 2*π (y 46) = value (π ∘ y) tangent := by
    apply doubled (hn 12 (by decide))
    norm_num [value] at hd ⊢
    exact hd
  refine ⟨ha,hw,hu,?_⟩
  have h₀ : y 0*y 1 = 1 := by
    apply Subtype.ext
    rw [Subring.coe_mul,l 0 (by decide),l 1 (by decide)]
    simpa [point,order,Pole.up,grade] using h.curv
  have hi : IsUnit (π (y 1)) := (isUnit_iff_exists_inv.mpr
    ⟨y 0,(mul_comm _ _).trans h₀⟩).map π
  have he (j : ℕ) (v : Term) (hj : 2*π (y j) = value (π ∘ y) v) :
      value (π ∘ y) (offset j v) = 0 := by simp [offset,value,hj]
  rw [map_zero,mul_zero] at hm
  simp only [Shell.reduced,add,mul,value,he 44 _ ha,he 45 _ hw,he 46 _ hu,mul_zero,add_zero,
    Function.comp_apply] at hm
  have h₁ := (hi.pow 2).mul_right_eq_zero.mp hm.symm
  apply (hn 3456 (by decide)).mul_right_eq_zero.mp
  simpa using h₁

end Identities

end

end QS.Conic20
