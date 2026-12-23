module

public import QS.Lib.IndependentClockExclusionFirstValue
public import QS.Lib.IndependentClockExclusionEulerPlace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! First fibre of the slow branch. Choose the clock sign so that
the tilt residue is different from −1. This works before choosing
the second order. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock ActiveClock.LogOrder MomentField LaurentSeries TaylorField

noncomputable section

structure Fibre (u : Site) where
  slow : u.Slow
  spin : OrdGe u.o u.Y (-1)
  r : Bool
  D : Derivation ℤ u.Res u.Res
  law : ∀ x, D (u.red x) = u.red (slow.diff r x)
  sign : u.ρ (u.X r)+1 ≠ 0

variable {u : Site}

theorem Slow.good_X (h : u.Slow) (r : Bool) : u.Good (u.X r) :=
  ⟨div_mem u.xm (C_mem _ _),(u.ho.ge_div h.tilt (u.rate_ne r)).mono
    (by rw [u.unit (y := u.rate r) (C_mem _ _) (u.rate_ne r),sub_zero])⟩

theorem Slow.fibre (h : u.Slow) (hy : OrdGe u.o u.Y (-1)) : Nonempty (Fibre u) := by
  let := u.residue_char
  have he : ∃ r, u.ρ (u.X r)+1 ≠ 0 := by
    by_contra! hf
    have hm := (h.good_X false).sum (h.good_X true)
    have hz : u.X false + u.X true = 0 := by
      change u.x/c (Complex.I*u.N) + u.x/c (-Complex.I*u.N) = 0
      have hn : c (Complex.I*u.N) ≠ 0 := u.rate_ne false
      rw [neg_mul,map_neg]
      field_simp [hn]
      ring
    rw [hz,u.ρ_zero,eq_neg_of_add_eq_zero_left (hf false),
      eq_neg_of_add_eq_zero_left (hf true)] at hm
    norm_num at hm
  obtain ⟨r,hr⟩ := he
  obtain ⟨D,hD⟩ := h.residueD r
  exact ⟨⟨h,hy,r,D,hD,hr⟩⟩

namespace Fibre

variable (f : Fibre u)

def x := u.ρ (u.X f.r)
def v := u.ρ (u.U f.r)
def y (_ : Fibre u) := u.ρ u.T
def t := u.ρ (u.clock f.r)

theorem x_good : u.Good (u.X f.r) := f.slow.good_X f.r
theorem v_good : u.Good (u.U f.r) :=
  ⟨div_mem u.pm (C_mem _ _),(u.slow_bound f.slow f.spin f.r).2.1⟩
include f in
theorem y_good : u.Good u.T := ⟨div_mem u.ym u.state_k,(u.slow_bound f.slow f.spin f.r).2.2⟩

theorem t_ne : f.t ≠ 0 := (u.clock_unit f.r).res_ne

theorem diff {a : Ser} (ha : u.Good a) :
    f.D (u.ρ a) = u.ρ (u.normalized f.r a) := by
  have hh : u.Good (u.normalized f.r a) :=
    ⟨div_mem (u.regular _ ha.1) (C_mem _ _),f.slow.reg f.r ha.1 ha.2⟩
  rw [ha.value,hh.value,f.law]
  rfl

theorem t_D : f.D f.t = f.t := by
  rw [t,f.diff (u.clock_unit f.r).good,u.normalized_clock]

theorem c_D (z : ℂ) : f.D (u.constant z) = 0 := by
  rw [← u.ρ_c,f.diff (u.good_base (C_mem _ _)),normalized,
    show derivative ℂ (c z) = 0 from derivative_C _,zero_div,u.ρ_zero]

theorem x_D : f.D f.x = f.x^2-1 := by
  have hi : OrdGe u.o u.H 1 := .of_eq (by rw [H,u.ho.inv u.kn,u.ok,neg_neg])
  have hh := u.ho.ge_div (u.ho.ge_mul (u.ho.ge_mul (u.bounded (ofNat_mem _ 2)) hi)
    f.y_good.2) u.nz
  have hr : Higher u.o (u.H^4-2*u.H*u.T/u.n) 0 :=
    Higher.of_ge (u.ho.ge_sub ((u.ho.ge_pow hi 4).mono (show (1:ℚ) ≤ _ by norm_num))
      (hh.mono (by rw [u.no]; norm_num))) (by norm_num)
  have hm : u.H ∈ u.E := inv_mem u.state_k
  have hg : u.Good (u.H^4-2*u.H*u.T/u.n) :=
    ⟨sub_mem (pow_mem hm _) (div_mem (mul_mem (mul_mem (ofNat_mem _ _) hm)
      f.y_good.1) (C_mem _ _)),hr.ge⟩
  have hk := f.x_good
  have h₁ := u.good_base (one_mem u.F)
  rw [x,f.diff hk,u.normalized_X,add_sub_assoc,sq,sq,
    ((hk.mul hk).sub h₁).sum hg,hg.zero.mpr hr,add_zero,(hk.mul hk).minus h₁,
    hk.prod hk,u.ρ_one]

end Fibre
end
end QS.ClockExclusion.Site
