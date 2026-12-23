module

public import QS.Proofs.MixedArcSecondPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two identities in the residue field impose an incompatible degree at m infinity. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

def quadRemainder (c : Profile) (m u x : K) : K :=
  9*algebraMap ℝ K (c.higher 1 3)*m^2 + algebraMap ℝ K (6*c.higher 2 2-3*c.P*c.e+2*c.e)*m +
  3*algebraMap ℝ K (c.higher 3 1) - 4*algebraMap ℝ K c.e*m*u - 16*u^2*x - 16*u*x

structure HalfBalance (D : K → K) (c : Profile) (m x h f u : K) : Prop where
  dm : D m = 1
  du : D u = -(x+algebraMap ℝ K c.e*m)/2-2*x*u
  shear : u = 0 ∨ (D u = 2*u*h ∧ D h-3*D x+h^2-9*x^2=2*algebraMap ℝ K c.e)
  solve : 3*algebraMap ℝ K c.e*f-12*algebraMap ℝ K (c.higher 0 4)*m^3 = quadRemainder c m u x
  df : D f = -(algebraMap ℝ K c.a₃)/2-3*algebraMap ℝ K c.e*m^2/2

namespace HalfBalance

variable {D : K → K} {c : Profile} {I m x h f u : K} {v : Place K}
    (s : HalfBalance v.D c m x h f u)
    (he : c.e ≠ 0) (ht : v.θ = -1)
    (hm : v.Exact m (-1)) (mx : x ∈ v.L) (mh : h ∈ v.L) (mu : u ∈ v.L)

include s he ht mx mh mu

theorem ordinary (hn : u ≠ 0) : v.Exact x 0 := by
  obtain ⟨hu,hs⟩ := s.shear.resolve_left hn
  have hu' := (v.exact_ord hn).bound.deriv mu
  rw [hu] at hu'
  have hh := (hu'.cancel ((v.num 2).mul (v.exact_ord hn))).mono (q := 1) (by linarith)
  have hl := ((hh.deriv mh).small (q := 0) (by linarith)).add
    ((hh.pow 2).small (by push_cast; linarith))
  have hr : v.Exact (2*algebraMap ℝ K c.e) 0 := by simpa using (v.num 2).mul (v.real_ne he)
  rcases v.cases_bound x 0 with hx|⟨r,hx,hr'⟩
  · rcases hx.cases with hx|hx
    · refine False.elim (hr.absurd ?_)
      convert (hl.sub (((v.num 3).bound.mul (hx.bound.deriv mx)).small (by linarith))).sub
        (((v.num 9).bound.mulS (hx.mul hx.bound)).mono (by norm_num)) using 1
      linear_combination -hs
    exact hx
  have hxx : v.Exact (9*x^2) (2*r) := by simpa using (v.num 9).mul (hx.pow 2)
  refine False.elim (hxx.absurd ?_)
  convert (((hl.mono (q := 2*r) (by linarith)).sub (hr.bound.small (by linarith))).sub
    (((v.num 3).bound.mul (hx.bound.deriv mx)).small (by linarith))) using 1
  linear_combination -hs

include hm

theorem bound : v.Bound (quadRemainder c m u x) (-2) := by
  have hh := ((((v.num 9).bound.mul (v.real (c.higher 1 3))).mul (hm.bound.pow 2)).mono
    (q := -2) (by norm_num)).add
    (((v.real (6*c.higher 2 2-3*c.P*c.e+2*c.e)).mul hm.bound).mono (by norm_num))
  have h0 := hh.add (((v.num 3).bound.mul (v.real (c.higher 3 1))).mono (by norm_num))
  by_cases hz : u=0
  · simpa [quadRemainder,hz] using h0
  have hx := s.ordinary he ht mx mh mu hz
  have hu : v.Bound u (-1) := by
    rcases v.cases_bound u (-1) with hb|⟨r,hr,hr'⟩
    · exact hb
    have h1 := (hx.bound.mono (q := -1) (by norm_num)).add
      (((v.real c.e).mul hm.bound).mono (by norm_num))
    have h2 := (h1.neg.div (v.num 2)).small (q := r) (by linarith)
    have h3 := (hr.bound.deriv mu).small (q := r) (by linarith)
    have h4 := ((v.num 2).mul hx).mul hr
    rw [zero_add,zero_add] at h4
    refine False.elim (h4.absurd ?_)
    rw [s.du] at h3
    simpa using h2.sub h3
  exact ((h0.sub (((((v.num 4).bound.mul (v.real c.e)).mul hm.bound).mul hu).mono
    (by norm_num))).sub ((((v.num 16).bound.mul (hu.pow 2)).mul hx.bound).mono (by norm_num))).sub
    ((((v.num 16).bound.mul hu).mul hx.bound).mono (by norm_num))

end HalfBalance

end
end QS.RankMixed.MixedArc
