module

public import QS.Proofs.ClockCurveExclusionAngular
public import QS.Proofs.ClockCurveExclusionBranch
public import QS.Lib.ClockCurveExclusionOrder
public import QS.Lib.ClockSpinCommon
public import QS.Lib.ClockSpinEstimates
public import QS.Lib.ClockCurveExclusionSlowEnd
public import QS.Lib.ClockCurveExclusionMixedRate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The case with no early pair. Ordinary estimates and the remaining indicial calculations are
separated from compactness and the finite projections. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock Rational
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {r L : ℂ}

theorem Coeff.half_profile (hc : u.Coeff r L) (ha : u.NoEarly) (hg : u.g = -1/4) :
    u.D₀ = 11/12 ∧ u.d₀ = 25/12 ∧ L = 7/6 ∧
      96*(u.d.profiles.pp:ℂ) = 144*u.W-49 := by
  obtain ⟨hb,_,hd⟩ := hc.missing_second ha.2.1
  rw [hg] at hd
  have he : u.D₀ = 11/12 := by linear_combination -hd/3
  have ht := u.D₀_eq
  rw [u.Δ_eq,hg,hb] at ht
  have hf := not_ne_iff.mp (mt hc.first_ne.mp ha.1)
  rw [first,hg,he] at hf
  have hL : L = 7/6 := by linear_combination 2*hf
  refine ⟨he,by linear_combination ht - he,hL,?_⟩
  have hm := hc.m
  rw [correction,hg,he,hL] at hm
  linear_combination 16*hm/3

theorem FullAt.unforced_integral {p : EndPlace u} (hc : FullAt p r L)
    (ha : u.NoEarly) (hn : u.g = -1/4) : IntegralTop p r L := by
  by_contra hi
  obtain ⟨_,hd,hL,_⟩ := hc.toCoeff.half_profile ha hn
  obtain ⟨hm,hN,_⟩ := hc.half_test hn hi
  rw [hd,hL] at hm hN
  have he : (200:ℂ) = 0 := by linear_combination hN - 9*hm
  norm_num at he

/-- Compare order-two differences in Q and C. Only the common real constant of F is needed. -/
theorem NoEarly.order_two (ha : u.NoEarly) (he : u.Affine L)
    (hi : ∀ p : EndPlace u, ∃ r, FullAt p r L ∧ IntegralTop p r L) :
    ∃ B, conj B = B ∧ ∀ (p : EndPlace u) (r : ℂ), FullAt p r L →
      p.small (u.errF r B) := SpinJet.common ha he hi

theorem NoEarly.refine_all (ha : u.NoEarly) (he : u.Affine L) (hL : conj L = L)
    (hi : ∀ p : EndPlace u, ∃ r, FullAt p r L ∧ IntegralTop p r L) :
    ∃ B, conj B = B ∧ ∀ p : EndPlace u, ∃ r d, RefineAt p r L B d := by
  obtain ⟨B,hB,hf⟩ := ha.order_two he hi
  refine ⟨B,hB,fun p => ?_⟩
  obtain ⟨r,hc,ht⟩ := hi p
  obtain ⟨t,h⟩ := hc.expand
  have ht' : t ≠ 0 := fun hz => hc.ng (by rw [← h.spin,hz,zero_pow (by decide : 2 ≠ 0)])
  have hs := hf p r hc
  exact ⟨r,he.refine_at hL hB hc ht hs (h.next_F ht' hc.nr ht hs)⟩

theorem Full.filter (h : u.Full) (ha : u.NoEarly) (hk : u.NoPole)
    (ho : u.Clean) (hg : Ordinary u.z u.G) : False := by
  obtain ⟨r,L,hc⟩ := h (Classical.choice u.infinity)
  obtain ⟨h₁,h₂⟩ := hc.toCoeff.absent_real ha
  have hi (p : EndPlace u) : ∃ r, FullAt p r L ∧ IntegralTop p r L := by
    obtain ⟨s,hs⟩ := hc.toCoeff.absent_common ha h p
    refine ⟨s,hs,?_⟩
    by_cases hn : u.g = -1/4
    · exact hs.unforced_integral ha hn
    exact hs.nonresonant hn
  have hd := u.finite_ord ha.1
  have hj := affine h₁ h₂ ho hg (hd.mixed hk ho) hi
  obtain ⟨B,hB,ht⟩ := ha.refine_all hj h₂ hi
  have hc' : u.CrossLinear := by
    obtain ⟨x,hx,_⟩ := hj.E
    refine ⟨x,(1-L)/2*u.n^2/2,0,?_⟩
    rw [← hx,defectE,scaledF,f]
    simp only [map_div₀,map_mul,map_pow,map_zero,map_ofNat]
    have hn := two_ne
    field_simp
    ring
  have hs := full_spin h₁ h₂ hB ht
  have hb := (hc.toCoeff.missing_second ha.2.1).1
  obtain ⟨_,_,_,hm,he⟩ := hs.orbit ho (hs.rates ha.1 hb hc' hk ho hd)
  exact he.full_filter hm h₁ h₂ hc.toCoeff (hc.toCoeff.unforced ha)

def slow_v (u : Curve) := (28*u.W-91*u.d₀+620)/252

def slow_a (u : Curve) := -u.n^2/9

/-- At r=−2/3. The first lift fixes the profile. Riccati controls
the third tilt error. The order-two Q,C system forces reality. -/
theorem Slow.estimates (h : u.Slow) (hp : ∀ w : EndPlace u, w.o u.k < 0) :
    196*(u.d.profiles.b 2 0 : ℂ) = -(70*u.W+160*u.d₀-932) ∧
    ∃ B, u.SpinTop (-2/3) u.slow_a u.slow_v B := SpinJet.estimates h hp

theorem Slow.filter (h : u.Slow) (hk : u.NoPole) (ho : u.Clean)
    (hp : ∀ w : EndPlace u, w.o u.k < 0) : False := by
  obtain ⟨hb,B,ht⟩ := h.estimates hp
  have hd := u.finite_ord h.2.1.1
  have hc := ht.crossLinear ho (hd.mixed hk ho) hp
  obtain ⟨m,t,Z,_,he⟩ := ht.orbit ho (ht.rates h.2.1.1 h.1.1 hc hk ho hd)
  have hh : Low.Model u u.slow_a u.slow_v m t Z := ⟨he,by rw [slow_a]; ring⟩
  apply hh.excluded h hb
  rw [slow_v]
  ring

end

end QS.ClockCurve.Curve
