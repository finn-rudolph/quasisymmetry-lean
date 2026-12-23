module

public import QS.Proofs.PlaceMixtureLinear
public import QS.Proofs.PlaceTiltLiftBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The second-order linear pole in K and P. We need the value of
the spin here, as well as both compatibility equations. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Mix

open Pole Formula Cert Face Rows Bounded
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A r : ℂ} {t : Triple ℂ}

structure Data (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F)
    (e : ℕ → ℂ) (A r : ℂ) (t : Triple ℂ) : Prop where
  hy : casesY (A^2)
  hb : e 26 = 0
  hs : r = spin e (A^2)
  lim : HasLimit v Y r
  chart : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) A 0 ⟨0,0,r⟩ nil t 2 0 1 0

def args (e : ℕ → ℂ) (A r : ℂ) (t : Triple ℂ) :=
  point e A 0 2 ⟨0,0,r⟩ nil t

theorem Data.eqs (l : Data h v x p Y e A r t) :
    (atTwo.row 4 leanM).val (args e A r t) = 0 ∧
    (atTwo.row 7 fullN).val (args e A r t) = 0 := by
  have hc := l.chart
  have hfit : Model.Fit h x p Y atTwo (args e A r t) e (Rep v k⁻¹ 0 (k⁻¹^2)) := by
    refine hc.fit (by norm_num [val]) (by simp [val]) (by simp [val]) (by simp [val])
      rfl (by simp [val]) ?_ rfl rfl (params_zero hc.src l.hb)
    simp [Triple.atC,spinCol,val,args,point]
  exact ⟨hfit.vanish m_bound hc.src.m,hfit.vanish n_bound hc.src.n⟩

theorem jets (l : Base h v x p Y e A 0) (hy : casesY (A^2)) :
    ∃ r t, Data h v x p Y e A r t := by
  have hf : Free h v x p Y e A 0 := free hy
  obtain ⟨⟨a,b,r⟩,h₁⟩ := levelOne l hf
  obtain ⟨hb,ha,hv⟩ := first_compat hy h₁
  change a = 0 at ha
  change b = 0 at hv
  subst a b
  obtain ⟨t,h₂⟩ := levelTwo h₁ hf
  refine ⟨r,t,hy,hb,spin_value hy hb h₁,?_,h₂⟩
  have hu := (read h₁.frame.nf).mpr h₁.spin
  simpa [base,div_eq_inv_mul,← mul_assoc,l.motion.nk] using hu

theorem line_c (l : Data h v x p Y e A r t) :
    linearC (A^2) (e 27-e 25) (e 32/e 2) (e 2*e 35)
      (3*e 25+4*e 30) (e 2*r) := by
  have hs := l.hs
  have hn := l.chart.src.motion.nn
  unfold linearC
  unfold spin spinValue at hs
  split_ifs at hs ⊢ <;> dsimp only at hs <;> rw [eq_div_iff (by simp [hn])] at hs <;>
    field_simp <;> linear_combination hs

theorem at_orbit {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    {v : Valuation (d.germField s) ℤᵐ⁰} {y : ℂ} (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (hl : Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2-d.germX s) (d.coord s 3) y) :
    ∃ A r t, A^2 = y ∧
      Data a.curve v (d.germX s) (d.coord s 2) (d.coord s 3) (Lift.coefficients d s) A r t := by
  obtain ⟨hp,hu,A,rfl,hx,hL⟩ := hl
  have hy : casesY (A^2) := hp.2.imp And.left And.left
  have ha : A ≠ 0 := by intro hh; subst A; rcases hy with hy|hy <;> norm_num at hy
  rw [div_eq_inv_mul] at hx hL
  have hr : HasLimit v ((d.coord s 0)⁻¹*d.coord s 3) 0 :=
    limit_zero.mpr (by rw [← div_eq_inv_mul]; exact small_of_reg_div_pole hu hk)
  obtain ⟨r,t,ht⟩ := jets (base_of_orbit a hv hk ha hx hL hr) hy
  exact ⟨A,r,t,rfl,ht⟩

end
end QS.PressurePlace.LiftJet.Line.Mix
