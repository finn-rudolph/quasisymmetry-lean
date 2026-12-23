module

public import QS.Proofs.PlaceMixtureResidual
public import QS.Proofs.PlaceMixtureQuarter
public import QS.Proofs.PlaceMixtureVariation
public import QS.Proofs.PlaceMixtureScales
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Interpretation of the fractional projection symbols in the
original field. Neither the order nor the scale is assumed integral. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Cross

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def vals (e : ℕ → ℂ) (j T A V Y p u : ℂ) (i : ℕ) :=
  if i = 9 then A else if i = 10 then V else if i = 11 then Y else
  if i = 13 then p else if i = 14 then u else if i = 17 then 1/240 else
  if i = 18 then T else if i = 19 then j else e i

def expIn (b : Bool) : ℂ := if b then 3/2 else 3/5
def expOut (b : Bool) : ℂ := if b then 5/2 else 6/5

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j T d s : ℂ} {b : Bool}

structure Stage (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F)
    (e : ℕ → ℂ) (j T d s : ℂ) (b : Bool) (u w f : F) : Prop where
  base : Spin.Common h v x p Y e j T .full
  ng : moduli b * T^2 = (-1:ℂ)
  lower : Frame h v k⁻¹ u 0 w 0 0 (expIn b)
  upper : Scales h v k⁻¹ u w f (expIn b) (expOut b) (if b then 1 else 0) (if b then 0 else 1)
  z4 : v (k⁻¹^4) < v f
  z4' : v (k⁻¹^4) < v w
  z : v (k⁻¹ - algebraMap ℂ F (if b then 1 else 0 : ℂ)*u) < v w
  tilt : Rep v u 0 w x ⟨j*e 2,2*(j*T),0,0⟩
  speed : Rep v u 0 w (p-x) ⟨-(j*e 2),(-7/6)*(j*T),0,j*e 2*d⟩
  spin : Rep v u 0 w (k⁻¹*Y) ⟨T,5/6*(T^2*(e 2)⁻¹),0,T*s⟩

namespace Stage

variable (l : Stage h v x p Y e j T d s b u w f)
include l

theorem pars (A V Z : ℂ) (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) :
    (profiles b i).val (vals e j T A V Z d s) = e i := by
  have hc := l.base.cubic
  have hg := l.ng
  have he := l.base.gap
  have hd := l.base.unit_d rfl
  rw [Spin.Case.shift] at hc
  rw [Spin.Case.speed,l.base.B0] at he
  unfold Spin.coef at hd
  have aux {a c g : ℂ} (ht : T^2 = g) (ha : a = 1/2 - 1 - 3*g)
      (hh : c = (58*g^2+8*g+1)/6) :
      e 27 = e 25+a ∧ e 28 = e 30+c := by
    rw [ht] at he hc
    exact ⟨by linear_combination he-ha,by linear_combination hc-hh⟩
  have hz : e 34 = 0 := by rw [l.base.rows.slot,l.base.H0,zero_mul]
  have hp : e 27 = e 25+(if b then 1/4 else 5/2) ∧ e 28 = e 30+(if b then 7/16 else 17/2) ∧
      e 37 = -2*e 25+(if b then 5/12 else -5/3) := by
    cases b
    · norm_num [moduli] at hg
      obtain ⟨h₁,h₂⟩ := aux (a := 5/2) (c := 17/2) hg (by norm_num) (by norm_num)
      rw [hg,h₁] at hd
      exact ⟨h₁,h₂,by norm_num; linear_combination hd/3⟩
    · norm_num [moduli] at hg
      have ht : T^2 = -1/4 := by linear_combination hg/4
      obtain ⟨h₁,h₂⟩ := aux (a := 1/4) (c := 7/16) ht (by norm_num) (by norm_num)
      rw [ht,h₁] at hd
      exact ⟨h₁,h₂,by norm_num; linear_combination 2*hd/3⟩
  unfold profiles
  split
  · subst i; simp [val,l.base.B0]
  split
  · subst i; rw [hp.1]; cases b <;> norm_num [val,frac,val_sc,vals]
  split
  · subst i; rw [hp.2.1]; cases b <;> norm_num [val,frac,val_sc,vals]
  split
  · subst i; simp [val,vals,l.base.sine]
  split
  · subst i; simp [val,l.base.H0]
  split
  · subst i; simp [val,hz]
  split
  · subst i; rw [hp.2.2]; cases b <;> norm_num [val,frac,val_sc,vals]
  simp only [val,vals]; split_ifs <;> first | omega | rfl

theorem legal (A V Z : ℂ) : Legal (vals e j T A V Z d s) (moduli b) :=
  ⟨l.base.rows.inv,by norm_num [vals],l.base.hj,fun _ => l.ng⟩

theorem input (A V Z : ℂ) :
    LiftJet.Model.Fit h x p Y (incoming b) (vals e j T A V Z d s) e (Variation v u 0 w) := by
  have hz : Variation v u 0 w k⁻¹ (Four.scalar 0) := by
    refine ⟨if b then 1 else 0,0,?_⟩
    simpa [Rep,vec,Four.scalar] using l.z
  have hs : (setup b).L.val (vals e j T A V Z d s) = expIn b := by
    cases b <;> norm_num [setup,expIn,frac,val_sc,val,vals]
  have hf : Frame h v k⁻¹ u 0 w 0 0 ((setup b).L.val (vals e j T A V Z d s)) :=
    hs.symm ▸ l.lower
  refine ⟨l.base.rows.motion,?_,fun i hi => Variation.of_rep
    (LiftJet.Spec.short l.base.rows.sz l.z4' i hi),l.pars A V Z,?_,?_,?_⟩
  · exact hf.action (setup b).L rfl hz
  · refine ⟨2*(j*T),0,?_⟩
    simpa [incoming,Spin.side,Spin.jn,J.atC,J.val_prod,val,vals] using l.tilt
  · refine ⟨(-7/6)*(j*T),0,?_⟩
    simpa [incoming,Spin.side,Spin.Case.r,Spin.jn,J.atC,J.val_prod,J.val_sum,val,vals] using l.speed
  · refine ⟨5/6*(T^2*(e 2)⁻¹),0,?_⟩
    simpa [incoming,Spin.side,J.atC,J.val_prod,val,vals] using l.spin

theorem projected : ∃ A V Z,
    Model.Fit h x p Y (chart b) (vals e j T A V Z d s) e
      (Test h v k⁻¹ u w f (expOut b)) := by
  obtain ⟨a,ha⟩ := l.upper.exists_coeff h x
  obtain ⟨c,hc⟩ := l.upper.exists_coeff h (p-x)
  obtain ⟨z,hz⟩ := l.upper.exists_coeff h (k⁻¹*Y)
  let A := a/(j*e 2)
  let V := c/(j*e 2)+A
  let Z := z/T
  let q := vals e j T A V Z d s
  have hn := l.base.nj
  have ht := l.base.ht
  have hi : e 3 = (e 2)⁻¹ := eq_inv_of_mul_eq_one_right l.base.rows.inv
  refine ⟨A,V,Z,l.base.rows.motion,?_,l.upper.short l.z4 l.z4',l.pars A V Z,?_,?_,?_⟩
  · have hs : Scales h v k⁻¹ u w f ((setup b).L.val q) ((setup b).R.val q)
        ((setup b).M.val q) ((setup b).N.val q) := by
      cases b <;> norm_num [setup,frac,val_sc,val,q,vals] <;> exact l.upper
    have hr : (setup b).R.val q = expOut b := by
      cases b <;> norm_num [setup,frac,val_sc,val,q,vals,expOut]
    change Spec.Action h k⁻¹ (setup b) q (Test h v k⁻¹ u w f (expOut b))
    rw [← hr]
    apply Spec.action hs
    have cut : Cut h v k⁻¹ f (expOut b) k⁻¹ :=
      Cut.eigen l.upper.nf (a := 1) (by
        rw [map_one,one_mul]
        have hd := (h.euler l.upper.place l.upper.nz
          ((ord_pos l.upper.nz).mpr l.upper.sz).ne' l.upper.nz).1
        rw [E,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hd])
        (by cases b <;> norm_num [expOut])
    rw [hr]
    have hu := l.z
    cases b <;> simp [Test,setup,J.atC,J.const,val] at hu ⊢ <;> exact ⟨hu,cut⟩
  · simp only [chart,pow_zero,one_mul,J.atC,Spin.jn]
    norm_num [Test,val_sc,val,vals,A,mul_div_cancel₀ _ hn]
    exact ⟨by simpa [Rep,vec,sub_sub] using l.tilt,ha⟩
  · simp only [chart,pow_zero,one_mul,J.atC,Spin.jn]
    norm_num [Test,frac,val_subF,val_sc,val,vals,V,mul_div_cancel₀ _ hn]
    exact ⟨by have h₀ := l.speed; unfold Rep at h₀; convert h₀ using 2; simp [vec]; ring,hc⟩
  · simp only [chart,J.atC]
    norm_num [Test,frac,val_sqF,val_sc,val,vals,Z,mul_div_cancel₀ _ ht,hi]
    exact ⟨by simpa [Rep,vec,sub_sub,add_assoc] using l.spin,hz⟩


end Stage
end
end QS.PressurePlace.LiftJet.Cross
