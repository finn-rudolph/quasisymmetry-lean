module

public import QS.Proofs.AlgSecondarySection
public import QS.Proofs.TransverseCenterRightInput
import QS.Proofs.AlgStarN
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The right site of `ParticularAlgebraicity`. The logarithmic laws make M vanish below
index ten and N below index eight. Retain the resonant coefficient
of N in both following equations. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right

open QS.ParticularAlg.Fast.Branch.Signed
open StarSeries NRow PowerSeries

noncomputable section

variable {K : Type} [Field K]

structure Transport (i : Input K) : Prop where
  model : Model i.d i.h (coeff 2 i.x) (coeff 2 i.y) (coeff 6 i.t) i.state
  m : coeff 6 i.M = 0
  next : 2*coeff 12 i.M = coeff 2 (mRate.val i.state)*coeff 10 i.M
  five : 2*coeff 10 i.residual = coeff 2 (nRate.val i.state)*coeff 8 i.residual
  six : 4*coeff 12 i.residual = coeff 2 (nRate.val i.state)*coeff 10 i.residual +
    coeff 4 (nRate.val i.state)*coeff 8 i.residual
  pole : coeff 2 i.x ≠ 0 → coeff 6 i.t ≠ 0 → i.M = 0

private theorem early [CharZero K] (r p : PowerSeries K) (m : ℕ)
    (e : euler p = r*p) (c : coeff 0 r = (m:K)) :
    ∀ n < m, coeff n p = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lt
    have t := congrArg (coeff n) e
    rw [euler,coeff_mk,coeff_mul,Finset.sum_eq_single_of_mem (0,n)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))] at t
    · rw [c] at t
      exact (mul_eq_zero.mp (show ((n:K)-m)*coeff n p = 0 by rw [sub_mul,t,sub_self])).resolve_left
        (sub_ne_zero.mpr (Nat.cast_injective.ne lt.ne))
    rintro ⟨i,j⟩ hij ne
    have s : i+j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have l : j < n := by
      by_contra! h
      exact ne (Prod.ext (by change i = 0; omega) (by change j = n; omega))
    exact mul_eq_zero_of_right _ (ih _ l (l.trans lt))

private theorem transported [CharZero K] (r p : PowerSeries K)
    (e : euler p = r*p) (c : coeff 0 r = 8)
    (a : coeff 1 r = 0) (b : coeff 3 r = 0) :
    2*coeff 10 p = coeff 2 r*coeff 8 p ∧
    4*coeff 12 p = coeff 2 r*coeff 10 p+coeff 4 r*coeff 8 p := by
  have low := early r p 8 e (by simpa using c)
  have f := congrArg (coeff 10) e
  have g := congrArg (coeff 12) e
  have s : Finset.HasAntidiagonal.antidiagonal (10:ℕ) =
      {(0,10),(1,9),(2,8),(3,7),(4,6),(5,5),(6,4),(7,3),(8,2),(9,1),(10,0)} := rfl
  have t : Finset.HasAntidiagonal.antidiagonal (12:ℕ) =
      {(0,12),(1,11),(2,10),(3,9),(4,8),(5,7),(6,6),(7,5),(8,4),(9,3),
       (10,2),(11,1),(12,0)} := rfl
  rw [euler,coeff_mk,coeff_mul,s] at f
  rw [euler,coeff_mk,coeff_mul,t] at g
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,low,a,b,c,
    mul_zero,zero_mul,add_zero,zero_add,Nat.cast_ofNat] at f g
  exact ⟨by linear_combination f,by linear_combination g⟩

theorem transport [Algebra ℂ K] (i : Input K) (f : i.Flow)
    (center : ∀ j, coeff 0 (i.state j) = origin i.d i.h j)
    (m : euler i.M = (4-i.x-2*i.a-4*i.L)*i.M)
    (n : euler i.residual = (5*i.b*i.t-7*i.a)*i.residual)
    (odd : coeff 11 i.M = 0)
    (a : coeff 1 (nRate.val i.state) = 0) (b : coeff 3 (nRate.val i.state) = 0)
    (pole : coeff 2 i.x ≠ 0 → coeff 6 i.t ≠ 0 → i.M = 0) : Transport i := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  rw [← i.mRate_val] at m
  rw [← i.nRate_val] at n
  have mc : coeff 0 (mRate.val i.state) = 10 := by
    rw [QS.PressurePlace.SeriesJet.val_center _ center]
    norm_num [origin,args,mRate,sc,QS.PressurePlace.Formula.val]
  have nc : coeff 0 (nRate.val i.state) = 8 := by
    rw [QS.PressurePlace.SeriesJet.val_center _ center]
    norm_num [origin,args,nRate,sc,QS.PressurePlace.Formula.val]
  have low := early _ _ 10 m (by simpa using mc)
  obtain ⟨five,six⟩ := transported _ _ n nc a b
  refine ⟨⟨center,?_,⟨rfl,rfl,rfl⟩,low 2 (by decide),?_⟩,low 6 (by decide),
    following _ _ m mc low odd,five,six,pole⟩
  · intro j hj l hl _
    match j with
    | 6 | _+7 => simp [Input.state,args,coeff_C,hl.ne']
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
  intro j hj k _
  rw [f.velocity_val j hj,show (32 : PowerSeries K) = C (32:K) by rw [map_ofNat],
    coeff_C_mul,euler,coeff_mk]; ring

end
end QS.RankTransverse.V.Fast.Angle.Right

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open StarSeries QS.RankTransverse.V.Fast.Angle.Right

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {d : PressureData} {J : Set ℝ} {s : ℝ}
  {h : Chart d J s} {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ}
  {f : u.Regular} (p : Path f χ (residual d s) K)

theorem right_transport (g : u.Side χ 3) : Transport p.sectionInput := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨W,_,hW,_⟩ := pole_exists f _ (m_row h)
  have he := p.section_pressure W hW
  have odd := p.trace.right_odd g.angular f.angular_rules
  have rate (j : ℕ) (hj : Odd j) : PowerSeries.coeff j (nRate.val p.sectionInput.state) = 0 := by
    have e := odd j hj (5*u.b₀*u.t₀-7*u.a₀)
    rw [p.sectionInput.nRate_val]
    simp only [QS.RankTransverse.V.Fast.Angle.Chart.Trace.coeff,trace,
      sub_image,map_mul,map_ofNat] at e
    exact e
  refine transport _ p.section_flow ?_ p.section_m
    (p.section_n (by rw [g.t]; norm_num) (p.n_reduced p.section_flow)) ?_
    (rate 1 (by decide)) (rate 3 (by decide)) ?_
  · intro j
    have zero (z : u.horizon) : PowerSeries.coeff 0 (p.φ z) = algebraMap ℂ K (χ z) := p.value _
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 =>
      norm_num [Input.state,origin,args,sectionInput,zero,g.x,g.t,g.a,g.b,g.s,g.y,
        map_ofNat,PowerSeries.coeff_C]
  · have eq := congrArg (PowerSeries.coeff 11) he
    have hw : PowerSeries.coeff 11 (p.φ W) = 0 := odd 11 (by decide) W
    rw [map_add,map_zero,show (4:PowerSeries K) = PowerSeries.C (4:K) by rw [map_ofNat],
      show (3:PowerSeries K) = PowerSeries.C (3:K) by rw [map_ofNat],
      PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,hw,mul_zero,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  intro x t
  have hw := p.side_pole g (p.nonzero (a := u.x₀) (n := 2) x) (by decide : 0 < 6) t W hW
  rw [hw,map_zero,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (pos 3 (by decide))

end
end QS.ParticularAlg.Fast.Branch.Signed.Path
