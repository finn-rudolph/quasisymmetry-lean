module

public import QS.Proofs.TransverseCenterProducts
public import QS.Proofs.TransverseCenterOdd
public import QS.Proofs.TransverseCenterRightVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The finite input at the right site. Keep the pressure equation
differentiated at order ten, while the actual second residual
vanishes through order twelve. Only six even slots are needed. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg.Fast.Branch.Signed
open StarSeries NRow PowerSeries

noncomputable section

namespace Right

variable {K : Type} [Field K]

structure Tests (i : Input K) : Prop where
  model : Model i.d i.h (coeff 2 i.x) (coeff 2 i.y) (coeff 6 i.t) i.state
  m : coeff 6 i.M = 0
  next : 2*coeff 12 i.M = coeff 2 (mRate.val i.state)*coeff 10 i.M
  n : coeff 8 i.residual = 0 ∧ coeff 10 i.residual = 0 ∧ coeff 12 i.residual = 0

def Y (i : Input K) := coeff 2 i.y / coeff 2 i.x
def V (i : Input K) := coeff 6 i.t / coeff 2 i.x^3

theorem following [CharZero K] (r p : PowerSeries K)
    (e : euler p = r*p) (c : coeff 0 r = 10)
    (low : ∀ i < 10, coeff i p = 0) (h : coeff 11 p = 0) :
    2*coeff 12 p = coeff 2 r*coeff 10 p := by
  have t := congrArg (coeff 12) e
  have s : Finset.HasAntidiagonal.antidiagonal (12:ℕ) =
      {(0,12),(1,11),(2,10),(3,9),(4,8),(5,7),(6,6),(7,5),(8,4),(9,3),
       (10,2),(11,1),(12,0)} := rfl
  rw [euler,coeff_mk,coeff_mul,s] at t
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,low,h,c,
    mul_zero,add_zero,zero_add,Nat.cast_ofNat] at t
  linear_combination t

variable [Algebra ℂ K] (i : Input K)

theorem actual (f : i.Flow)
    (c : coeff 0 i.x = 0 ∧ coeff 0 i.t = 1 ∧ coeff 0 i.a = 1 ∧
      coeff 0 i.b = 3 ∧ coeff 0 i.s = -6 ∧ coeff 0 i.y = -4)
    (low : ∀ j < 10, coeff j i.M = 0) (odd : coeff 11 i.M = 0)
    (m : euler i.M = (4-i.x-2*i.a-4*i.L)*i.M) (n : i.residual = 0) : Tests i := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,t,a,b,s,y⟩ := c
  have origin_eq (j) : coeff 0 (i.state j) = origin i.d i.h j := by
    match j with
    | 0 => exact x
    | 1 => exact t
    | 2 => exact a
    | 3 => exact b
    | 4 => exact s
    | 5 => exact y
    | 6 | _+7 => simp [origin,Input.state,args,coeff_C]
  refine ⟨⟨origin_eq,?_,⟨rfl,rfl,rfl⟩,low 2 (by decide),?_⟩,low 6 (by decide),?_,?_⟩
  · intro j hj l hl _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm]
    cases j
    · change coeff l (C i.d) = 0
      rw [coeff_C,ite_eq_right hl.ne']
    change coeff l (C i.h) = 0
    rw [coeff_C,ite_eq_right hl.ne']
  · intro j hj k _
    rw [f.velocity_val j hj,show (32 : PowerSeries K) = C (32:K) by rw [map_ofNat],
      coeff_C_mul,euler,coeff_mk] <;> ring
  · refine following _ _ ?_ ?_ low odd
    · rwa [i.mRate_val]
    rw [QS.PressurePlace.SeriesJet.val_center _ origin_eq]
    simp only [origin,args,mRate,sc,QS.PressurePlace.Formula.val]
    norm_num
  rw [n]
  simp

end Right

namespace Signed

variable [CharZero LField] {z : Jet LField} {u : Signed z} {h : Path z}
  {K : Type} [Field K] [Algebra ℂ K] {χ : u.R →ₐ[ℂ] ℂ}
  (p : Chart.Trace u.chart (u.D h) χ K)

theorem right_tests (g : u.chart.Side χ 3) : Right.Tests (shared p) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have q := section_rows p
  have low (j : ℕ) (e : j < 10 ∨ j = 11) : coeff j (shared p).M = 0 := by
    have z₀ : p.coeff j (u.chart.polynomial (u.D h) (z.c.e:ℂ)
        (z.c.higher 2 2:ℂ) (z.c.higher 4 0:ℂ)) = 0 := by
      rcases e with lt|rfl
      · exact q.before_right g j lt
      exact p.right_odd g (u.rules h) 11 (by decide) _
    have eq := congrArg (coeff j) q.star_pressure
    rw [map_mul,map_ofNat,show (4 : PowerSeries K) = C (4:K) by rw [map_ofNat],
      show (3 : PowerSeries K) = C (3:K) by rw [map_ofNat],coeff_C_mul,coeff_C_mul] at eq
    unfold Chart.Trace.coeff at z₀
    rw [z₀,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by norm_num)
  refine Right.actual _ (shared_flow p) ?_ (fun _ lt => low _ (.inl lt)) (low _ (.inr rfl))
    (shared_laws p).m (residual_zero p)
  simp only [shared,Chart.Trace.starInput,p.value,g.x,g.t,g.a,g.b,g.s,g.y,
    map_zero,map_one,map_ofNat,map_sub,map_mul,map_neg]
  norm_num

end Signed
end
end QS.RankTransverse.V.Fast.Angle
