module

public import QS.Lib.LargeTiltEndpointFinite
public import QS.Lib.LargeTiltEndpointRows
import QS.Lib.LargeTiltEndpointAngular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Pressure guards for the second equilibrium. All comparisons are in the
original field of the arc. In particular we need neither a choice of
square root nor specialization to complex coefficients.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint

open PressurePlace ActiveClock ActiveClock.Packed Series PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K] {r : Seed K} {z : Axis → PowerSeries K}

namespace Rows

/-- Both sides of a comparison use a nonzero common scale. -/
theorem compare_spec {p : Packed} {n : ℕ} {k l : ℤ} {f : Formula}
    (hp : Gives r.vars p 0) (hl : l ≠ 0) (t : compare p n k l f = true) :
    f.val r.vars = 0 := by
  have hf : Gives r.vars ⟨f.poly,f.safe⟩ (f.val r.vars) :=
    fun h => Formula.eval_poly r.vars h
  have he := Jet.eq_of_check ((Packed.num r.vars k).mul hp)
    ((Packed.num r.vars (l * Int.ofNat (scale^n))).mul hf) t
  rw [mul_zero,Int.cast_mul] at he
  apply (mul_eq_zero.mp he.symm).resolve_left
  exact mul_ne_zero (Int.cast_ne_zero.mpr hl) (by
    change (↑(↑(scale^n) : ℤ) : K) ≠ 0
    rw [Int.cast_natCast,Nat.cast_pow]
    exact scale_ne _)

omit [CharZero K] in
theorem combine_spec {p : Trial} (h₈ : Gives r.vars (row p 8) 0)
    (h₁₀ : Gives r.vars (row p 10) 0) : Gives r.vars (combine p) 0 := by
  have x := (Packed.var r.vars 0).mul ((Packed.var r.vars 4).add (Packed.num r.vars 14))
  have e := ((Packed.num r.vars 5).mul h₁₀).add
    (((Packed.num r.vars (Int.ofNat (scale^2))).mul x).mul h₈)
  simpa only [combine,mul_zero,add_zero] using e

structure First (r : Seed K) : Prop where
  q₄ : fourth.val r.vars = 0
  q₅ : fifth.val r.vars = 0
  q₆ : sixth.val r.vars = 0
  q₁₀ : tenth.val r.vars = 0

structure Last (r : Seed K) : Prop where
  q₉ : ninth.val r.vars = 0
  q₁₂ : twelfth.val r.vars = 0
  q₁₅ : fifteenth.val r.vars = 0
  q₁₈ : eighteenth.val r.vars = 0

theorem first_spec (a : Arc r z) (test : firstTest = true) : First r := by
  simp only [firstTest,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨flow,t₄⟩,t₅⟩,t₆⟩,t₁₀⟩ := test
  have v (n : ℕ) (hn : n ≤ 10) := a.vanish (zeroA := false) (by simp) flow hn
  exact ⟨compare_spec (v 4 (by decide)) (by decide) t₄,
    compare_spec (v 5 (by decide)) (by decide) t₅,
    compare_spec (v 6 (by decide)) (by decide) t₆,
    compare_spec (combine_spec (v 8 (by decide)) (v 10 (by decide))) (by decide) t₁₀⟩

theorem last_spec (a : Arc r z) (h : r.A = 0) (test : lastTest = true) : Last r := by
  simp only [lastTest,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨flow,t₉⟩,t₁₂⟩,t₁₅⟩,t₁₈⟩ := test
  have v (n : ℕ) (hn : n ≤ 18) := a.vanish (zeroA := true) (fun _ => h) flow hn
  exact ⟨compare_spec (v 9 (by decide)) (by decide) t₉,
    compare_spec (v 12 (by decide)) (by decide) t₁₂,
    compare_spec (v 15 (by decide)) (by decide) t₁₅,
    compare_spec (v 18 (by decide)) (by decide) t₁₈⟩

omit [CharZero K] in
private theorem pair {x y : K} (a b c d : K)
    (f : a*x+b*y = 0) (g : c*x+d*y = 0) (h : a*d-b*c ≠ 0) : x = 0 := by
  apply mul_left_cancel₀ h
  linear_combination d*f - b*g

omit [CharZero K] in
private theorem no_pivot {x t w : K} (a b c d e f : K) (h : t = 0 ∨ w = 0)
    (g₁ : a*x + b*t + c*w = 0) (g₂ : d*x + e*t + f*w = 0)
    (nt : a*e-b*d ≠ 0) (nw : a*f-c*d ≠ 0) : x = 0 := by
  rcases h with h | h
  · rw [h,mul_zero,add_zero] at g₁ g₂
    exact pair _ _ _ _ g₁ g₂ nw
  rw [h,mul_zero,add_zero] at g₁ g₂
  exact pair _ _ _ _ g₁ g₂ nt

theorem First.profiles (q : First r) (ha : r.A ≠ 0) :
    (r.Y = 16 ∨ r.Y = -3/2) ∧ r.B = 0 := by
  have q₄ := q.q₄
  have q₅ := q.q₅
  simp only [fourth,fifth,line,next,A,B,Y,Formula.val,Seed.vars] at q₄ q₅
  push_cast at q₄ q₅
  have hy : r.Y = 16 ∨ r.Y = -3/2 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp q₄).resolve_left (mul_ne_zero ha ha)) with h|h
    · left; linear_combination h
    · right; linear_combination h/2
  refine ⟨hy,(mul_eq_zero.mp ((mul_eq_zero.mp q₅).resolve_right ?_)).resolve_left ha⟩
  rcases hy with h|h <;> rw [h] <;> norm_num

/-- R₄ allows two exceptional profiles. At either profile R₅ sets B to
zero. Now R₆ and the combination of R₈,R₁₀ have nonzero determinant
for either remaining choice in the pole guard. -/
theorem First.vanish (q : First r) (pole : r.A = 0 ∨ r.T = 0 ∨ r.W = 0) :
    r.A = 0 := by
  by_contra ha
  obtain ⟨hy,hb⟩ := q.profiles ha
  have hp := pole.resolve_left ha
  have h₆ := q.q₆
  have h₁₀ := q.q₁₀
  simp only [sixth,tenth,cubic,quad,line,next,A,B,T,W,Y,Formula.val,Seed.vars,hb,
    zero_mul,add_zero] at h₆ h₁₀
  have h := (mul_eq_zero.mp h₁₀).resolve_left (mul_ne_zero ha ha)
  push_cast at h₆ h
  apply pow_ne_zero 3 ha
  rcases hy with y | y <;> rw [y] at h₆ h
  · apply no_pivot 2304 272 9 1647360 479728 (-6435) hp
    · linear_combination -h₆/1750
    · linear_combination h/14700000
    all_goals norm_num
  apply no_pivot 121275 3488 (-144) 2846184705 (-122795312) 926640 hp
  · linear_combination 8*h₆/875
  · linear_combination 32*h/183750
  all_goals norm_num

theorem First.pressure (q : First r) (ha : r.A = 0) :
    r.W = -32*r.B^2 - (28*r.Y-176)*r.T/9 := by
  have h := q.q₆
  simp only [sixth,cubic,quad,line,next,A,B,T,W,Y,Formula.val,Seed.vars,ha,
    zero_mul,zero_add] at h
  push_cast at h
  linear_combination -h/15750

/-- After using R₆, degree twelve gives a quadratic profile test for
B = 0 and a linear equation in T,B² in general. -/
theorem Last.quadratic (q : Last r) (ht : r.T ≠ 0)
    (w : r.W = -32*r.B^2 - (28*r.Y-176)*r.T/9) :
    (r.Y^2+137*r.Y-8)*r.T + (321*r.Y-2136)*r.B^2 = 0 := by
  have h := q.q₁₂
  simp only [twelfth,quad,line,next,B,T,W,Y,Formula.val,Seed.vars,w] at h
  have e := (mul_eq_zero.mp h).resolve_left ht
  push_cast at e
  linear_combination e/8

theorem Last.mixed (q : Last r) (ht : r.T ≠ 0)
    (w : r.W = -32*r.B^2 - (28*r.Y-176)*r.T/9) : r.B = 0 := by
  by_contra hb
  have h₉ := q.q₉
  have h₁₅ := q.q₁₅
  simp only [ninth,fifteenth,quad,line,next,B,T,W,Y,Formula.val,Seed.vars,w] at h₉ h₁₅
  have m := mul_ne_zero hb ht
  have y := (mul_eq_zero.mp h₉).resolve_left m
  have f := (mul_eq_zero.mp h₁₅).resolve_left m
  push_cast at y f
  have hy : r.Y = 2332/173 := by linear_combination y/173
  have g := q.quadratic ht w
  rw [hy] at f g
  let t : K := 2332/173
  apply ht
  apply pair _ _ (-179045*t^2+9577304*t-33009104) (4188288*t-3015168) g
  · dsimp [t]
    linear_combination f
  dsimp [t]
  norm_num

/-- With both lower rates absent the two remaining obstructions are
coprime polynomials in Y. One Euclidean division suffices. -/
theorem Last.vanish (q : Last r) (w : r.W = -32*r.B^2 - (28*r.Y-176)*r.T/9) :
    r.T = 0 := by
  by_contra ht
  have hb := q.mixed ht w
  have h₁₂ := q.quadratic ht w
  rw [hb,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h₁₂
  have p := (mul_eq_zero.mp h₁₂).resolve_right ht
  have h₁₈ := q.q₁₈
  simp only [eighteenth,cubic,quad,line,next,B,T,W,Y,Formula.val,Seed.vars,w,hb,
    zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero] at h₁₈
  have f := (mul_eq_zero.mp ((mul_eq_zero.mp h₁₈).resolve_left ht)).resolve_left ht
  push_cast at f
  have t : 71*r.Y^3-43788*r.Y^2+53232*r.Y+1151360 = 0 := by
    apply mul_right_cancel₀ ht
    linear_combination f/2
  have hy : r.Y = -723240/7385355 := by
    linear_combination (t - (71*r.Y-53515)*p)/7385355
  rw [hy] at p
  norm_num at p

theorem classify (a : Arc r z) (pole : r.A = 0 ∨ r.T = 0 ∨ r.W = 0)
    (h₁ : firstTest = true) (h₂ : lastTest = true) :
    r.A = 0 ∧ r.T = 0 ∧ r.W = -32*r.B^2 := by
  have q := first_spec a h₁
  have ha := q.vanish pole
  have w := q.pressure ha
  have ht := (last_spec a ha h₂).vanish w
  exact ⟨ha,ht,by rw [w,ht,mul_zero,zero_div,sub_zero]⟩

end Rows

/-- Apply the transfer and the angular comparison to the supplied
unsigned equations, mapping the complex constants into the arc field.
The equation dY = −12 already excludes d = 0. -/
theorem of_tests (h₁ : Rows.firstTest = true) (h₂ : Rows.lastTest = true) :
    EdgeClassification := by
  intro K _ _ p d h j w hj _hd e hu hv ha hb hs hy hw
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let J := algebraMap ℂ K j
  let r : Seed K := ⟨J,algebraMap ℂ K d,coeff 0 p.y,algebraMap ℂ K h,
    (coeff 2 p.u + J*coeff 2 p.v)/2, -J*coeff 3 p.s, coeff 6 p.u - J*coeff 6 p.v, coeff 6 w⟩
  let z := point p (C r.d) (C r.h) w
  have g : Valid r := by
    refine ⟨?_,hy⟩
    change (algebraMap ℂ K j)^2 = -1
    rw [← map_pow,hj,map_neg,map_one]
  have m : Matches r z := by
    refine ⟨?_,?_,rfl,rfl,rfl⟩
    · intro i
      cases i <;> simp only [z,point,Seed.base,r,J,
        ← coeff_zero_eq_constantCoeff_apply,hu,hv,ha,hb,hs,hw,coeff_zero_C]
    change coeff 2 p.u + J*coeff 2 p.v = 2*((coeff 2 p.u + J*coeff 2 p.v)/2)
    ring
  have a : Arc r z := ⟨g,m,flow_of_laws e.du e.dv e.da e.db e.ds e.dy e.dw r.h,
    (Form.val_residual p (C r.d) (C r.h) w).trans e.row⟩
  obtain ⟨u,t,q⟩ := Rows.classify a (pole g m e.pole) h₁ h₂
  exact ⟨_,finish g m a.flow u t q⟩

end
end QS.LargeTilt.Endpoint
