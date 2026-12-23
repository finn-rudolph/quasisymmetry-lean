module

public import QS.Proofs.AlgStarField
public import QS.Lib.AlgStarVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Linearization of the shared field at (0,1,1,3,−6,−4).
At slot two the pressure equation determines b. At slot six
the angular coefficient is prescribed. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right

open QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries PowerSeries

noncomputable section

variable {K : Type} [Field K]

def origin (d h : K) := args 0 1 1 3 (-6) (-4) d h

structure Model (d h X Y V : K) (z : ℕ → PowerSeries K) : Prop where
  center : ∀ i, coeff 0 (z i) = origin d h i
  scalar : ∀ i, 6 ≤ i → ∀ n : ℕ, 0 < n → n ≤ 12 → coeff n (z i) = 0
  tangent : coeff 2 (z 0) = X ∧ coeff 2 (z 5) = Y ∧ coeff 6 (z 1) = V
  pressure : coeff 2 (rForm.val z) = 0
  field : ∀ i, i < 6 → ∀ n : ℕ, n ≤ 12 →
    coeff n ((velocity i).val z) = 32*n*coeff n (z i)

variable [CharZero K]

theorem homogeneous (n : ℕ) (x t a b s y : K)
    (dx : n*x = 2*x)
    (dt : n*t = 6*t)
    (da : n*a = -2*x+y/2)
    (db : n*b = 9*t-3*a+5*b+s)
    (ds : n*s = 2*x-15*t+11*a-9*b-s-y/2)
    (dy : n*y = 8*x+8*a)
    (f : n = 2 → x = 0 ∧ y = 0 ∧
      1024*x+1920*t-3968*a-384*b+128*s-1216*y = 0)
    (g : n = 6 → t = 0) :
    x = 0 ∧ t = 0 ∧ a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  have t0 : t = 0 := by
    rcases mul_eq_zero.mp (show ((n:K)-6)*t = 0 by linear_combination dt) with h|h
    · exact g (by exact_mod_cast sub_eq_zero.mp h)
    exact h
  by_cases hn : n = 2
  · obtain ⟨rfl,rfl,m⟩ := f hn
    subst t n
    push_cast at da db
    exact ⟨rfl,rfl,by linear_combination da/2,
      by linear_combination -m/768-db/6-7*da/3,
      by linear_combination m/256-db/2+17*da/2,rfl⟩
  have ne : (n:K)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have x0 := (mul_eq_zero.mp (show ((n:K)-2)*x = 0 by linear_combination dx)).resolve_left ne
  subst x t
  have plus : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have a0 := (mul_eq_zero.mp (show ((n:K)-2)*((n:K)+2)*a = 0 by
    linear_combination (n:K)*da+dy/2)).resolve_left (mul_ne_zero ne plus)
  subst a
  have y0 : y = 0 := by linear_combination -2*da
  subst y
  have b0 := (mul_eq_zero.mp (show ((n:K)-2)^2*b = 0 by
    linear_combination ((n:K)+1)*db+ds)).resolve_left (pow_ne_zero _ ne)
  subst b
  exact ⟨rfl,rfl,rfl,rfl,by linear_combination -db,rfl⟩

-- Compute the Jacobian of the whole signed pressure at the right site.
set_option maxHeartbeats 1500000 in
theorem pressure_variation (d h x t a b s y : K) :
    variation (origin d h) (args x t a b s y 0 0) rForm =
      1024*x+1920*t-3968*a-384*b+128*s-1216*y := by
  simp only [variation,Formula.val,rForm,origin,args]
  push_cast
  ring

-- Expand the six polynomial velocities once at the fixed point.
set_option maxHeartbeats 900000 in
theorem field_variation (d h : K) (n : ℕ) (x t a b s y : K)
    (e : ∀ i, i < 6 → variation (origin d h) (args x t a b s y 0 0) (velocity i) =
      32*n*args x t a b s y 0 0 i) :
    n*x = 2*x ∧ n*t = 6*t ∧ n*a = -2*x+y/2 ∧ n*b = 9*t-3*a+5*b+s ∧
      n*s = 2*x-15*t+11*a-9*b-s-y/2 ∧ n*y = 8*x+8*a := by
  have X := e 0 (by decide)
  have T := e 1 (by decide)
  have A := e 2 (by decide)
  have B := e 3 (by decide)
  have S := e 4 (by decide)
  have Y := e 5 (by decide)
  simp only [variation,velocity,sc,spin,Formula.val,origin,args] at X T A B S Y
  push_cast at X T A B S Y
  exact ⟨by linear_combination -X/32,by linear_combination -T/32,
    by linear_combination -A/32,by linear_combination -B/32,
    by linear_combination -S/32,by linear_combination -Y/32⟩


variable {d h X Y V : K} {u w : ℕ → PowerSeries K}

theorem Model.agree (p : Model d h X Y V u) (q : Model d h X Y V w)
    (n : ℕ) (hn : n ≤ 12) : ∀ i, coeff n (u i) = coeff n (w i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|pos
    · intro i; rw [p.center,q.center]
    let a (i : ℕ) := coeff n (u i)-coeff n (w i)
    let v := args (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) 0 0
    have low (j : ℕ) : Same n (u j) (w j) :=
      fun i hi => ih i hi (by omega) j
    have diff (i : ℕ) : coeff n (u i)-coeff n (w i) = v i := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | 6 | _+7 => rw [p.scalar _ (by omega) n pos hn,q.scalar _ (by omega) n pos hn,sub_self]; rfl
    have shift := val_variation p.center q.center low diff
    have he (i : ℕ) (hi : i < 6) : variation (origin d h) v (velocity i) = 32*n*v i := by
      rw [← shift,p.field i hi _ hn,q.field i hi _ hn,← diff,mul_sub]
    obtain ⟨x,t,f,b,s,y⟩ := field_variation d h n (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) he
    have zero := homogeneous n _ _ _ _ _ _ x t f b s y (by
      intro two
      have m := shift rForm
      unfold v at m
      rw [pressure_variation,two,p.pressure,q.pressure,sub_self] at m
      refine ⟨?_,?_,?_⟩
      · unfold a; rw [two,p.tangent.1,q.tangent.1,sub_self]
      · unfold a; rw [two,p.tangent.2.1,q.tangent.2.1,sub_self]
      unfold a at *
      simpa only [two] using m.symm) (by
      intro six; unfold a; rw [six,p.tangent.2.2,q.tangent.2.2,sub_self])
    intro i
    apply sub_eq_zero.mp
    rw [diff]
    obtain ⟨A,B,C,D,E,F⟩ := zero
    simp only [v,A,B,C,D,E,F]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

theorem Model.equal (p : Model d h X Y V u) (q : Model d h X Y V w) (a : Formula)
    (n : ℕ) (hn : n ≤ 12) : coeff n (a.val u) = coeff n (a.val w) :=
  Same.val (n := 13) (a := u) (b := w) (fun j i hi => p.agree q i (by omega) j)
    a n (by omega)

end
end QS.RankTransverse.V.Fast.Angle.Right
