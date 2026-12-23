module

public import QS.Proofs.TransverseAlgSurface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Q at the pole of p. Its angular divisor has the same size as T. This both keeps the
differential field closed and bounds Dp whenever X is no larger than p. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
open QS.MomentField.Puiseux
variable {v : QS.MixedArc.Place F} {z : Jet F} {J W : F} {m : ℚ}


namespace BasePole

variable (a : BasePole v z J W m)
include a

theorem unit {c : F} (mc : c ∈ curve J z.K) (nc : c ≠ 0) : v.Exact c 0 :=
  ⟨nc,v.ho.ord_eq_zero_of_isAlgebraic_of_mem a.units nc (in_closure.mp mc)⟩

theorem bound {c : F} (mc : c ∈ curve J z.K) : v.Bound c 0 := by
  by_cases n : c = 0
  · exact Or.inl n
  exact (a.unit mc n).bound

theorem k : v.Exact z.K 0 := a.unit inK (left_ne_zero_of_mul_eq_one a.state.unit)

theorem g : v.Exact z.G 0 := a.unit a.mg a.state.spin

theorem le : m ≤ 1 := by
  rcases a.chart with ⟨e,_⟩|⟨_,l,_⟩
  · have t := a.big
    rw [e] at t
    linarith [a.pole.eq t]
  exact l.le

theorem temp : v.Exact z.T (-m) := by
  have t := (a.pole.pow 2).neg.add (a.g.bound.small (by push_cast; linarith [a.pos]))
  rw [Jet.G,neg_add_cancel_left] at t
  have n : z.T ≠ 0 := fun e => t.ne (by rw [e]; norm_num)
  have e := ((v.exact_ord n).pow 2).eq t
  push_cast at e
  exact ⟨n,by linarith⟩

theorem denom : v.Exact (divisor z) (-m) := by
  have t : v.Exact (A z*z.T) (-m) := by simpa using (a.unit a.mA a.reg).mul a.temp
  exact t.add ((((v.num 4).bound.mul (a.bound a.mr)).mul a.g.bound).small
    (by linarith [a.pos]))

theorem mdp : z.D z.p ∈ ambient z J := by
  have d : divisor z ∈ ambient z J :=
    add_mem (mul_mem (sub a.mA) a.mt)
      (mul_mem (mul_mem (ofNat_mem _ 4) (sub a.mr)) (sub a.mg))
  have b := div_mem (sub_mem (mul_mem
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (sub a.mr)) a.mp) (sub a.mU))
      (sub_mem a.mp a.mx)) (mul_mem a.mt a.mrest)) d
  rwa [← a.solve,mul_div_cancel_left₀ _ a.denom.ne] at b

theorem closed : ∀ c ∈ ambient z J, v.D c ∈ ambient z J := by
  let M := cube J z.K z.X z.p
  have h : ∀ c ∈ M, v.D c ∈ ambient z J := by
    intro c hc
    apply v.hd.deriv_mem_of_adjoin_le (le_closure M) _ hc
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · rw [v.hd.deriv_eq_zero_of_sq_eq_neg_one a.hj]
      exact zero_mem _
    · rw [a.cd,ratio,a.state.dK]
      exact div_mem (mul_mem (mul_mem (ofNat_mem _ 2) (sub inK)) (sub_mem a.mp a.mx)) a.mw
    · rw [a.cd,ratio,a.state.dX]
      exact div_mem (sub_mem (add_mem (pow_mem a.mx _)
        (mul_mem (mul_mem (ofNat_mem _ 2) (sub a.mr)) a.mt)) (pow_mem (sub a.mr) _)) a.mw
    rw [a.cd,ratio]
    exact div_mem a.mdp a.mw
  exact fun c mc => algebraic_derivatives v.hd M h mc

theorem linear : v.Bound (lower z) (-m) := by
  let C := curve J z.K
  have i : algebraMap ℝ F z.c.I ∈ C := C.algebraMap_mem _
  have j : algebraMap ℝ F z.c.j ∈ C := C.algebraMap_mem _
  have p : algebraMap ℝ F z.c.P ∈ C := C.algebraMap_mem _
  have r := a.mr
  have g := a.mg
  have d₀ := a.md
  have u := a.mU
  have c : v.Bound (-(4: F)*algebraMap ℝ F z.c.j*z.p*z.r) (-m) :=
    (((a.bound (mul_mem (neg_mem (ofNat_mem _ 4)) j)).mul
      a.pole.bound).mul (a.bound r)).mono (by linarith)
  have e : v.Bound (4*(((algebraMap ℝ F z.c.I)^2-3*z.G)*z.r-d z)*z.T) (-m) :=
    ((a.bound (mul_mem (ofNat_mem _ 4) (sub_mem (mul_mem
      (sub_mem (pow_mem i _) (mul_mem (ofNat_mem _ 3) g)) r) d₀))).mul
      a.temp.bound).mono (by linarith)
  have f : v.Bound (4*U z*(2*z.r*z.T-z.r^2)) (-m) :=
    ((a.bound (mul_mem (ofNat_mem _ 4) u)).mul
      (((a.bound (mul_mem (ofNat_mem _ 2) r)).mul a.temp.bound).sub
        ((a.bound (pow_mem r _)).mono (by linarith [a.pos])))).mono (by linarith)
  have b {x : F} (mx : x ∈ C) : v.Bound x (-m) := (a.bound mx).mono (by linarith [a.pos])
  unfold lower low
  dsimp only
  apply QS.MixedArc.Place.Bound.sub _ f
  refine QS.MixedArc.Place.Bound.sub ?_ (((v.num 4).bound.mul a.temp.bound).mono (by linarith))
  apply QS.MixedArc.Place.Bound.add _ (b (mul_mem (ofNat_mem _ 2) r))
  refine (((((c.add e).add (b ?_)).add (b ?_)).add (b ?_)).sub (b ?_))
  all_goals repeat' first | assumption | apply sub_mem | apply mul_mem | apply pow_mem |
    apply ofNat_mem

theorem diff : v.Bound (z.p-z.X) (-1) :=
  (a.pole.bound.mono (by linarith [a.le])).sub a.tilt

theorem br : v.Bound (rest z) (-2) := by
  have l := a.le
  have t := a.pole.bound
  have g := ((a.bound a.mG).mul (a.tilt.pow 2)).mono (by norm_num : (-2:ℚ) ≤ 0+↑(2:ℕ)*(-1))
  have s := (((a.bound a.mS).mul t).mul a.tilt).mono (by linarith : (-2:ℚ) ≤ 0 + -m + -1)
  have h := ((((v.num 4).bound.mul (v.real z.c.j)).mul a.temp.bound).mul a.tilt)
  have u := a.bound (sub_mem (mul_mem (ofNat_mem _ 4) a.mV) (mul_mem (ofNat_mem _ 8) a.mU))
  exact ((((g.sub s).add (h.mono (by linarith))).add
    ((u.mul (t.pow 2)).mono (by push_cast; linarith))).add (a.linear.mono (by linarith)))

theorem bp (e : W = z.p) : v.Bound (v.D z.p) (-1) := by
  have w := a.big
  rw [e] at w
  have b := ((((v.num 2).bound.mul (a.bound a.mr)).mul w.bound).mul (a.bound a.mU)).mul a.diff
  have d := ((b.mono (by linarith [a.pos])).sub (a.temp.bound.mul a.br)).div a.denom
  rw [← a.solve,mul_div_cancel_left₀ _ a.denom.ne] at d
  rw [a.cd,ratio]
  exact (d.div a.big).mono (by linarith)

end BasePole

end Boundary

end

end QS.RankTransverse.V
