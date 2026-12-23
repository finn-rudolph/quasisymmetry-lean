module

public import QS.Proofs.TransverseAlgJoint
public import QS.Proofs.TransverseAlgCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Select the signed conic coordinate algebraically and bound angular speed over the pair field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc QS.RankMixed.MixedArc Tilt

variable {z : Jet F} {v : QS.MixedArc.Place F} {J j : F} {H : ℝ} {m : ℚ}

structure Pole (v : QS.MixedArc.Place F) (z : Jet F) (J : F) (H : ℝ) (m : ℚ) : Prop where
  state : Correct z
  moving : z.D z.K ≠ 0
  imag : J^2 = -1
  fixed : z.D (offset z) = 0
  norm : offset z = algebraMap ℝ F H
  pair : PairPlace v J z.K z.X
  dv : v.D = z.euler
  pole : v.Exact z.p (-m)
  lt : 1 < m

structure SignedPole (v : QS.MixedArc.Place F) (z : Jet F) (J : F) (H : ℝ) (m : ℚ)
    (j : F) : Prop extends Pole v z J H m where
  signed : j^2 = -1
  mem : j ∈ unitBase J z.K
  temp : v.Bound (z.T+j*z.p) m
  big : v.Exact z.T (-m)

namespace Pole

variable (h : Pole v z J H m)
include h

theorem unit {a : F} (ha : a ∈ unitBase J z.K) (na : a ≠ 0) :
    v.Exact a 0 := ⟨na,h.pair.unit _ ha na⟩

theorem reg {a : F} (ha : a ∈ unitBase J z.K) : v.Bound a 0 := by
  by_cases hn : a = 0
  · exact Or.inl hn
  exact (h.unit ha hn).bound

theorem k : v.Exact z.K 0 := h.unit memK (left_ne_zero_of_mul_eq_one h.state.unit)

theorem r : v.Exact z.r 0 := h.unit (memr h.state.toFlow)
  (right_ne_zero_of_mul_eq_one h.state.unit)

theorem g : v.Exact z.G 0 := h.unit (memG h.norm) h.state.spin

theorem choose_sign : ∃ j, SignedPole v z J H m j := by
  have i : J ∈ unitBase J z.K := IntermediateField.subset_adjoin ℝ _ (by simp)
  have u : v.Exact J 0 := h.unit i (by intro e; have q := h.imag; simp [e] at q)
  have p : v.Exact (J*z.p) (-m) := by simpa using u.mul h.pole
  have e : v.Exact ((z.T-J*z.p)*(z.T+J*z.p)) 0 := by
    rw [show (z.T-J*z.p)*(z.T+J*z.p) = z.G by
      unfold Jet.G
      linear_combination -z.p^2*h.imag]
    exact h.g
  have l := h.lt
  have good {j : F} (hj : j^2 = -1) (mj : j ∈ unitBase J z.K)
      (b : v.Bound (z.T+j*z.p) m) : SignedPole v z J H m j := by
    have a := h.unit mj (by intro f; simp [f] at hj)
    have q : v.Exact (-(j*z.p)) (-m) := by simpa using (a.mul h.pole).neg
    refine ⟨h,hj,mj,b,?_⟩
    apply q.of_diff
    rw [sub_neg_eq_add]
    exact b.small (by linarith)
  rcases v.cases_small (z.T-J*z.p) (-m) with s|⟨n,a,r⟩
  · have t : v.Exact (z.T+J*z.p) (-m) := by
      have b : v.Exact (2*(J*z.p)) (-m) := by simpa using (v.num 2).mul p
      apply b.of_diff
      rw [show z.T+J*z.p-2*(J*z.p) = z.T-J*z.p by ring]
      exact s
    rw [mul_comm] at e
    refine ⟨-J,good (by rw [neg_sq,h.imag]) (neg_mem i) ?_⟩
    rw [neg_mul,← sub_eq_add_neg]
    exact (e.of_mul t).bound.mono (by linarith)
  · exact ⟨J,good h.imag i ((e.of_mul a).bound.mono (by linarith))⟩

end Pole

namespace SignedPole

variable (h : SignedPole v z J H m j)
include h

theorem j_unit : v.Exact j 0 :=
  h.unit h.mem (by intro e; have t := h.signed; simp [e] at t)

theorem dot_eq : radial z = -z.K*(z.p-z.X)/4 := by
  have e := h.fixed
  have f := h.state
  simp only [offset,Jet.G,f.der.add,f.der.div_ofNat,f.dK,f.der.sq] at e
  unfold radial
  linear_combination e/2

theorem slope : v.Exact (z.p-z.X) (-m) :=
  h.pole.sub (h.pair.pole.bound.small (by linarith [h.lt]))

theorem dot : v.Bound (radial z) (-m) := by
  rw [h.dot_eq]
  exact ((h.k.neg.mul h.slope).div (v.num 4)).bound.mono (by linarith)

theorem bound (mp : z.p ∈ field z J) : v.Bound (area z) (-m) := by
  have e := rate h.state.toFlow h.moving h.pair h.dv h.lt h.pole h.big.bound mp h.pole.bound
  have b := e.mul h.slope.bound
  rw [Jet.euler,div_mul_cancel₀ _ h.slope.ne] at b
  have c := ((h.dot.mul h.pole.bound).sub ((h.g.bound.mul b).mono (by linarith))).div h.big
  rw [show (radial z*z.p-z.G*z.D z.p)/z.T = area z from (div_eq_iff h.big.ne).mpr
    (by unfold radial area Jet.G; ring)] at c
  exact c.mono (by linarith)

def scale (w : SignedPole v z J H m j) : Scale v :=
  ⟨z.p,m,m-1,w.pole,by linarith [w.lt],le_rfl⟩

theorem p : Lead h.scale 1 z.p 1 :=
  ⟨v.one.bound,by change v.Bound (z.p-z.p^1*1) _; rw [pow_one,mul_one,sub_self]; exact v.zero _⟩

theorem t : Lead h.scale 1 z.T (-j) := by
  refine ⟨h.j_unit.neg.bound,?_⟩
  change v.Bound (z.T-z.p^1*(-j)) (m-1-↑(1:ℕ)*m)
  rw [pow_one,mul_neg,sub_neg_eq_add,mul_comm]
  exact h.temp.mono (by push_cast; linarith [h.lt])

theorem radial_lead : Lead h.scale 1 (radial z) (-z.K/4) := by
  have x : Lead h.scale 1 z.X 0 := by
    apply Lead.low
    exact h.pair.pole.bound.mono (by simp only [scale,Nat.cast_one]; linarith)
  refine (((Lead.same h.scale h.k.neg.bound).mul (h.p.sub x)).frac 4).replace h.dot_eq.symm ?_
  ring

end SignedPole

end Joint

end

end QS.RankTransverse.V
