module

public import QS.Proofs.CoreZeroGainRows
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integration of the rows, including losses multiplying next-degree
jets. In particular the constant on the lower rows stays independent
of the requested size of the losses. -/

@[expose] public section

namespace QS.CoreZero.Orbit.Run

open Set Filter

noncomputable section

variable (r : Run) {j i : ℕ} {C ε : ℝ}

theorem a_nonneg (i) : 0 ≤ r.a i := norm_nonneg _
theorem k_nonneg (i) : 0 ≤ r.k i := abs_nonneg _
theorem s_nonneg (i) : 0 ≤ r.σ i := add_nonneg (r.a_nonneg _) (r.k_nonneg _)

theorem jet_bound (j i) : Bound (r.jets j i) (r.mass j i) :=
  Bound.self (r.cJets _ _)

theorem meas_bound (j i) : Bound (r.measure j i) (r.level j i).H :=
  Bound.self (r.cMeasure _ _)

theorem small_charge (p : 0 < C) : C ≤ charge C := by
  unfold charge
  linarith only [p,mul_le_mul_of_nonneg_left one_le_overhead p.le]

theorem simple_cost (p : 0 < C) (j i) :
    Bound (fun t => C*r.lower j i t) (charge C * r.mass (j-1) i) := by
  have a := one_le_overhead
  apply ((r.budget j i).mul p.le).more
  unfold charge
  linarith only [mul_nonneg (mul_nonneg p.le (zero_le_one.trans a)) (r.positive (j-1) i)]

theorem two_cost (p : 0 < C) {d : ℝ} (h : 0 ≤ d) (j i) :
    Bound (fun t => C*(r.lower j i t+d*r.jets j i t))
      (charge C * (r.mass (j-1) i + d*r.mass j i)) := by
  have a := one_le_overhead
  apply (((r.budget j i).add ((r.jet_bound j i).mul h)).mul p.le).more
  unfold charge
  have m := mul_nonneg h (r.positive j i)
  linarith only [mul_nonneg (mul_nonneg p.le (zero_le_one.trans a)) (r.positive (j-1) i),
    mul_le_mul_of_nonneg_left a (mul_nonneg p.le m),mul_nonneg p.le m]

theorem three_cost (p : 0 < C) {L A B : ℝ}
    (l : 0 ≤ L) (a : 0 ≤ A) (b : 0 ≤ B) :
    C*(2*(2*(overhead*L+A)+2*B)) ≤ charge C * (L+A+B) := by
  have h := one_le_overhead
  unfold charge
  linarith only [mul_nonneg (mul_nonneg p.le (zero_le_one.trans h)) l,
    mul_le_mul_of_nonneg_left h (mul_nonneg p.le a),mul_nonneg p.le a,
    mul_le_mul_of_nonneg_left h (mul_nonneg p.le b),mul_nonneg p.le b]

theorem bounds (p : 0 < C) (h : r.Rows C j i)
    (m : |total (r.E j i)| ≤ C*(r.mass (j-1) i + r.σ i*r.mass j i)) :
    (r.level j i).Bounds (charge C) (r.a i) (r.k i) (r.mass (j-1) i) (r.mass j i) := by
  have s := r.s_nonneg i
  have k := r.k_nonneg i
  have e := (r.loopE j i).base
  have f := (r.loopF j i).base
  refine ⟨r.loopE j i,r.loopF j i,pos _,?_,?_,?_,?_,?_,?_⟩
  · have b := ((((r.budget j i).add (r.meas_bound j i)).add (r.real_bound j i)).mul p.le)
    refine (b.under (r.cJets j i) ?_).trans
      (three_cost p (r.positive _ _) (pos _) (r.level _ _).nonneg)
    intro t ht
    rw [abs_of_nonneg (r.jets_pos _ _ _)]
    exact h.full t ht
  · apply (r.simple_cost p j i).above (r.cMeasure _ _) (sq_nonneg _)
    intro t ht
    rw [abs_of_nonneg (r.measure_pos _ _ _)]
    exact h.shear t ht
  · exact (r.simple_cost p j i).above e (sq_nonneg _) h.trace
  · obtain ⟨u,hu⟩ := h.linear
    exact ⟨u,(r.two_cost p (mul_nonneg k s) j i).under
      ((continuousOn_const.mul f).add (continuousOn_const.mul e)) hu⟩
  · exact m.trans (mul_le_mul_of_nonneg_right (small_charge p)
      (add_nonneg (r.positive _ _) (mul_nonneg s (r.positive _ _))))
  · exact (r.two_cost p s j i).under ((r.loopE j i).cont.sub f) h.first


theorem lift_cost (p : 0 < C) (he : 0 < ε) {L A B M : ℝ}
    (l : 0 ≤ L) (a : 0 ≤ A) (b : 0 ≤ B) (m : 0 ≤ M) :
    2*(C*(2*(2*(overhead*L+2*A)+B))+ε/4*M) ≤ charge C*(L+A+B) + ε*M := by
  have h := one_le_overhead
  unfold charge
  linarith only [mul_nonneg (mul_nonneg p.le (zero_le_one.trans h)) l,
    mul_le_mul_of_nonneg_left h (mul_nonneg p.le a),mul_nonneg p.le a,
    mul_le_mul_of_nonneg_left h (mul_nonneg p.le b),mul_nonneg p.le b,mul_nonneg he.le m]

theorem second_cost (p : 0 < C) {L A M : ℝ} (l : 0 ≤ L) :
    2*(C*(overhead*L)+ε/4*(2*(M+A))) ≤ charge C*L + ε*(M+A) := by
  have h := one_le_overhead
  unfold charge
  linarith only [mul_nonneg (mul_nonneg p.le (zero_le_one.trans h)) l]

theorem next (p : 0 < C) (he : 0 < ε) (h : r.MoreRows C (ε/4) j i) :
    (r.level j i).Next (r.level (j+1) i) (charge C) (r.a i) (r.k i)
      (r.mass (j-1) i) (r.mass j i) (r.mass (j+1) i) ε := by
  have u := r.jet_bound j i
  have d := r.budget j i
  have w := r.jet_bound (j+1) i
  have e := (Bound.self (r.loopE (j+1) i).base).abs
  have v := mul_nonneg (r.s_nonneg i) (r.k_nonneg i)
  have t : 0 ≤ ε/4 := by positivity
  constructor
  · have b := (d.mul p.le).add ((u.add (e.mul v)).mul t)
    exact (b.under (r.loopF j i).cont h.second).trans (second_cost p (r.positive _ _))
  · have b := ((((d.add (r.real_bound j i)).add (w.mul (sq_nonneg (r.a i)))).mul p.le).add
      (u.mul t))
    refine (b.under (r.cMeasure j i) ?_).trans
      (lift_cost p he (r.positive _ _) (r.level _ _).nonneg
        (mul_nonneg (sq_nonneg _) (r.positive _ _)) (r.positive _ _))
    intro t ht
    rw [abs_of_nonneg (r.measure_pos _ _ _)]
    exact h.lift t ht

/-- The row constants can be chosen before the transport tolerance. -/
def Estimates (C : ℝ) : Prop :=
  (∀ j : ℕ, 5 ≤ j → j ≤ 17 → ∀ᶠ i in atTop, r.Rows C j i) ∧
  (∀ j : ℕ, 5 ≤ j → j ≤ 16 → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, r.MoreRows C ε j i)

def Mean (C : ℝ) : Prop :=
  ∀ j : ℕ, 5 ≤ j → j ≤ 17 → ∀ᶠ i in atTop,
    |total (r.E j i)| ≤ C*(r.mass (j-1) i + r.σ i*r.mass j i)

theorem ladder (p : 0 < C) (h : r.Estimates C) (m : r.Mean C) :
    Ladder r.mass r.level r.a r.k (charge C) := by
  refine ⟨charge_pos p,r.positive,r.mono,r.a_nonneg,r.k_nonneg,r.sigma_vanish,?_,?_⟩
  · intro j lo hi
    filter_upwards [h.1 j lo hi,m j lo hi] with i u v
    exact r.bounds p u v
  · intro j lo hi ε he
    exact (h.2 j lo hi (ε/4) (by positivity)).mono fun _ hi => r.next p he hi

end
end QS.CoreZero.Orbit.Run
