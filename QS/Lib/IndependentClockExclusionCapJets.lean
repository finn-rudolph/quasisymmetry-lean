module

public import QS.Lib.IndependentClockExclusionImprove
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift the two jet bounds over all slots, monomials and polynomials
of the packed rows. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open Pressure TaylorField ActiveClock LaurentSeries MomentField Weight PressurePlace.Face Cert

noncomputable section

variable {w : Window} {n : ℕ} {L : ℚ}

theorem iter {f : ℝ → ℝ} {A B : ℚ}
    (h : ∀ n, w.Cap L n (taylorAt f w.u.s) A B) (i n : ℕ) :
    w.Cap L n (taylorAt (deriv^[i] f) w.u.s) (A+i*w.s) (B+i*w.m) := by
  induction i generalizing n with
  | zero => simpa using h n
  | succ i ih =>
    rw [Function.iterate_succ_apply',taylor_deriv]
    convert (ih (n+1)).step using 1 <;> push_cast <;> ring

theorem All.jets (h : w.All L) (i : ℕ) :
    w.Cap L n (w.u.jets i) (cost w.s (2+w.m) i) (cost w.m (2+w.m) i) := by
  by_cases he : i = 2 ∨ i = 3 ∨ 19 ≤ i
  · have hc (r : ℚ) : cost r (2+w.m) i = 0 := by
      unfold cost curvature rate spin
      split_ifs <;> first | omega | simp
    rw [hc,hc]
    exact Cap.of_clock w L n (w.u.extra_clock i he)
  by_cases he₀ : i = 0
  · subst i
    simpa [cost,curvature,rate,spin] using! (h n).k
  by_cases he₁ : i = 1
  · subst i
    have hi : w.u.jets 1 = w.u.k⁻¹ := jet_k_inv w.u.data.regular w.u.data.center
    rw [hi]
    simpa [cost,curvature,rate,spin] using (h n).ki
  by_cases he₄ : i = 4
  · subst i
    simpa [cost,curvature,rate,spin] using! (h n).x
  by_cases hi : i < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    have hj (r : ℚ) : cost r (2+w.m) (5+j) = r+j*r := by
      unfold cost curvature rate spin
      split_ifs <;> first | omega | (push_cast; ring)
    rw [hj,hj,Site.jets,jet_p _ _ j (by omega)]
    exact iter (f := w.u.d.pD) (fun i => (h i).p) j n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
  have hj (r : ℚ) : cost r (2+w.m) (12+j) = (2+w.m)+j*r := by
    unfold cost curvature rate spin
    split_ifs <;> first | omega | (push_cast; ring)
  rw [hj,hj,Site.jets,jet_Y _ _ j (by omega)]
  exact iter (f := w.u.d.Yc) (fun i => (h i).y) j n

theorem All.monomial (h : w.All L) (hl : 0 ≤ L) (e : ℕ) :
    w.Cap L n (mono w.u.jets e) (total w.s (2+w.m) e) (total w.m (2+w.m) e) := by
  let t (r : ℚ) (d : ℕ) :=
    (degN curvature e d:ℚ) + r*degN rate e d + (2+w.m)*degN spin e d
  have aux (d : ℕ) : w.Cap L n (∏ i ∈ Finset.range d, w.u.jets i ^ digit e i)
      (t w.s d) (t w.m d) := by
    induction d with
    | zero => simpa [t,degN] using Cap.one w L n
    | succ d ih =>
      rw [Finset.prod_range_succ]
      convert Cap.mul hl ih (Cap.pow hl (h.jets d) (digit e d)) using 1 <;>
        simp only [t,degN,cost] <;> push_cast <;> ring
  rw [mono_eq_prod _ (le_max_left e 19)]
  have eq (r : ℚ) : t r (max e 19) = total r (2+w.m) e := by
    unfold t total
    rw [deg_large curvature (by intro i hi; unfold curvature; split_ifs <;> omega) _ _
        (le_max_right e 19),
      deg_large rate (by intro i hi; unfold rate; split_ifs <;> omega) _ _ (le_max_right e 19),
      deg_large spin (by intro i hi; unfold spin; split_ifs <;> omega) _ _ (le_max_right e 19)]
  simpa only [eq] using aux (max e 19)

theorem All.poly (h : w.All L) (hl : 0 ≤ L) {A B : ℚ} (hab : A ≤ B) (p : CPoly)
    (he : ∀ i ∈ p, total w.s (2+w.m) i.2 ≤ A ∧ total w.m (2+w.m) i.2 ≤ B) :
    w.Cap L n (eval w.u.jets p) A B := by
  induction p with
  | nil =>
    rw [eval_nil]
    refine ⟨hab,fun i _ => ?_⟩
    rw [Function.iterate_fixed (map_zero (derivative ℂ)) i]
    exact .zero _
  | cons i p ih =>
    rw [eval_cons]
    have hi := he i List.mem_cons_self
    exact (Cap.scalar hl (intCast_mem _ i.1) ((h.monomial hl i.2).mono hi.1 hi.2 hab)).add
      (ih (fun j hj => he _ (List.mem_cons_of_mem _ hj)))

end
end QS.ClockExclusion.Window
