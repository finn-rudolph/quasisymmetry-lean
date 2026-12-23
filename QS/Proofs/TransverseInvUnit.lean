module

public import QS.Proofs.TransverseInvDominant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Non-resonant finite places. Only the signed cancellation of the spin with a bounded X and the
resonance ord X = -θ < 0 are left for the higher rows. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℝ F] [CharZero F]
variable {z : Jet F} {o : F → ℚ} {J u : F} {θ σ : ℚ}

theorem Over.speed_tilt (v : Over o) {q : ℚ} (h : Rates z) (hk : o z.K = 0)
    (hc : OrdGe o (2*z.r*z.T) q) : OrdGe o z.T q := by
  have hr := right_ne_zero_of_mul_eq_one h.unit
  have x := v.ge_div hc (mul_ne_zero two_ne_zero hr)
  rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hr),v.mul _ _ two_ne_zero hr,
    v.numOrd 2,v.recip h,hk,neg_zero,add_zero,sub_zero] at x
  exact x

namespace PlaceData

variable (h : PlaceData z o J u θ σ)
include h

theorem bounded_speed (hk : o z.K = 0) (hx : OrdGe o z.X 0) (ht : θ ≤ 0) :
    OrdGe o z.p 0 ∧ OrdGe o z.T 0 := by
  have v := h.over
  have s := h.sigma_pos
  constructor
  · simpa only [sub_add_cancel] using v.ge_add ((h.speed_unit hk).mono (by linarith)) hx
  · apply v.speed_tilt h.flow.toRates hk
    have d := (h.lower h.X hx).mono (by linarith : 0 ≤ 0-θ)
    rw [h.flow.dX] at d
    simpa only [sub_add_cancel,add_sub_cancel_left] using
      v.ge_sub (v.ge_add d (v.sq0 (h.reciprocal_unit hk))) (v.sq0 hx)

theorem weak_spin (hq : z.Q = 0) (hk : o z.K = 0) (ht : 0 < θ)
    {w : ℚ} (hw : -θ < w) (hx : OrdGe o z.X w) : OrdGe o z.G 0 := by
  right
  by_contra! hg
  let ε := min θ (min (-o z.G) (min σ (w+θ)))
  have he : 0 < ε := lt_min ht (lt_min (by linarith) (lt_min h.sigma_pos (by linarith)))
  have hε : ε ≤ θ := min_le_left _ _
  have e := le_min_iff.mp (show ε ≤ min (-o z.G) (min σ (w+θ)) from min_le_right _ _)
  have e' := le_min_iff.mp e.2
  have d := h.dominant hq hk he hε (by linarith) he.le le_rfl e'.1 (by linarith)
    (hx.mono (by linarith))
  have v := h.over
  have g : OrdGe o z.G (o z.G) := Or.inr le_rfl
  have xp := v.ge_mul (v.times (v.num 2) (v.square hx)) g
  have four := v.ge_sub d (xp.mono (by linarith))
  rw [add_sub_cancel_right] at four
  obtain ⟨n,e1⟩ := h.leading h.G h.spin hg.ne
  obtain ⟨m,e2⟩ := h.leading (h.closed _ h.G) n (by linarith)
  have n4 : (4:F) ≠ 0 := by norm_num
  apply four.false_of_exact (mul_ne_zero n4 m) rfl
  rw [v.mul _ _ n4 m,v.numOrd 4,e2,e1]
  linarith

theorem weak_tilt (hq : z.Q = 0) (hk : o z.K = 0) (ht : 0 < θ)
    {w : ℚ} (hw : -θ < w) (hx : OrdGe o z.X w) :
    OrdGe o z.X 0 ∧ OrdGe o z.G 0 := by
  have g := h.weak_spin hq hk ht hw hx
  refine ⟨?_,g⟩
  by_cases n : z.X = 0
  · exact Or.inl n
  right
  by_contra! hn
  have v := h.over
  have l := h.speed_unit hk
  have s := h.sigma_pos
  have p : OrdGe o z.p (-θ) := by
    simpa only [sub_add_cancel] using v.ge_add (l.mono (by linarith : -θ ≤ -θ+σ))
      (hx.mono hw.le)
  have t : OrdGe o z.T (-θ) := v.components (g.mono (by linarith)) p le_rfl
  have w' := hx.resolve_left n
  obtain ⟨nz,x⟩ := h.leading h.X n hn.ne
  have a := v.times (v.mul0 (v.num 2) (h.reciprocal_unit hk)) t
  have r := v.sq0 (h.reciprocal_unit hk)
  have b' := v.square (show OrdGe o z.X (o z.X) from Or.inr le_rfl)
  have d' : OrdGe o (z.D z.X) (min (2*o z.X) (-θ)) := by
    rw [h.flow.dX]
    exact v.ge_sub (v.ge_add (b'.mono (min_le_left _ _)) (a.mono (min_le_right _ _)))
      (r.mono ((min_le_right _ _).trans (by linarith)))
  exact d'.false_of_exact nz x (lt_min (by linarith) (by linarith))

theorem strong_spin (hk : o z.K = 0) (hn : z.X ≠ 0) (hx : o z.X < 0) (ht : o z.X < -θ) :
    o z.G = 4*o z.X := by
  have v := h.over
  have x : OrdGe o z.X (o z.X) := Or.inr le_rfl
  have l := h.speed_unit hk
  have s := h.sigma_pos
  have p : OrdGe o z.p (o z.X) := by
    simpa only [sub_add_cancel] using v.ge_add (l.mono (by linarith : o z.X ≤ -θ+σ)) x
  have d := h.lower h.X x
  have a := v.ge_add (d.mono (min_le_left _ 0)) ((v.sq0 (h.reciprocal_unit hk)).mono
    (min_le_right (o z.X-θ) _))
  have xx : o (-(z.X^2)) = 2*o z.X := by rw [v.neg (pow_ne_zero _ hn),v.pow hn]; norm_num
  have c := v.add_exact (neg_ne_zero.mpr (pow_ne_zero 2 hn)) xx a
    (lt_min (by linarith) (by linarith))
  rw [h.flow.dX,sub_add_cancel,neg_add_cancel_left] at c
  have nr := right_ne_zero_of_mul_eq_one h.flow.unit
  have nt := right_ne_zero_of_mul c.1
  have e := c.2
  rw [v.mul _ _ (mul_ne_zero two_ne_zero nr) nt,v.mul _ _ two_ne_zero nr,
    v.numOrd 2,v.recip h.flow.toRates,hk] at e
  have t : o (z.T^2) = 4*o z.X := by rw [v.pow nt]; norm_num; linarith
  rw [Jet.G,add_comm]
  exact (v.add_exact (pow_ne_zero _ nt) t (v.square p) (by linarith)).2

theorem strong_absurd (hq : z.Q = 0) (hk : o z.K = 0) (hn : z.X ≠ 0)
    (hx : o z.X < 0) (ht : o z.X < -θ) : False := by
  have e := h.strong_spin hk hn hx ht
  let ε := min (-o z.X) (-o z.X-θ)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have a : ε ≤ -o z.X := min_le_left _ _
  have b : ε ≤ -o z.X-θ := min_le_right _ _
  have x : OrdGe o z.X (o z.X) := Or.inr le_rfl
  have d := h.dominant hq hk he a (by linarith) (le_refl 0) he.le h.sigma_pos.le (by linarith)
    (x.mono (by linarith))
  have v := h.over
  have g : OrdGe o z.G (o z.G) := Or.inr le_rfl
  have d2 := h.lower (h.closed _ h.G) (h.lower h.G g)
  have c := v.ge_sub d ((v.times (v.num 4) d2).mono (by linarith))
  rw [add_sub_cancel_left] at c
  apply c.false_of_exact (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn)) h.spin) rfl
  rw [v.mul _ _ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn)) h.spin,
    v.mul _ _ two_ne_zero (pow_ne_zero 2 hn),v.numOrd 2,v.pow hn]
  norm_num
  linarith

end PlaceData

end

end QS.RankTransverse.V
