module

public import QS.Proofs.FlatFrontierPeak
public import QS.Proofs.FlatFrontierSeqMode
import Mathlib.Tactic.Linarith

/-! Errors after the source gain are small compared to a peak. A transverse derivative of W need
only have the original first-order bound, since it is always paired with a
better-than-first-order error. -/

public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip FrontierSeq

theorem all_points {P : ℕ → ℝ → Prop}
    (h : ∀ m : ℕ → ℝ, ∀ᶠ i in atTop, P i (m i)) : ∀ᶠ i in atTop, ∀ m, P i m := by
  classical
  let m (i : ℕ) := if H : ∃ t, ¬ P i t then Classical.choose H else (0 : ℝ)
  filter_upwards [h m] with i hi t
  by_contra ht
  have he : ∃ z, ¬ P i z := ⟨_,ht⟩
  unfold m at hi
  rw [dite_eq_left he] at hi
  exact Classical.choose_spec he hi

variable {d : FlatCollar} {G : E3 → E3} {S : Plane → ℝ} {j : Fin 3} {q : Sample d}

theorem peak_error (ha : q.Big (field d j)) (hn : q.scale.Ord 0 (fun i => (q.n i : ℂ)))
    {k δ : ℝ} (hk : 1 < k) (hδ : 0 < δ) {E : ℕ → ℂ} (he : q.scale.Ord k E)
    {m : ℕ → ℝ} (hr : q.scale.Ord 1 (fun i => (orbit d G S (q.n i) (q.x i)).R (m i))) :
    ∀ᶠ i in atTop, ∀ B, Peak (orbit d G S (q.n i) (q.x i)) B →
      ‖modeRoot (q.n i)‖ * ‖E i‖ ≤ δ * B ∧
      ‖(orbit d G S (q.n i) (q.x i)).R (m i)‖ * ‖E i‖ ≤ B^2 := by
  have h1 := ((he.left hn).mul ha.recip).tendsto (by linarith)
  have h2 := (((hr.mul he).left hn).mul (ha.recip.mul ha.recip)).tendsto (by linarith)
  rw [← norm_zero (E := ℂ)] at hδ
  filter_upwards [h1.norm.eventually (ge_mem_nhds hδ),
    h2.norm.eventually (ge_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))] with i hi hi'
  intro B hB
  have hx := (field_le (d := d) (G := G) (S := S) (x := q.x i) (q.ne i) (q.m i) j).trans
    (mul_le_mul_of_nonneg_left (hB.fast _) (norm_nonneg _))
  have hl := root_ge (q.ne i)
  have hl' : 0 < ‖modeRoot (q.n i)‖ := zero_lt_one.trans_le hl
  have hs : ‖(q.n i : ℂ)‖ = ‖modeRoot (q.n i)‖^2 := by
    rw [← norm_pow,sq_root,norm_mul,Complex.norm_I,one_mul]
  have hpos := norm_pos_iff.mpr (ha.1 i)
  simp only [norm_mul,norm_inv,hs] at hi
  rw [← div_eq_mul_inv,div_le_iff₀ hpos] at hi
  simp only [norm_mul,norm_inv,hs] at hi'
  rw [norm_zero] at hδ
  constructor
  · apply le_of_mul_le_mul_left _ hl'
    have h := mul_le_mul_of_nonneg_left hx hδ.le
    change ‖modeRoot (q.n i)‖^2 * ‖E i‖ ≤ δ * ‖field d j (q.n i) (q.x i,q.m i)‖ at hi
    linarith
  · rw [← sq,inv_pow,← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hpos),one_mul] at hi'
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl')
    rw [← mul_pow]
    exact hi'.trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)

end QS.FrontierOrbit
