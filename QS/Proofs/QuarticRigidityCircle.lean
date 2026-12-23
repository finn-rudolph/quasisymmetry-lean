module

public import QS.Data.QuarticRigidityCircleCert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real circle at constant curvature, without Laurent expansions or division by T.

Differentiate x² + T² = H four times. The two integer identities in
CircleCert eliminate these derivatives from T · 3Q₂ and T⁸ · 24C₃₂.
At x² = H - T² split into even and odd parts in x. The even coefficients
of degrees 3, 2 in the first and 11 in the second give 66k² + 576H = 0. -/

@[expose] public section

namespace QS.Quartic

open QS.Cert PressureInput Tables

namespace Tables

noncomputable section

def chart (d : PressureData) (H l : ℝ) (i : ℕ) : ℝ :=
  if i = 10 then H else coords d (jets d) i l

def center (d : PressureData) (k H : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then k else if i = 1 then k⁻¹ else if i = 10 then H
  else if 4 ≤ i ∧ i < 12 then 1 else value d.profiles i

variable {d : PressureData} {J : Set ℝ} {k H : ℝ}

theorem guard_eval {v : ℕ → ℝ} (hk : v 0 * v 1 = 1) (hn : v 2 * v 3 = 1) :
    eval v guardK = 0 ∧ eval v guardN = 0 := by
  simp only [guardK, guardN, eval_cons, eval_nil, mono_zero,
    mono_add_unit v (256 ^ 0) 1 (by decide), mono_add_unit v (256 ^ 2) 3 (by decide),
    mono_unit, hk, hn]
  norm_num

theorem center_guards (h : FixedK d J k) :
    eval (center d k H) guardK = 0 ∧ eval (center d k H) guardN = 0 :=
  guard_eval (mul_inv_cancel₀ h.pos.ne') (mul_inv_cancel₀ h.regular.transverse)

theorem chart_zero {l : ℝ} {p : CPoly} (hp : p.all (fun t => digit t.2 10 == 0) = true)
    (hz : val (coords d (jets d)) l p = 0) : eval (chart d H l) p = 0 :=
  (Project.replace (w := fun i => coords d (jets d) i l) (fun u hu => by simp [chart, hu]) hp).trans hz

theorem circle_zero (h : FixedK d J k) (he : ∀ l ∈ J, d.x l ^ 2 + d.Yc l ^ 2 = H) :
    ∀ l ∈ J, eval (chart d H l) rq = 0 ∧ eval (chart d H l) rc = 0 := by
  have h0 : ∀ l ∈ J, val (coords d (jets d)) l norm0 = H := by
    intro l hl
    simp only [val, norm0, eval_cons, eval_nil, mono_add_unit _ (256 ^ 4) 4 (by decide),
      mono_add_unit _ (256 ^ 6) 6 (by decide), mono_unit, Int.cast_one, one_mul, add_zero]
    change d.Yc l * d.Yc l + d.x l * d.x l = H
    rw [add_comm, ← sq, ← sq, he l hl]
  have e := jet_env h
  have h1 := deriv_vanishes e step1 supp1 h0
  have h2 := deriv_vanishes e step2 supp2 h1
  have h3 := deriv_vanishes e step3 supp3 h2
  have h4 := deriv_vanishes e step4 supp4 h3
  intro l hl
  have hg := e.guards l hl
  have hg' := guard_eval (v := chart d H l) hg.1 hg.2
  have hc : eval (chart d H l) circleEq = 0 := by
    simp only [circleEq, eval_cons, eval_nil, mono_add_unit _ (256 ^ 4) 4 (by decide),
      mono_add_unit _ (256 ^ 6) 6 (by decide), mono_unit, Int.cast_one, Int.cast_neg,
      one_mul, neg_one_mul, add_zero]
    change d.Yc l * d.Yc l + (d.x l * d.x l + -H) = 0
    rw [← he l hl]
    ring
  have hq := jq2_val h l hl
  have hr := jc32_val h l hl
  rw [(h.rows.1.2 l hl).1, mul_zero] at hq
  rw [(h.rows.1.2 l hl).2.1, mul_zero] at hr
  exact ⟨rq_zero (chart_zero jq2_free hq) (chart_zero norm2_free (h2 l hl))
      (chart_zero norm1_free (h1 l hl)) hc,
    rc_zero (chart_zero jc32_free hr) (chart_zero norm4_free (h4 l hl))
      (chart_zero norm3_free (h3 l hl)) (chart_zero norm2_free (h2 l hl))
      (chart_zero norm1_free (h1 l hl)) hc hg'.1 hg'.2⟩

theorem circle_coeff (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0)
    (he : ∀ l ∈ J, d.x l ^ 2 + d.Yc l ^ 2 = H) {p : CPoly} (hp : circleReduced p = true)
    (hz : ∀ l ∈ J, eval (chart d H l) p = 0) (e : ℕ) :
    eval (center d k H) (Project.select p 4 6 e) = 0 := by
  rw [← Project.coeff_part]
  suffices Project.part p 4 6 0 (center d k H) = 0 by rw [this, Polynomial.coeff_zero]
  apply h.even_zero hx he (q := Project.part p 4 6 1 (center d k H))
  intro l hl
  rw [← hz l hl]
  symm
  apply Project.project
  intro t ht
  simp only [circleReduced, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hle, ha, hb, hc, hd, hf⟩ := hp t ht
  refine ⟨hle, ?_⟩
  intro u hu
  by_cases h4 : u = 4
  · subst u
    change d.Yc l = 1 * (if (4 : ℕ) = 4 then d.Yc l else 1) * (if (4 : ℕ) = 6 then d.x l else 1)
    simp
  by_cases h6 : u = 6
  · subst u
    change d.x l = 1 * (if (6 : ℕ) = 4 then d.Yc l else 1) * (if (6 : ℕ) = 6 then d.x l else 1)
    simp
  have hm : 4 ≤ u ∧ u < 12 → u = 10 := by
    intro _
    have h5 : u ≠ 5 := by rintro rfl; contradiction
    have h7 : u ≠ 7 := by rintro rfl; contradiction
    have h8 : u ≠ 8 := by rintro rfl; contradiction
    have h9 : u ≠ 9 := by rintro rfl; contradiction
    have h11 : u ≠ 11 := by rintro rfl; contradiction
    omega
  simp only [h4, h6, ite_false, mul_one, chart, coords, center, h.const l hl]
  split_ifs <;> first | rfl | omega

end

end Tables

theorem FixedK.exclude_norm {d : PressureData} {J : Set ℝ} {k H : ℝ} (h : FixedK d J k)
    (hx : ∀ l ∈ J, deriv d.x l ≠ 0) (he : ∀ l ∈ J, d.x l ^ 2 + d.Yc l ^ 2 = H) : False := by
  have hz := circle_zero h he
  have hq := circle_coeff h hx he rq_red (fun l hl => (hz l hl).1)
  have hr := circle_coeff h hx he rc_red (fun l hl => (hz l hl).2)
  have hg := center_guards (H := H) h
  have ht : eval (center d k H) guardT = 0 := by
    simp only [guardT, eval_cons, eval_nil, mono_zero, mono_unit]
    have ht' : center d k H 4 = 1 := rfl
    rw [ht']
    norm_num
  have hu := positive_zero (hq 3) (hq 2) (hr 11) ht hg.1 hg.2
  change eval (center d k H) [(66, 256 ^ 0 + 256 ^ 0), (576, 256 ^ 10)] = 0 at hu
  simp only [eval_cons, eval_nil, mono_add_unit _ (256 ^ 0) 0 (by decide), mono_unit] at hu
  have hk : center d k H 0 = k := rfl
  have hh : center d k H 10 = H := rfl
  rw [hk, hh] at hu
  push_cast at hu
  obtain ⟨t, ht⟩ := h.nonempty
  have hH : 0 ≤ H := (he t ht) ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_pos_of_pos h.pos]

end QS.Quartic
