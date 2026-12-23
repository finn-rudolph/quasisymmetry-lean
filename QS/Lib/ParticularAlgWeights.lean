module

public import QS.Lib.ParticularAlgOrigin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Solve the two Euler equations and choose the lowest weight of G.
Use conjugation on germs only to check reality of a constant at a place
where the angular numerator and G have the same order. -/

@[expose] public section

namespace QS.ParticularAlg

open TaylorField LaurentSeries

noncomputable section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Germ Γ} {D : Derivation ℂ Germ Germ}
  {k G U J d w x y : Germ}

structure Slots (D : Derivation ℂ Germ Germ) (k G U J d : Germ) where
  a : Germ
  b : Germ
  c : Germ
  j : Germ
  l : Germ
  g : G = a + b + c
  u : U = b / 2 + 2 * c
  ang : J = j + l
  profile : d * k^2 = -12 * c
  w0 : D a = 0
  w1 : 2 * D b = b
  w4 : D c = 2 * c
  j4 : D j = 2 * j
  j7 : 2 * D l = 7 * l
  rc : laurentConj c = c
  rj : laurentConj j = j

theorem relative_real (hw : laurentConj w = w) (hx : laurentConj x = x) :
    laurentConj (relative w x) = relative w x := by
  rw [relative_apply, map_div₀, ← derivative_laurentConj, hw, hx]

theorem d_num (D : Derivation ℂ Germ Germ) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n) = 0 := D.map_natCast n

/-- G has weights 0, 1/2 and 2. The angular numerator J has
weights 2 and 7/2. No choice of square root is required. -/
def splitEuler (hk : D k = k) (hd : D d = 0)
    (hu : D G = U) (hr : laurentConj (d * k^2) = d * k^2)
    (hj : laurentConj J = J) (hj' : laurentConj (D J) = D J)
    (hq : 4 * D U - 2 * U + d * k^2 = 0)
    (hc : 2 * D (D J) - 11 * D J + 14 * J = 0) : Slots D k G U J d := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  let c := -(d * k^2) / 12
  let b := 2 * U - 4 * c
  let j := (7 * J - 2 * D J) / 3
  have hc' : D c = 2 * c := by
    unfold c
    rw [D.leibniz_div, map_neg, D.leibniz, Origin.d_sq, hk, hd]
    simp only [smul_eq_mul, d_num D 12]
    ring
  have hb : 2 * D b = b := by
    unfold b
    simp only [map_sub, D.leibniz, d_num D 2, d_num D 4, smul_eq_mul, hc']
    unfold c
    linear_combination hq
  have hj4 : D j = 2 * j := by
    unfold j
    rw [D.leibniz_div]
    simp only [map_sub, D.leibniz, d_num D 3, d_num D 7, d_num D 2, smul_eq_mul]
    linear_combination (-1/3) * hc
  refine ⟨G - b - c, b, c, j, J - j, ?_, ?_, ?_, ?_, ?_, hb, hc', hj4, ?_, ?_, ?_⟩
  · ring
  · unfold b
    ring
  · ring
  · unfold c
    ring
  · rw [map_sub, map_sub, hu, hc']
    unfold b at hb ⊢
    linear_combination (-1/2) * hb
  · rw [map_sub, hj4]
    unfold j
    ring
  · rw [show c = -(d * k^2) / 12 from rfl, map_div₀, map_neg, hr, map_ofNat]
  · unfold j
    rw [map_div₀, map_sub, map_mul, map_mul, hj, hj', map_ofNat, map_ofNat, map_ofNat]

structure Leading (D : Derivation ℂ Germ Germ) (v : Valuation Germ Γ)
    (k G U J d : Germ) where
  t : Germ
  r : ℂ
  s : ℂ
  hn : t ≠ 0
  positive : 0 ≤ r.re
  real : s.im = 0
  norm : Res D v (G / t) 1
  radial : Res D v (U / 2 / t) r
  angular : Res D v (J / t) s
  size : v (k^2 / t) < 1 ∨ (v (k^2 / t) ≤ 1 ∧ 1 ≤ r.re)
  survives : v ((8 * G + 4 * U + d * k^2) / t) = 1

private theorem res_scale {a : ℂ} (h : Res D v x a) (b : ℂ) :
    Res D v (algebraMap ℂ Germ b * x) (b * a) := (Res.const _).mul h

namespace Slots

variable (S : Slots D k G U J d) (o : Origin k D v)

include o in
private theorem make_lead {t : Germ} (ht : t ≠ 0) {a b c j : ℂ}
    (ha : Res D v (S.a/t) a) (hb : Res D v (S.b/t) b) (hc : Res D v (S.c/t) c)
    (hj : Res D v (S.j/t) j) (hl : Res D v (S.l/t) 0)
    (he : a + b + c = 1) (hn : 8*a + 10*b + 4*c ≠ 0)
    (hr : 0 ≤ (b/4 + c).re) (hs : j.im = 0)
    (hsize : v (k^2/t) < 1 ∨ (v (k^2/t) ≤ 1 ∧ 1 ≤ (b/4+c).re)) :
    Nonempty (Leading D v k G U J d) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  refine ⟨⟨t, b/4+c, j, ht, hr, hs, ?_, ?_, ?_, hsize, ?_⟩⟩
  · rw [S.g, add_div, add_div, ← he]
    exact (ha.add hb).add hc
  · rw [S.u]
    convert (res_scale hb (1/4)).add hc using 1
    · rw [map_div₀, map_one, map_ofNat]
      ring
    · ring
  · rw [S.ang, add_div]
    simpa only [add_zero] using hj.add hl
  · refine Res.eq (D := D) ?_ o.bounded hn
    simp only [S.g, S.u, S.profile]
    convert ((res_scale ha 8).add (res_scale hb 10)).add (res_scale hc 4) using 1
    rw [map_ofNat, map_ofNat, map_ofNat]
    ring

include o in
private theorem equal_weight {x y : Germ} (hx : D x = 2 * x) (hy : D y = 2 * y)
    (rx : laurentConj x = x) (ry : laurentConj y = y) :
    ∃ c : ℂ, c.im = 0 ∧ x/y = algebraMap ℂ Germ c := by
  have hd : D (x/y) = 0 := by
    rw [D.leibniz_div, hx, hy, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨c, hc⟩ := o.constants _ hd
  have he : laurentConj (x/y) = x/y := by rw [map_div₀, rx, ry]
  rw [hc, LaurentSeries.algebraMap_apply] at he
  have he' := congrArg (fun f : Germ => f.coeff 0) he
  simp [laurentConj, coeff_laurentMap] at he'
  have hi := congrArg Complex.im he'
  simp at hi
  exact ⟨c, by linarith, hc⟩

include S o in
theorem leading (hg : G ≠ 0) : Nonempty (Leading D v k G U J d) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hk := Origin.d_sq D k
  rw [o.euler] at hk
  by_cases ha : S.a ≠ 0
  · have h₁ : Res D v (S.b/S.a) 0 := by
      apply o.res_quotient (n := 1) (by decide)
      rw [S.w0]
      push_cast
      linear_combination S.a * S.w1
    have h₄ (x : Germ) (h : D x = 2 * x) : Res D v (x/S.a) 0 := by
      apply o.res_quotient (n := 4) (by decide)
      rw [S.w0, h]
      push_cast
      ring
    have h₇ : Res D v (S.l/S.a) 0 := by
      apply o.res_quotient (n := 7) (by decide)
      rw [S.w0]
      push_cast
      linear_combination S.a * S.j7
    exact S.make_lead o ha (a := 1) (by rw [div_self ha]; exact Res.one)
      h₁ (h₄ _ S.w4) (h₄ _ S.j4) h₇ (by norm_num) (by norm_num) (by norm_num) (by simp)
      (.inl ((h₄ _ (by rw [hk]; ring)).lt o.bounded))
  push Not at ha
  by_cases hb : S.b ≠ 0
  · have h₃ (x : Germ) (h : D x = 2 * x) : Res D v (x/S.b) 0 := by
      apply o.res_quotient (n := 3) (by decide)
      rw [h]
      push_cast
      linear_combination -x * S.w1
    have h₆ : Res D v (S.l/S.b) 0 := by
      apply o.res_quotient (n := 6) (by decide)
      push_cast
      linear_combination S.b * S.j7 - S.l * S.w1
    exact S.make_lead o hb (a := 0) (b := 1) (by rw [ha, zero_div]; exact Res.zero)
      (by rw [div_self hb]; exact Res.one) (h₃ _ S.w4) (h₃ _ S.j4) h₆
      (by norm_num) (by norm_num) (by norm_num) (by simp)
      (.inl ((h₃ _ (by rw [hk]; ring)).lt o.bounded))
  push Not at hb
  have hc : S.c ≠ 0 := by simpa [S.g, ha, hb] using hg
  obtain ⟨j, hj, he⟩ := equal_weight o S.j4 S.w4 S.rj S.rc
  have h₃ : Res D v (S.l/S.c) 0 := by
    apply o.res_quotient (n := 3) (by decide)
    rw [S.w4]
    push_cast
    linear_combination S.c * S.j7
  have he' : D (k^2/S.c) = 0 := by
    rw [D.leibniz_div, hk, S.w4, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨m, hm⟩ := o.constants _ he'
  exact S.make_lead o hc (a := 0) (b := 0) (c := 1) (j := j)
    (by rw [ha, zero_div]; exact Res.zero) (by rw [hb, zero_div]; exact Res.zero)
    (by rw [div_self hc]; exact Res.one) (by rw [he]; exact Res.const _) h₃
    (by norm_num) (by norm_num) (by norm_num) hj (.inr ⟨hm.symm ▸ o.bounded m, by norm_num⟩)

end Slots

end

end QS.ParticularAlg
