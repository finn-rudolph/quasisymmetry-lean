module

public import QS.Lib.ParticularAlgQuadratic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Force the residue of z to vanish by comparing over k=0.
At the original place the linear term then dominates, including
when z is already strictly small. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

noncomputable section

variable {k p x G H d j z q : Germ} {v : ValuationSubring Germ}

theorem FixedNear {a : Germ} (ha : Fixed a)
    (hv : ∀ c : ℂ, v.valuation (algebraMap ℂ Germ c) ≤ 1) : Near v.valuation a a := by
  obtain ⟨c, rfl⟩ := relative_constants one_ne_zero _ ha
  exact .refl (hv c)

theorem FixedSmall {a : Germ} (ha : Fixed a)
    (hv : ∀ c : ℂ, v.valuation (algebraMap ℂ Germ c) ≤ 1)
    (h : Near v.valuation a 0) : a = 0 := by
  obtain ⟨c, rfl⟩ := relative_constants one_ne_zero _ ha
  by_cases hc : c = 0
  · simp [hc]
  have ht := h.diff
  rw [sub_zero, Spectrum.val_const _ hv hc] at ht
  exact (lt_irrefl _ ht).elim

theorem linear_near {Y Y' : Germ} (hy : Near v.valuation Y Y')
    (hh : Near v.valuation H H) (hd : Near v.valuation d d) :
    Near v.valuation (linear Y H d) (linear Y' H d) := by
  have m := fun (n : ℕ) [n.AtLeastTwo] => Near.num n v.valuation
  exact (m 6).neg.mul ((((((m 32).mul (hh.pow 2)).sub
    ((((m 32).mul hh).mul hd).mul hy)).sub (((m 8).mul hh).mul hy)).add
    (((m 12).mul (hd.pow 2)).mul (hy.pow 2))).add (hy.pow 2))

theorem quadratic_near {Y Y' : Germ} (hy : Near v.valuation Y Y')
    (hh : Near v.valuation H H) (hd : Near v.valuation d d) (hj : Near v.valuation j j) :
    Near v.valuation (quadratic Y H d j) (quadratic Y' H d j) :=
  ((Near.num 12 _).mul hj).mul ((((Near.num 8 _).neg.mul hh).add
    (((Near.num 2 _).mul hd).mul hy)).add hy)

private theorem linear_zero (hh : H ≠ 0) : linear 0 H d ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  simp [linear, hh]

theorem compare_zero (hk : Transcendental ℂ k) (hh : Fixed H) (hn : H ≠ 0)
    (hj : Fixed j) (hd : Fixed d) (hq : Fixed q) (ht : test (k^2) H d j (q*k^2) = 0) :
    q = 0 ∧ linear (k^2) H d ≠ 0 := by
  obtain ⟨V, hv, hk₀⟩ := over_zero hk
  have hy : Near V.valuation (k^2) 0 := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (Near.zero hk₀).pow 2
  have ha := FixedNear hh hv
  have hb := FixedNear hd hv
  have hc := FixedNear hj hv
  have he := linear_near hy ha hb
  have hf := quadratic_near hy ha hb hc
  have hr := FixedNear hq hv
  have h₀ : Fixed (linear 0 H d) := by
    simpa [linear] using ((show Fixed (-6) from by rw [Fixed, map_neg, d_num _ 6, neg_zero]).mul
      ((Speed.fixed_num 32).mul hh.sq))
  have hl : linear (k^2) H d ≠ 0 := by
    intro hu
    rw [hu] at he
    exact linear_zero hn (FixedSmall h₀ hv he.symm)
  refine ⟨?_, hl⟩
  let a := -6*d*j*(2*d-1)*(4*d-1)
  have hg : a*(k^2)^2 + linear (k^2) H d*q + quadratic (k^2) H d j*q^2*k^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne_zero)
    unfold a
    unfold test constant at ht
    linear_combination ht
  have h₁ : Near V.valuation a a :=
    ((((Near.num 6 _).neg.mul hb).mul hc).mul
      (((Near.num 2 _).mul hb).sub (.refl (by simp)))).mul
      (((Near.num 4 _).mul hb).sub (.refl (by simp)))
  have hx := ((h₁.mul (hy.pow 2)).add (he.mul hr)).add ((hf.mul (hr.pow 2)).mul hy)
  rw [hg, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, mul_zero, add_zero] at hx
  exact (mul_eq_zero.mp (FixedSmall (h₀.mul hq) hv hx.symm)).resolve_left (linear_zero hn)

private theorem coefficients {Y : Germ} (hy : Y ∈ alg k) (hh : H ∈ alg k)
    (hd : d ∈ alg k) (hj : j ∈ alg k) :
    constant Y d j ∈ alg k ∧ linear Y H d ∈ alg k ∧ quadratic Y H d j ∈ alg k := by
  unfold constant linear quadratic
  constructor
  · exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 6)) hd) hj)
      (pow_mem hy 3)) (sub_mem (mul_mem (ofNat_mem _ 2) hd) (one_mem _)))
      (sub_mem (mul_mem (ofNat_mem _ 4) hd) (one_mem _))
  constructor
  · exact mul_mem (neg_mem (ofNat_mem _ 6)) (add_mem (add_mem (sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 32) (pow_mem hh 2))
      (mul_mem (mul_mem (mul_mem (ofNat_mem _ 32) hh) hd) hy))
      (mul_mem (mul_mem (ofNat_mem _ 8) hh) hy))
      (mul_mem (mul_mem (ofNat_mem _ 12) (pow_mem hd 2)) (pow_mem hy 2))) (pow_mem hy 2))
  · exact mul_mem (mul_mem (ofNat_mem _ 12) hj) (add_mem (add_mem
      (mul_mem (neg_mem (ofNat_mem _ 8)) hh) (mul_mem (mul_mem (ofNat_mem _ 2) hd) hy)) hy)

theorem dominant (hk : Transcendental ℂ k) (hh : Fixed H) (hn : H ≠ 0)
    (hj : Sign j) (hd : Fixed d) (hq : Fixed q) (hg : G ≠ 0) (he : G = H-k^2/4)
    (h : Pole k x v) (hs : Size v.valuation p x)
    (hz : Near v.valuation z (q*k^2)) (hv : v.valuation z * v.valuation p = v.valuation x^2)
    (hm : v.valuation (main k G d j z) * v.valuation p ≤ v.valuation x) : False := by
  have hy := pow_mem (self_mem k) 2
  have hb : G ∈ alg k := he.symm ▸ sub_mem (hh.mem k) (div_mem hy (ofNat_mem _ 4))
  have ht : v.valuation (test (k^2) H d j z) * v.valuation p ≤ v.valuation x := by
    rw [← polynomial hj hg he, map_mul, map_pow, h.base_unit _ hb hg, one_pow, one_mul]
    exact hm
  have hu : v.valuation (test (k^2) H d j z) < 1 := by
    by_contra! h₁
    exact (not_le_of_gt hs.strict) ((le_mul_of_one_le_left zero_le h₁).trans ht)
  obtain ⟨hc, hl, hu'⟩ := coefficients hy (hh.mem k) (hd.mem k) (hj.fixed.mem k)
  have hm' := mul_mem (hq.mem k) hy
  have hr := ((h.base hc).add ((h.base hl).mul hz)).add ((h.base hu').mul (hz.pow 2))
  have ht₀ := h.eq (add_mem (add_mem hc (mul_mem hl hm')) (mul_mem hu' (pow_mem hm' 2)))
    (zero_mem _) (hr.symm.trans (Near.zero hu))
  obtain ⟨hq₀, hl₀⟩ := compare_zero hk hh hn hj.fixed hd hq ht₀
  rw [hq₀, zero_mul] at hz ht₀
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at ht₀
  have hu₁ : v.valuation (quadratic (k^2) H d j * z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (h.base hu').le)
      (by simpa using hz.diff)
  have hu₂ := h.base_unit _ hl hl₀
  rw [test, ht₀, zero_add, pow_two z, ← mul_assoc, ← add_mul, map_mul, add_comm,
    v.valuation.map_add_eq_of_lt_right (hu₁.trans_eq hu₂.symm), hu₂, one_mul, hv] at ht
  exact (lt_irrefl _ ((by simpa using pow_lt_pow_right₀ hs.large (show 1 < 2 by decide) :
    v.valuation x < v.valuation x^2).trans_le ht))

end

end QS.ParticularAlg.Joint
