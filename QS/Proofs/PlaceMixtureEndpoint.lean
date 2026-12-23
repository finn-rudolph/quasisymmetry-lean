module

public import QS.Lib.ParticularPlacePairFinal
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The boundary of the bilinear test. Specialize ParticularPlacePairFace to Q, retaining the
independent terms six weights below the leading bilinear part. Their leading value vanishes by
j² = −1. This permits ord(Rq) = 2 ord(k). -/

@[expose] public section

namespace QS.PressurePlace.Face

open Cert Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {t s g : F} {v : Valuation F ℤᵐ⁰}
  {w u q : ℕ → ℤ} {A B G d : ℤ} {z : ℕ → F} {a : ℕ → ℂ} {p : CPoly}

theorem Chart.sharp (l : Chart v t s w u (shift g q z) a)
    (hg : g ≠ 0) (hv : v g < 1)
    (ht : v (t⁻¹ * g ^ 4) < 1) (hs : v (s⁻¹ * g ^ 4) < 1)
    {b : ℂ} (hp : HasLimit v (t⁻¹ * (s⁻¹ * g ^ 6)) b)
    (hb : pairGood w u q G p = true) (hz : eval z p = 0)
    (h₀ : eval a (top3 w u q 0 0 (G-6) p) = 0) :
    eval a (top3 w u q (-1) (-1) G p) = 0 := by
  suffices he : HasLimit v (t ^ (-1 : ℤ) * (s ^ (-1 : ℤ) * (g ^ G * eval z p)))
      (eval a (top3 w u q (-1) (-1) G p) + b*eval a (top3 w u q 0 0 (G-6) p)) by
    rw [hz,mul_zero,mul_zero,mul_zero,h₀,mul_zero,add_zero] at he
    exact he.unique (limit_zero.mpr (by simp)) l.place
  clear hz h₀
  induction p with
  | nil => simp [HasLimit,top3]
  | cons e p ih =>
    simp only [pairGood,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
    have hx : HasLimit v (t ^ (-1 : ℤ) * (s ^ (-1 : ℤ) * (g ^ G * mono z e.2)))
        ((if (deg w e.2 = -1 ∧ deg u e.2 = -1) ∧ deg q e.2 = G then mono a e.2 else 0) +
          b*(if (deg w e.2 = 0 ∧ deg u e.2 = 0) ∧ deg q e.2 = G-6 then mono a e.2 else 0)) := by
      rcases hb.1 with h | h | h | h
      · rw [ite_eq_right (by omega : ¬((deg w e.2 = 0 ∧ deg u e.2 = 0) ∧ deg q e.2 = G-6)),
          mul_zero,add_zero]
        exact l.triple_limit hg hv h.1 h.2.1 h.2.2
      · rw [ite_eq_right (by omega : ¬((deg w e.2 = 0 ∧ deg u e.2 = 0) ∧ deg q e.2 = G-6)),
          mul_zero,add_zero]
        exact l.pair_low (A := 0) (B := -1) (d := 4) hg hv (by decide) (by simpa using ht) h
      · rw [ite_eq_right (by omega : ¬((deg w e.2 = 0 ∧ deg u e.2 = 0) ∧ deg q e.2 = G-6)),
          mul_zero,add_zero]
        exact l.pair_low (A := -1) (B := 0) (d := 4) hg hv (by decide) (by simpa using hs) h
      rw [ite_eq_right (by omega : ¬((deg w e.2 = -1 ∧ deg u e.2 = -1) ∧ deg q e.2 = G)),zero_add]
      have he := hp.mul (l.triple_limit hg hv h.1 h.2.1 h.2.2) l.place
      convert he using 1
      rw [zpow_zero,zpow_zero,one_mul,one_mul,zpow_neg_one,zpow_neg_one,
        zpow_sub₀ hg,zpow_ofNat]
      field_simp
    have hc : HasLimit v (e.1 : F) (e.1 : ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1 : ℂ)
    have he := (hc.mul hx l.place).add (ih hb.2)
    rw [eval_cons,mul_add,mul_add,mul_add,mul_left_comm (g ^ G),
      mul_left_comm (s ^ _),mul_left_comm (t ^ _)]
    convert he using 1
    simp only [top3,List.filter_cons,decide_eq_true_eq]
    split_ifs <;> (try simp only [eval_cons]) <;> ring

open Formula

theorem sharp_Q :
    checked bothModel (top3 firstJet lastJet bothJet 0 0 (8-6) (both rowQ)) (add (c 1) (c (-1))) = true := by
  decide +kernel

theorem sharp_pivot {e : ℕ → ℂ} {J : ℂ} {a b : ℚ} (hj : J^2 = -1)
    (hn : e 2*e 3 = 1) (ha : 0 < a) (hd : a+b = 2)
    (hq : eval (putSign J (bothData e (J*e 2) a b)) (bothTop 8 rowQ) = 0) : False := by
  have eq := checked_ok both_q_test (args e 1 J a b 1) (by simp [args]) hn hj
  rw [both_match,hq,bothQ,val] at eq
  have h2 := left_ne_zero_of_mul_eq_one hn
  have h₀ := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val,args,power,h2])
  norm_num only [val,args,val_power] at h₀
  have hs : (a:ℂ)+b = 2 := by exact_mod_cast hd
  rw [hs] at h₀
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  exact hn (by linear_combination -h₀)

end QS.PressurePlace.Face

namespace QS.PressurePlace

open Cert Face Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {J : ℂ} {v : Valuation F ℤᵐ⁰} {R q : F} {u : ℕ → ℂ}

/-- On the boundary both signed components cannot vanish. -/
theorem sharp_exclusion (m : Motion h (u 2) x p Y) (hn : u 2 * u 3 = 1)
    (hq : eval (jet h x p Y u) rowQ = 0)
    (hv : IsPlace v) (hk : v k < 1) (hj : J ^ 2 = -1)
    (hx : HasLimit v (k ^ 2 * x) (J * u 2))
    (h1 : R + q = p) (h2 : q + q = p - algebraMap ℂ F J * Y)
    (hr₀ : v R < 1) (hs₀ : v q < 1) (hg : v (R*q) = v (k^2)) : False := by
  have nk := pow_ne_zero 2 m.nk
  have pk : 0 < v (k^2) := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nk)
  have pq : 0 < v (R*q) := by rwa [hg]
  have ⟨nr,nq⟩ := mul_ne_zero_iff.mp (v.ne_zero_iff.mp pq.ne')
  have hp := mul_small (sq_zero hk).le (show v p < 1 by rw [← h1]; exact v.map_add_lt hr₀ hs₀)
  have hr' : v (k^2) < v R := by
    rw [← hg,map_mul]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nr)) hs₀
  have hs' : v (k^2) < v q := by
    rw [← hg,map_mul,mul_comm]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nq)) hr₀
  have hk' := (ord_pos m.nk).mpr hk
  let a := ord v R / ord v k
  let b := ord v q / ord v k
  have ha : 0 < a := div_pos ((ord_pos nr).mpr hr₀) hk'
  have hd : a + b = 2 := by
    have hh : ord v (R*q) = ord v (k^2) := by simp only [ord,hg]
    rw [(ord_isOrder v).mul R q nr nq,(ord_isOrder v).pow m.nk] at hh
    unfold a b
    rw [← add_div,hh,mul_div_cancel_right₀ _ hk'.ne']
    norm_num
  have hl := (limit_zero.mpr hp).sub hx
  rw [← mul_sub, ← m.log_k, zero_sub] at hl
  have l := h.scale hv nk (sq_zero hk) m.nk hk'.ne' (hl.reg hv)
  have ht := Scale.log_mul m.nk m.nk hl hl
  rw [← sq, show -(J * u 2) + -(J * u 2) = -(2 * (J * u 2)) by ring] at ht
  have hr := l.log m.nk hk'.ne' hl nr
  have hs := l.log m.nk hk'.ne' hl nq
  rw [← Rat.cast_div, neg_mul] at hr hs
  have L := (pair_chart u l m.nk hx ht nr nq (mul_small (sq_zero hk).le hr₀)
    (mul_small (sq_zero hk).le hs₀) hr hs).shift_sign J
  apply sharp_pivot hj hn ha hd
  have H : v ((k^2*R)⁻¹*((k^2*q)⁻¹*k^6)) ≤ 1 := by
    rw [show (k^2*R)⁻¹*((k^2*q)⁻¹*k^6) = k^2/(R*q) by field_simp [m.nk],map_div₀,
      div_le_one₀ pq,hg]
  obtain ⟨b₀,h₀⟩ := h.residue hv H
  refine L.sharp m.nk hk ?_ ?_ h₀ both_q_bound (both_zero sign_Q both_q hj h1 h2 hq) ?_
  · rw [show (k^2*R)⁻¹*k^4 = k^2/R by field_simp [m.nk],map_div₀,
      div_lt_one₀ (pk.trans hr')]
    exact hr'
  · rw [show (k^2*q)⁻¹*k^4 = k^2/q by field_simp [m.nk],map_div₀,
      div_lt_one₀ (pk.trans hs')]
    exact hs'
  have he := checked_ok sharp_Q (args u 1 J a b 1) (by simp [args]) hn hj
  rw [both_match] at he
  exact he.trans (by simp [Formula.val])

end QS.PressurePlace
