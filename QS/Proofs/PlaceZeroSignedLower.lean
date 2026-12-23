module

public import QS.Proofs.PlaceZeroSignedScale
public import QS.Proofs.PlaceZeroSignedSlowH
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! If s has a pole and W is regular, its reciprocal t = 1/s is a scale with
Dt tending to -1. This removes the speed parameter in all remaining tests. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F} {X P Z a b : ℂ}

structure Lower (h : Curve F k) (v : Valuation F ℤᵐ⁰) (s L t : F) (P : ℂ) : Prop where
  hk : v k < 1
  scale : Scale h v t
  interval : v (k ^ (2 : ℤ) / t) < 1
  log : HasLimit v (t * (h.diff t / t)) (-1)
  tilt : HasLimit v (t*s) 1
  speed : HasLimit v (t*L) P

theorem Data.lower (d : Data h u J s L W) (hv : IsPlace v) (hk : v k < 1)
    (hs : v (k ^ 2 * s) < 1) (hp : 1 < v s) (hw : v W ≤ 1) :
    ∃ P, Lower h v s L s⁻¹ P := by
  have ns := pole_ne hp
  have ht := limit_inv_pole hp
  have hr := (reg_pow (hv.const_le (u 2)) 2)
  have hc := reg_mul (reg_mul hv.two.le (hv.const_le (J*u 2))) hw
  have hsmall := v.map_add_le hr hc
  have hsq : 1 ≤ v (s ^ 2) := by rw [map_pow]; exact one_le_pow₀ hp.le
  have hd : v (h.diff s) ≤ v (s ^ 2) := by
    rw [d.tilt, add_assoc]
    exact v.map_add_le le_rfl (hsmall.trans hsq)
  rw [h.log_eq hv d.nk ((ord_pos d.nk).mpr hk).ne' ns (ord_ne_of_pole hp), d.log,
    sq, map_mul] at hd
  have hl : v (s⁻¹ * L) ≤ 1 := by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans hp)]
    exact le_of_mul_le_mul_right hd (zero_lt_one.trans hp)
  obtain ⟨P,hP⟩ := h.residue hv hl
  refine ⟨P,hk,d.make_scale hv hk (inv_ne_zero ns) (limit_zero.mp ht) hl,?_,
    h.log_inv ns ?_,limit_inv_mul v ns,hP⟩
  · simpa using hs
  have he := ((limit_inv_mul v ns).pow hv 2).add (limit_zero.mpr
    (mul_small hsmall (sq_zero (limit_zero.mp ht))))
  rw [one_pow, add_zero] at he
  convert he using 1
  rw [d.tilt]
  field_simp
  ring

namespace Lower

variable (l : Lower h v s L t P) (d : Data h u J s L W)
include l d

theorem read (hw : v W ≤ 1) (hp : Projected (inputs h u J s L W)) :
    v W < 1 ∧ u 35 ^ 2 - 3 * J * u 26 = 0 := by
  obtain ⟨Z,hZ⟩ := h.residue l.scale.place hw
  have h1 : HasLimit v (t * (h.diff 1 / 1)) (-0) := by
    have hd : h.diff 1 = 0 := by simpa using h.diff_const 1
    simp [hd, HasLimit]
  have ch : Chart v k t wK (wS 0) (inputs h u J s L W) (values u J 1 P Z 1 1 0) :=
    jet_chart₂ u J (D := t) (W := t) (V := 1) d.nk l.scale.ne l.hk l.scale.small
      (by simp) (by simp) (by simp) l.scale l.log l.log h1 (by simpa using l.tilt)
      l.speed (by simpa using hZ)
  obtain ⟨rfl,hK⟩ := regular_lead d.hn d.hj
    (edge_value d.hn d.hj q_reg ch l.interval hp.q)
    (edge_value d.hn d.hj c_reg ch l.interval hp.c)
  exact ⟨limit_zero.mp hZ, hK⟩

theorem improve (hw : v W < 1) (hp : Projected (inputs h u J s L W))
    (hb : u 26 = 0) (hi : u 35 = 0) : v W ≤ v t := by
  by_contra! he
  have nt := l.scale.ne
  have nw := v.ne_zero_iff.mp (ne_of_gt (zero_le.trans_lt he))
  let g := t / W
  have ng := div_ne_zero nt nw
  have hg : v g < 1 := by rw [map_div₀, div_lt_one₀ (zero_le.trans_lt he)]; exact he
  have hg' : ord v g < (1 : ℤ) * ord v t := by
    rw [(ord_isOrder v).div nt nw, Int.cast_one, one_mul]
    exact sub_lt_self _ ((ord_pos nw).mpr hw)
  have ht := (ord_pos nt).mpr l.scale.small
  have hδ : 0 < ord v W / ord v t := div_pos ((ord_pos nw).mpr hw) ht
  let δ := ord v W / ord v t
  have hd := h.log_inv nw (l.scale.log nt ht.ne' l.log nw)
  rw [← Rat.cast_div, neg_one_mul] at hd
  have ch : Chart v k t wK (wS (-1)) (shift g wW (inputs h u J s L W))
      (values u J 1 P 1 1 1 (-(δ : ℂ))) :=
    jet_chart u J (D := t) (W := t) (V := W⁻¹) d.nk d.nk nt ng l.hk l.scale.small
      rfl (by simp) (by simp) (by simp [g]; field_simp)
      l.scale l.log l.log hd (by simpa using l.tilt) l.speed (limit_inv_mul v nw)
  have hu := (div_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nt))).mp
    ((map_div₀ v (k ^ (2 : ℤ)) t) ▸ l.interval)
  rw [← ord_lt nt (zpow_ne_zero _ d.nk), ord_zpow d.nk] at hu
  have hq := q_lead d.hn d.hj one_ne_zero (wedge_value d.hn d.hj q_below ch
    (by simpa using hu) ng hg hg' ((cut_inputs hb hi _).trans hp.q))
  have hq' : 1 - 3 * (-δ) = 0 := by exact_mod_cast hq
  change 0 < δ at hδ
  linarith

theorem impossible (hp : Projected (inputs h u J s L W)) (hw : v W ≤ v t)
    (hb : u 26 = 0) (hi : u 35 = 0) : False := by
  obtain ⟨Z,hZ⟩ := h.residue l.scale.place (show v (t⁻¹ * W) ≤ 1 by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.scale.ne))]
    exact hw)
  have ch : Chart v k t wK (wS (-1)) (inputs h u J s L W) (values u J 1 P Z 1 1 (-1)) :=
    jet_chart₂ u J (D := t) (W := t) (V := t⁻¹) d.nk l.scale.ne l.hk l.scale.small
      (by simp) (by simp) (by simp) l.scale l.log l.log (h.log_inv l.scale.ne l.log)
      (by simpa using l.tilt) l.speed hZ
  have hb' : inputs h u J s L W 26 = 0 := by
    change algebraMap ℂ F (u 26) = 0
    rw [hb, map_zero]
  have hi' : inputs h u J s L W 35 = 0 := by
    change algebraMap ℂ F (u 35) = 0
    rw [hi, map_zero]
  exact last_false d.hn d.hj
    (edge_value d.hn d.hj q_small ch l.interval ((eval_cut hb' hi' _).trans hp.q))
    (edge_value d.hn d.hj c_small ch l.interval ((eval_cut hb' hi' _).trans hp.c))
    (edge_value d.hn d.hj h_small ch l.interval (hp.last hb' hi'))

end Lower
end QS.PressurePlace.SignedZero.Slow
