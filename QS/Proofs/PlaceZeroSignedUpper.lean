module

public import QS.Proofs.PlaceZeroSignedReadout
public import QS.Proofs.PlaceZeroSignedSlowC
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! If W has a pole, s and L are scaled by their larger pole. The residual C
and Riccati together would require the order of W to be 31 times that scale. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero.Slow

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}
variable {L W : F} {X P Z a b : ℂ}
variable {e γ : ℚ}

theorem order_conflict (he : 0 < e) (hg : 0 < γ) (hb : γ ≤ 2*e)
    {U : ℂ} (hn : X ≠ 0 ∨ P ≠ 0)
    (hl : -((e : ℂ)*P)*X = X^2 + U)
    (hq : X - 3 * (-((γ : ℂ)*P)) = 0) (hc : X*(92*X^2 + 93*U) = 0) : False := by
  have np : P ≠ 0 := by
    rintro rfl
    simp at hq
    simp [hq] at hn
  have nx : X ≠ 0 := by
    rintro rfl
    simp [np, hg.ne'] at hq
  have hc' := (mul_eq_zero.mp hc).resolve_left nx
  have h : ((γ : ℂ) - 31*e) * (3*P*X) = 0 := by
    linear_combination X*hq + 93*hl + hc'
  have hh : γ - 31*e = 0 := by
    exact_mod_cast (mul_eq_zero.mp h).resolve_right (by simp [np,nx])
  linarith

structure ScaleData (h : Curve F k) (v : Valuation F ℤᵐ⁰) (s L t : F)
    (e : ℚ) (X P : ℂ) : Prop where
  hk : v k < 1
  scale : Scale h v t
  upper : ord v t < 2 * ord v k
  order : e = ord v t / ord v k
  log : HasLimit v (t * (h.diff t / t)) ((e : ℂ)*P)
  tilt : HasLimit v (t*s) X
  speed : HasLimit v (t*L) P
  nz : X ≠ 0 ∨ P ≠ 0

namespace ScaleData

variable (c : ScaleData h v s L t e X P) (d : Data h u J s L W)

include c

theorem pos : 0 < e := by
  have h0 := (ord_pos c.scale.ne).mpr c.scale.small
  rw [c.order]
  exact div_pos h0 (by linarith [c.upper])

include d

theorem interval : v (k ^ (2 : ℤ) / t) < 1 := by
  rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr c.scale.ne)),
    ← ord_lt c.scale.ne (zpow_ne_zero _ d.nk), ord_zpow d.nk]
  simpa using c.upper

theorem w_limit :
    HasLimit v (t^2 * W) ((-((e : ℂ)*P)*X - X^2)/(2*(J*u 2))) := by
  have hv := c.scale.place
  have hd := (c.scale.deriv c.scale.ne c.log c.tilt).sub
    ((c.tilt.pow hv 2).add ((c.scale.zero.pow hv 2).mul ((limit_const v (u 2)).pow hv 2) hv))
  have hn : 2*(J*u 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (sign_ne d.hj) (left_ne_zero_of_mul_eq_one d.hn))
  have h2 := (limit_two v).mul (limit_const v (J*u 2)) hv
  have hh := hd.div h2 hv hn
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, d.tilt] at hh
  convert hh using 1
  rw [eq_div_iff (mul_ne_zero two_ne_zero ((map_ne_zero_iff _ (algebraMap ℂ F).injective).mpr
    (mul_ne_zero (sign_ne d.hj) (left_ne_zero_of_mul_eq_one d.hn))))]
  ring

theorem upper_false (hp : Projected (inputs h u J s L W))
    (hz : HasLimit v (t^2 * W) Z) (hnz : Z ≠ 0) : False := by
  have hv := c.scale.place
  have hlog := c.log
  rw [← neg_neg ((e : ℂ)*P)] at hlog
  have hsq := Scale.log_mul c.scale.ne c.scale.ne c.log c.log
  rw [← sq, show (e : ℂ)*P + (e : ℂ)*P = -(-(((2*e : ℚ) : ℂ)*P)) by push_cast; ring] at hsq
  have chart : Chart v k t wK (wS 2) (inputs h u J s L W)
      (values u J X P Z (-((e : ℂ)*P)) (-((e : ℂ)*P)) (-(((2*e : ℚ) : ℂ)*P))) :=
    jet_chart₂ u J (D := t) (W := t) (V := t^2) d.nk c.scale.ne c.hk c.scale.small
      (by simp) (by simp) (by simp) c.scale hlog hlog hsq (by simpa using c.tilt) c.speed hz
  have hw := (eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero (sign_ne d.hj)
    (left_ne_zero_of_mul_eq_one d.hn)))).mp (hz.unique (c.w_limit d) hv)
  exact order_conflict c.pos (by linarith [c.pos]) le_rfl c.nz (by linear_combination -hw)
    (q_lead d.hn d.hj hnz (edge_value d.hn d.hj q_big chart (c.interval d) hp.q))
    (c_upper d.hn d.hj hnz (edge_value d.hn d.hj c_big chart (c.interval d) hp.c))

theorem inner_false (hp : Projected (inputs h u J s L W))
    (hw : 1 < v W) (hz : HasLimit v (t^2 * W) 0) : False := by
  have hv := c.scale.place
  have nk := (ord_pos d.nk).mpr c.hk
  have ng := inv_ne_zero (pole_ne hw)
  have hg := limit_zero.mp (limit_inv_pole hw)
  have hi : ord v W⁻¹ < 2 * ord v t := by
    have ht := (ord_pos (mul_ne_zero (pow_ne_zero 2 c.scale.ne) (pole_ne hw))).mpr
      (limit_zero.mp hz)
    rw [(ord_isOrder v).mul _ _ (pow_ne_zero 2 c.scale.ne) (pole_ne hw),
      (ord_isOrder v).pow c.scale.ne] at ht
    rw [(ord_isOrder v).inv (pole_ne hw)]
    norm_num at ht
    linarith
  let γ := ord v W⁻¹ / ord v k
  have hp' : 0 < γ := div_pos ((ord_pos ng).mpr hg) nk
  have hs : HasLimit v (t * (h.diff k / k)) P := by
    rw [d.speed, mul_div_cancel_left₀ _ d.nk]
    exact c.speed
  have hlog := c.log
  rw [← neg_neg ((e : ℂ)*P)] at hlog
  have hW := c.scale.log d.nk nk.ne' hs ng
  rw [← Rat.cast_div, mul_comm P, ← neg_neg ((γ : ℂ) * P)] at hW
  have chart : Chart v k t wK (wS 0) (shift W⁻¹ wW (inputs h u J s L W))
      (values u J X P 1 (-((e : ℂ)*P)) (-((e : ℂ)*P)) (-((γ : ℂ)*P))) :=
    jet_chart u J (D := t) (W := t) (V := W⁻¹) d.nk d.nk c.scale.ne ng c.hk
      c.scale.small rfl (by simp) (by simp) (by simp) c.scale hlog hlog hW
      (by simpa using c.tilt) c.speed (limit_inv_mul v (pole_ne hw))
  have hq := q_lead d.hn d.hj one_ne_zero (wedge_value d.hn d.hj q_pos chart
    c.upper ng hg (by simpa using hi) hp.q)
  have hX := c_lead d.hn d.hj (wedge_value d.hn d.hj c_pos chart
    c.upper ng hg (by simpa using hi) hp.c)
  have hP := c.nz.resolve_left (not_not.mpr hX)
  simp [hX, hP, hp'.ne'] at hq

theorem bounded (hp : Projected (inputs h u J s L W)) : v W ≤ 1 := by
  by_contra! hw
  by_cases hb : (-((e : ℂ)*P)*X - X^2)/(2*(J*u 2)) = 0
  · exact c.inner_false d hp hw (hb ▸ c.w_limit d)
  exact c.upper_false d hp (c.w_limit d) hb

end ScaleData
end QS.PressurePlace.SignedZero.Slow
