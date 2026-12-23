module

public import QS.Lib.QuarticRigidityDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Excluding the quadratic slope by R and Q₂ and deriving the
isotropic direction when T has a pole of smaller order. -/

public section

namespace QS.Quartic.Pole.Dynamics

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {D : K → K} {I x T c b : K} {v : Place D I x T}
  {p t : ℚ} (h : Dynamics v c b p t)
include h

theorem no_double (hp : 0 < p) (ht : t = 2*p) (hs : v.θ ≤ p) : False := by
  have hθ : v.θ < p := hs.lt_of_ne (h.quadratic hp ht)
  have hx := h.X.bound
  have hy := h.Y.bound
  have hc := h.C.bound
  have hu := Place.diff h.Dgood v.ht hy
  have hv := Place.diff h.Dgood (v.hp.closed _ v.ht) hu
  have hd := Place.diff h.Dgood v.hx hx
  have h0 : v.Lower (x^2 + c*T) (2*p) := by
    convert (hd.lt (by linarith : p+v.θ < 2*p)).sub (h.B.lt (by linarith)) using 1
    rw [h.flow]
    ring
  have ha := h.accel t (by linarith) (by linarith) le_rfl (by linarith)
  have h1 := (((hy.mul hv).add (by
    convert hu.pow 2 using 1; push_cast; ring)).lt (by linarith : _ < 6*p)).scale 8
  have h2 := (((hx.mul hy).mul hu).lt (by linarith : _ < 6*p)).scale 20
  have h3 := ((h0.mul (hy.pow 2)).mono (by push_cast; linarith : _ ≤ 6*p)).scale 4
  have h4 := (((hc.mul hx).mul hu).lt (by linarith : _ < 6*p)).scale 6
  have h5 := (((hc.mul (hx.pow 2)).mul hy).lt (by push_cast; linarith : _ < 6*p)).scale 8
  have hd6 : v.Exact (c*T^3) (6*p) := by
    convert h.C.mul (h.Y.pow 3) using 1
    push_cast
    linarith
  apply (hd6.scale (by norm_num : (2:ℚ) ≠ 0)).not_lower
  convert (((((h1.sub h2).sub h3).add h4).add h5).sub (ha.lt (by linarith))) using 1
  unfold principal
  push_cast
  ring

theorem equal_slope (hp : 0 < p) (ht : 0 < t) (hlt : t < 2*p)
    (hs : v.θ = p) (hx : v.Near x (-(p:K)*v.u) p) : t = p := by
  by_contra hne
  let N := 2*t+2*p
  have hy := h.Y.bound.near
  have hu := hy.diff h.Dgood v.ht
  have hv := hu.diff h.Dgood (v.hp.closed _ v.ht)
  rw [hs] at hv hu
  have h1 := hy.mul hv
  have h2 := hu.sq
  have h3 := (hx.mul hy).mul hu
  have h4 := hx.sq.mul hy.sq
  rw [show t+(t+p+p) = N by unfold N; ring] at h1
  rw [show 2*(t+p) = N by unfold N; ring] at h2
  rw [show p+t+(t+p) = N by unfold N; ring] at h3
  rw [show 2*p+2*t = N by unfold N; ring] at h4
  have ha : v.Near (8*(T*D (D T) + D T^2) - 20*(x*T*D T) - 4*(x^2*T^2))
      (((4*(t-p)*(4*t+p):ℚ):K) * (v.u^2*T^2)) N := by
    convert ((((h1.add h2).scale 8).sub (h3.scale 20)).sub (h4.scale 4)) using 1 <;>
      push_cast <;> ring
  have he : v.Exact (v.u^2*T^2) N := by
    convert (v.exact_u.pow 2).mul (h.Y.pow 2) using 1
    unfold N
    push_cast
    rw [hs]
    ring
  have hn : 4*(t-p)*(4*t+p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)) (by positivity)
  have hb := h.accel (max t p) (ht.trans_le (le_max_left _ _))
    (le_max_right _ _) (le_max_left _ _) (hs.le.trans (le_max_right _ _))
  have hr : 2*max t p < N := by
    unfold N
    rcases le_total t p with e | e
    · rw [max_eq_right e]; linarith
    · rw [max_eq_left e]; linarith
  have hc := h.C.bound
  have h5 := ((hc.mul (hy.1.pow 3)).lt (by unfold N; push_cast; linarith : _ < N)).scale 6
  have h6 := (((hc.mul hx.1).mul hu.1).lt (by unfold N; linarith : _ < N)).scale 6
  have h7 := (((hc.mul (hx.1.pow 2)).mul hy.1).lt (by unfold N; push_cast; linarith : _ < N)).scale 8
  apply (ha.transfer (he.scale hn)).not_lower
  convert (((hb.lt hr).add h5).sub h6).sub h7 using 1
  unfold principal
  push_cast
  ring

theorem isotropic : 0 < p ∧ t = p ∧ v.θ = p ∧ v.Near x (-(p:K)*v.u) p ∧ 1 < 2*p := by
  have ht : 0 < t := by
    by_contra! hn
    have hp : 0 < p := by
      have hh := h.norm_bound
      rcases le_total p t with e | e
      · rw [max_eq_right e] at hh; linarith
      · rw [max_eq_left e] at hh; linarith
    exact h.bounded hp hn (h.simple hp (by linarith)).1
  obtain ⟨hi,hs⟩ := h.ceiling ht
  have hp : 0 < p := by linarith
  have hlt : t < 2*p := hi.lt_of_ne (fun he => h.no_double hp he hs)
  obtain ⟨he,hx⟩ := h.simple hp hlt
  have hy := h.equal_slope hp ht hlt he hx
  have hu := h.Y.bound.near.diff h.Dgood v.ht
  rw [hy, he, ← two_mul] at hu
  have ht' := hx.mul h.Y.bound.near
  rw [hy, ← two_mul] at ht'
  have hd := h.diagonal hp hy he (hu.trans ht'.symm)
  have hl := hd.resolve_left h.H.1
  rw [h.H.2] at hl
  exact ⟨hp,hy,he,hx,hl⟩

end QS.Quartic.Pole.Dynamics
