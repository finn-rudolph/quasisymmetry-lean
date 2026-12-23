module

public import QS.Lib.QuarticRigiditySlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directly rule out a pole of H = x² + T². The cubic terms of the
acceleration cancel after using H' and the Riccati equation. This avoids
choosing a sign for either isotropic direction. -/

public section

namespace QS.Quartic.Pole.Dynamics

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {D : K → K} {I x T c b : K} {v : Place D I x T}
  {p t : ℚ} (h : Dynamics v c b p t)
include h

omit [CharZero K] in
theorem norm_identity :
    let H := x^2+T^2
    T * principal x T (D T) (D (D T)) c =
    T * (4 * D (D H) - 10 * (x * D H) - 4 * (x^2 * H)) +
    (2 * (c * x^2) - 6 * (c * T^2)) * H - c * x * D H +
    2 * (c * x^2 * (b+c*T)) - 12 * (x^2 * b * T) - 8 * (T * (b+c*T)^2) := by
  dsimp only
  have hd := h.Dgood
  simp only [principal, hd.add, hd.sq, hd.mul, hd.ofNat, h.flow, h.Dc, h.Db]
  ring

theorem norm_small (hp : 0 < p) (ht : t = p) (hs : v.θ = p) :
    let H := x^2+T^2
    v.Lower (4 * D (D H) - 10 * (x * D H) - 4 * (x^2 * H)) (1+2*p) := by
  dsimp only
  have ha := h.accel p hp le_rfl ht.le hs.le
  have hx := h.X.bound
  have hy := h.Y.bound
  rw [ht] at hy
  have hc := h.C.bound
  have he := h.H.bound
  have hm : x^2+T^2 ∈ v.L := add_mem (pow_mem v.hx _) (pow_mem v.ht _)
  have hd := Place.diff h.Dgood hm he
  rw [hs] at hd
  have hf : v.Bound (b+c*T) p := (h.B.mono hp.le).add ((hc.mul hy).mono (by linarith))
  let N := t+(1+2*p)
  have h0 := (hy.mul ha).lt (by unfold N; linarith : _ < N)
  have h1 := (hc.mul (hx.pow 2)).scale 2
  have h2 := (hc.mul (hy.pow 2)).scale 6
  have h3 := ((h1.sub h2).mul he).lt (by unfold N; push_cast; linarith : _ < N)
  have h4 := ((hc.mul hx).mul hd).lt (by unfold N; linarith : _ < N)
  have h5 := (((hc.mul (hx.pow 2)).mul hf).lt (by unfold N; push_cast; linarith : _ < N)).scale 2
  have h6 := ((((hx.pow 2).mul h.B).mul hy).lt (by unfold N; push_cast; linarith : _ < N)).scale 12
  have h7 := ((hy.mul (hf.pow 2)).lt (by unfold N; push_cast; linarith : _ < N)).scale 8
  apply h.Y.lower_left
  rw [h.norm_identity] at h0
  convert (((((h0.sub h3).add h4).sub h5).add h6).add h7) using 1
  push_cast
  ring

theorem impossible : False := by
  obtain ⟨hp,ht,hs,hx,hlt⟩ := h.isotropic
  have hm : x^2+T^2 ∈ v.L := add_mem (pow_mem v.hx _) (pow_mem v.ht _)
  have ha := h.H.bound.near
  have hb := ha.diff h.Dgood hm
  have hc := hb.diff h.Dgood (v.hp.closed _ hm)
  rw [hs] at hb hc
  let N := 1+2*p
  have h1 := hx.mul hb
  have h2 := hx.sq.mul ha
  rw [show p+(1+p) = N by unfold N; ring] at h1
  rw [show 2*p+1 = N by unfold N; ring] at h2
  rw [show 1+p+p = N by unfold N; ring] at hc
  let H := x^2+T^2
  have ht' : v.Near (4*D (D H) - 10*(x*D H) - 4*(x^2*H))
      ((((1-2*p)*(4+2*p):ℚ):K) * (v.u^2*H)) N := by
    convert (((hc.scale 4).sub (h1.scale 10)).sub (h2.scale 4)) using 1 <;>
      unfold H <;> push_cast <;> ring
  have he : v.Exact (v.u^2*H) N := by
    convert (v.exact_u.pow 2).mul h.H using 1
    unfold N
    push_cast
    rw [hs]
    ring
  have hn : (1-2*p)*(4+2*p) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hlt.ne) (by positivity)
  exact (he.scale hn).not_lower (ht'.lower (h.norm_small hp ht hs))

end QS.Quartic.Pole.Dynamics
