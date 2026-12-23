module

public import QS.Lib.QuarticRigidityNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant-k differential balances. The exponent parameters p,t
refer to x,T respectively, without first requiring either to be positive.
The order of the norm is normalized to -1. -/

@[expose] public section

namespace QS.Quartic.Pole

open MomentField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {D : K → K} {I x T c b : K}

def principal (x T U V c : K) : K :=
  8 * (T * V + U^2) - 20 * (x * T * U) - 4 * (x^2 * T^2) -
  6 * (c * T^3) + 6 * (c * x * U) + 8 * (c * x^2 * T)

/-- Only consequences of the undivided rows and their first two
derivatives needed in the pole argument. -/
structure Dynamics (v : Place D I x T) (c b : K) (p t : ℚ) : Prop where
  Dgood : IsRealDeriv D
  X : v.Exact x p
  Y : v.Exact T t
  H : v.Exact (x^2+T^2) 1
  C : v.Exact c 0
  B : v.Bound b 0
  Dc : D c = 0
  Db : D b = 0
  flow : D x = x^2 + b + c*T
  accel : ∀ r : ℚ, 0 < r → p ≤ r → t ≤ r → v.θ ≤ r →
    v.Bound (principal x T (D T) (D (D T)) c) (2*r)
  quadratic : 0 < p → t = 2*p → v.θ = p → False
  diagonal : 0 < p → t = p → v.θ = p → v.Near (D T) (x*T) (2*p) → v.Lower (x^2+T^2) (2*p)
  bounded : 0 < p → t ≤ 0 → v.θ = p → False

namespace Dynamics

variable {v : Place D I x T} {p t : ℚ} (h : Dynamics v c b p t)
include h

omit [CharZero K] in
theorem norm_bound : 1 ≤ 2 * max p t := by
  have ha := (h.X.bound.mono (le_max_left p t)).pow 2
  have hb := (h.Y.bound.mono (le_max_right p t)).pow 2
  have he := (ha.add hb).le h.H.1
  rw [h.H.2] at he
  simpa using he

theorem simple (hp : 0 < p) (ht : t < 2*p) :
    v.θ = p ∧ v.Near x (-(p:K)*v.u) p := by
  have h2 : v.Exact (x^2) (2*p) := by simpa using h.X.pow 2
  have ha : v.Lower (D x - x^2) (2*p) := by
    rw [h.flow]
    convert (h.B.lt (by linarith : 0 < 2*p)).add
      ((h.C.bound.mul h.Y.bound).lt (by linarith)) using 1
    ring
  have hd := h2.of_near ha
  have he := h.X.diff v.hx hp.ne'
  have hs : v.θ = p := by linarith [hd.2,he.2]
  have hx := Place.leading h.Dgood v.hx h.X.bound
  rw [hs] at hx
  refine ⟨hs,h.X.bound, h.X.lower_left ?_⟩
  convert hx.sub (ha.mono (by linarith : 2*p ≤ p+p)) using 1
  ring

theorem rapid (ht : 0 < t) (hx : p < v.θ) (hs : t < 2*v.θ) : False := by
  have hθ : 0 < v.θ := by linarith
  have hu := h.Y.bound.near.diff h.Dgood v.ht
  have hv := hu.diff h.Dgood (v.hp.closed _ v.ht)
  let N := 2*t+2*v.θ
  have ha : v.Near (8*(T * D (D T) + D T ^ 2))
      (((8*t*(2*t+v.θ):ℚ):K) * (v.u^2*T^2)) N := by
    have h1 := h.Y.bound.near.mul hv
    have h2 := hu.sq
    rw [show t + (t + v.θ + v.θ) = N by unfold N; ring] at h1
    rw [show 2 * (t + v.θ) = N by unfold N; ring] at h2
    convert (h1.add h2).scale 8 using 1 <;> push_cast <;> ring
  have he : v.Exact (v.u^2*T^2) N := by
    convert (v.exact_u.pow 2).mul (h.Y.pow 2) using 1
    unfold N
    push_cast
    ring
  have hlead := ha.transfer (he.scale (by positivity : 8*t*(2*t+v.θ) ≠ 0))
  have hb := h.accel (max t v.θ) (lt_of_lt_of_le ht (le_max_left _ _))
    (hx.le.trans (le_max_right _ _)) (le_max_left _ _) (le_max_right _ _)
  have hr : 2*max t v.θ < N := by
    unfold N
    rcases le_total t v.θ with e | e
    · rw [max_eq_right e]; linarith
    · rw [max_eq_left e]; linarith
  have x0 := h.X.bound
  have y0 := h.Y.bound
  have d0 := h.C.bound
  have h1 := (((x0.mul y0).mul hu.1).lt (by unfold N; linarith : _ < N)).scale 20
  have h2 := (((x0.pow 2).mul (y0.pow 2)).lt
    (by unfold N; push_cast; linarith : _ < N)).scale 4
  have h3 := ((d0.mul (y0.pow 3)).lt (by unfold N; push_cast; linarith : _ < N)).scale 6
  have h4 := (((d0.mul x0).mul hu.1).lt (by unfold N; linarith : _ < N)).scale 6
  have h5 := (((d0.mul (x0.pow 2)).mul y0).lt (by unfold N; push_cast; linarith : _ < N)).scale 8
  apply hlead.not_lower
  convert (((((hb.lt hr).add h1).add h2).add h3).sub h4).sub h5 using 1
  unfold principal
  push_cast
  ring

theorem ceiling (ht : 0 < t) : t ≤ 2*p ∧ v.θ ≤ p := by
  have hc : v.θ ≤ p ∨ 2*v.θ ≤ t := by
    by_contra! he
    exact h.rapid ht he.1 he.2
  have hs : t ≤ 2*p := by
    by_contra! he
    have hd := Place.diff h.Dgood v.hx h.X.bound
    have h1 := hd.lt (show p+v.θ < t by rcases hc with e|e <;> linarith)
    have h2 := (h.X.bound.pow 2).lt (show (↑(2:ℕ):ℚ)*p < t by push_cast; linarith)
    have h3 := h.B.lt ht
    apply (h.C.mul h.Y).not_lower
    rw [zero_add]
    convert (h1.sub h2).sub h3 using 1
    rw [h.flow]
    ring
  exact ⟨hs,by rcases hc with e | e <;> linarith⟩

end Dynamics

end

end QS.Quartic.Pole
