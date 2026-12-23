module

public import QS.Lib.LargeTiltRowsRestrict
public import QS.Lib.AlgLargeTiltChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scale a polar flow by c = 1/X. Only X, G and K need to be units.
The pole is carried with its multiplier, also at multiplier zero. -/

@[expose] public section

namespace QS.LargeTilt.Rows

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
  {D : Derivation ℂ F F} {X P T a b S K G : F} {k : Constants}

structure Flow (k : Constants) (D : Derivation ℂ F F) (X P T a b S K G : F) : Prop where
  hx : X ≠ 0
  hk : K ≠ 0
  hg : G ≠ 0
  norm : P^2+T^2 = G
  dK : D K = 2*K*(P-X)
  dx : D X = X^2+2*algebraMap ℂ F k.n*T*K⁻¹+algebraMap ℂ F k.shift-(algebraMap ℂ F k.n*K⁻¹)^2
  dp : D P = a*P-b*T
  dt : D T = a*T+b*P
  db : D b = S

namespace Flow

variable (h : Flow k D X P T a b S K G)
include h

omit [CharZero F] in
theorem norm_rate : D G = 2*a*G := by
  rw [← h.norm,pow_two,pow_two,map_add,D.leibniz,D.leibniz,h.dp,h.dt]
  simp only [smul_eq_mul]
  ring

theorem rate : k.rate (chart X P T a b S K G) = X⁻¹^2*D X := by
  rw [Constants.rate,h.dx]
  dsimp only [chart]
  have hx := h.hx
  field_simp
  ring

omit [CharZero F] in
theorem pole (r : ℂ) :
    let p := chart X P T a b S K G
    let w := algebraMap ℂ F r * (K * p.c * p.y)
    w = 0 ∨ p.l*w^2 = algebraMap ℂ F (r^2)*p.y^3*(p.u^2+p.v^2) ∧ r ≠ 0 := by
  dsimp only [chart]
  by_cases hr : r = 0
  · left
    rw [hr,map_zero,zero_mul]
  right
  refine ⟨?_,hr⟩
  rw [map_pow,div_pow P X,div_pow T X,← add_div,h.norm]
  have hk := h.hk
  have hx := h.hx
  have hg := h.hg
  field_simp

-- The eight coordinate rates, including the two solved rows, and the pole rate.
set_option maxHeartbeats 1200000 in
theorem prepared
    (rad : let p := chart X P T a b S K G
           Hit p false (8*(p.c^2*D a-k.rate p*p.a)-p.radial (algebraMap ℂ F k.d)+k.errA p))
    (ang : let p := chart X P T a b S K G
           Hit p true (32*(p.c^3*D S-2*k.rate p*p.s)-p.spin (algebraMap ℂ F k.d)))
    (row : let p := chart X P T a b S K G
           Hit p false (p.pressure (algebraMap ℂ F k.d) (algebraMap ℂ F (k.h16/16))
             (algebraMap ℂ F k.pole*(K*p.c*p.y))+k.errM p)) :
    Prepared (chart X P T a b S K G) := by
  let p := chart X P T a b S K G
  let w := algebraMap ℂ F k.pole*(K*p.c*p.y)
  have hx := h.hx
  have hk := h.hk
  have hg := h.hg
  have ha : X⁻¹*D p.a = p.c^2*D a-k.rate p*p.a := by
    unfold p
    rw [h.rate]
    dsimp only [chart]
    rw [D.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hs : X⁻¹*D p.s = p.c^3*D S-2*k.rate p*p.s := by
    unfold p
    rw [h.rate]
    dsimp only [chart]
    rw [D.leibniz_div,pow_two X,D.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  apply Ambient.prepared (p := p) (D := X⁻¹ • D) (k := k) (w := w)
  refine ⟨?_,h.pole _,?_,?_,?_,?_,?_,?_,?_,?_,?_,row⟩
  · dsimp only [p,chart]
    rw [div_pow,div_pow,← add_div,h.norm]
    field_simp
  · change X⁻¹*D X⁻¹ = _
    rw [D.leibniz_inv,smul_eq_mul,h.rate]
    dsimp only [p,chart]
    ring
  · change X⁻¹*D K⁻¹ = _
    rw [D.leibniz_inv,smul_eq_mul,h.dK]
    dsimp only [p,chart]
    field_simp
    ring
  · change X⁻¹*D (P/X) = _
    rw [D.leibniz_div,h.dp,h.rate]
    simp only [p,chart,smul_eq_mul]
    field_simp
    ring
  · change X⁻¹*D (T/X) = _
    rw [D.leibniz_div,h.dt,h.rate]
    simp only [p,chart,smul_eq_mul]
    field_simp
    ring
  · change X⁻¹*D (b/X) = _
    rw [D.leibniz_div,h.db,h.rate]
    simp only [p,chart,smul_eq_mul]
    field_simp
  · change X⁻¹*D (K/G) = _
    rw [D.leibniz_div,h.dK,h.norm_rate]
    simp only [p,chart,smul_eq_mul]
    field_simp
  · change X⁻¹*D w = _
    rw [h.rate]
    simp only [w,p,chart,D.leibniz,D.map_algebraMap,D.leibniz_div,D.leibniz_inv,
      h.norm_rate,h.dK,smul_eq_mul]
    field_simp
    ring
  · change Hit p false (8*(X⁻¹*D p.a)-_+_)
    rw [ha]
    exact rad
  · change Hit p true (32*(X⁻¹*D p.s)-_)
    rw [hs]
    exact ang

end Flow
end
end QS.LargeTilt.Rows
