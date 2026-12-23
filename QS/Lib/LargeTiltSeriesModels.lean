module

public import QS.Lib.LargeTiltSeriesUnique
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The model arcs on the large-tilt chart. Write G(r) = r/(1−c r). The horizontal case
uses G(r) and G(−r) with c = 2 and r = A X². The vertical case uses
G(Y X⁴) with c = d/12. Only the six flow equations need checking.
-/

@[expose] public section

namespace QS.LargeTilt.Series

open PowerSeries

noncomputable section

variable {K : Type} [Field K]

/-- Euler derivative, equal to −2δ along the arc. -/
def E (f : PowerSeries K) := derivative f * X

theorem E_mul (f g : PowerSeries K) : E (f*g) = f * E g + g * E f := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring

theorem E_add (f g : PowerSeries K) : E (f+g) = E f + E g := by
  rw [E, map_add, add_mul, E, E]

theorem E_neg (f : PowerSeries K) : E (-f) = -E f := by
  rw [E, map_neg, neg_mul, E]

theorem E_sub (f g : PowerSeries K) : E (f-g) = E f - E g := by
  rw [E, map_sub, sub_mul, E, E]

theorem E_C (c : K) : E (C c) = 0 := by rw [E, derivative_C, zero_mul]

theorem E_num (k : ℕ) [k.AtLeastTwo] :
    E (OfNat.ofNat k : PowerSeries K) = 0 := by
  rw [← map_ofNat (PowerSeries.C (R := K)), E_C]

theorem E_one : E (1 : PowerSeries K) = 0 := by rw [← map_one (PowerSeries.C (R := K)), E_C]

theorem E_sq (f : PowerSeries K) : E (f^2) = 2*f*E f := by
  rw [sq, E_mul]
  ring

theorem coeff_E (f : PowerSeries K) (n : ℕ) : coeff n (E f) = (n:K) * coeff n f := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E, coeff_succ_mul_X, coeff_derivative, Nat.cast_succ, mul_comm]

theorem of_E {f g : PowerSeries K} {m : ℕ} (h : m * E f = -2*g) : law f g m := by
  intro n
  have hc := congrArg (coeff n) h
  rw [← map_natCast (PowerSeries.C (R := K)) m, coeff_C_mul, coeff_E,
    ← map_ofNat (PowerSeries.C (R := K)) 2, ← map_neg, coeff_C_mul] at hc
  rw [mul_assoc]
  exact hc

def G (k : ℕ) (A c : K) :=
  let r := C A * (X : PowerSeries K)^k
  r * (1-C c*r)⁻¹

namespace G

variable {k : ℕ} (hk : k ≠ 0) (A c : K)
include hk

theorem clearDen :
    (1-C c * (C A * X^k)) * G k A c = C A * X^k := by
  have hu : constantCoeff (1-C c * (C A * X^k)) ≠ 0 := by simp [hk]
  unfold G
  dsimp only
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hu, mul_one]

theorem initialValue : constantCoeff (G k A c) = 0 := by simp [G, hk]

theorem recCoeff (n : ℕ) :
    coeff n (G k A c) = (if n = k then A else 0) +
      (if k ≤ n then c * (A * coeff (n-k) (G k A c)) else 0) := by
  have h := clearDen hk A c
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h
  conv => lhs; rw [h]
  rw [map_add, coeff_C_mul_X_pow,
    show C c * (C A * X^k) * G k A c = C c * (C A * G k A c) * X^k by ring,
    coeff_mul_X_pow', coeff_C_mul, coeff_C_mul]

theorem euler : E (G k A c) = k * G k A c * (1 + C c * G k A c) := by
  let r := C A * (X : PowerSeries K)^k
  have h : (1-C c*r) * G k A c = r := clearDen hk A c
  have hr : E r = k * r := by
    ext i
    rw [coeff_E]
    dsimp only [r]
    rw [← map_natCast (PowerSeries.C (R := K)) k, coeff_C_mul i _ (k:K), coeff_C_mul_X_pow]
    split
    · rename_i hq; rw [hq]
    · rw [mul_zero, mul_zero]
  have hm : 1-C c*r ≠ 0 := by
    intro he
    have := congrArg constantCoeff he
    simp [r, hk] at this
  have ht := congrArg E h
  rw [E_mul, E_sub, E_one, E_mul, E_C, hr] at ht
  apply mul_left_cancel₀ hm
  linear_combination ht - (k : PowerSeries K) * (1 + C c * G k A c) * h

omit hk in
theorem twoSlots :
    coeff 1 (G 2 A c) = 0 ∧ coeff 2 (G 2 A c) = A ∧
    coeff 4 (G 2 A c) = c*A^2 ∧ coeff 7 (G 2 A c) = 0 := by
  have h := recCoeff (by decide : 2 ≠ 0) A c
  have h1 : coeff 1 (G 2 A c) = 0 := by rw [h]; simp
  have h2 : coeff 2 (G 2 A c) = A := by
    rw [h]
    simp [coeff_zero_eq_constantCoeff, initialValue (by decide : 2 ≠ 0)]
  have h3 : coeff 3 (G 2 A c) = 0 := by rw [h]; norm_num [h1]
  have h5 : coeff 5 (G 2 A c) = 0 := by rw [h]; norm_num [h3]
  refine ⟨h1,h2,?_,?_⟩
  · rw [h]; norm_num [h2, sq]
  · rw [h]; norm_num [h5]

omit hk in
theorem fourSlots :
    coeff 1 (G 4 A c) = 0 ∧ coeff 4 (G 4 A c) = A ∧ coeff 7 (G 4 A c) = 0 := by
  have h := recCoeff (by decide : 4 ≠ 0) A c
  have h3 : coeff 3 (G 4 A c) = 0 := by rw [h]; simp
  refine ⟨?_,?_,?_⟩
  · rw [h]; simp
  · rw [h]; simp [coeff_zero_eq_constantCoeff, initialValue (by decide : 4 ≠ 0)]
  · rw [h]; norm_num [h3]

end G

/-- Drop w on both sides, since the other six differential equations
are independent of it. This also frees us from checking model pressure. -/
theorem matchModel [CharZero K] {p q : Frame (PowerSeries K)} {w : PowerSeries K} {d h : K}
    (sol : Solution p d h w) (a1 : coeff 1 p.a = 0)
    (qc : q.c = 0) (ql : q.l = 0) (qa : coeff 1 q.a = 0)
    (cz : Center (point q (C d) (C h) 0) d h)
    (fz : ∀ i, Flow (point q (C d) (C h) 0) i)
    (slots : Slots (point p (C d) (C h) 0) (point q (C d) (C h) 0)) :
    p = q := by
  have hz : law (0 : PowerSeries K) ((4*p.u-5-2*p.a)*0) 1 := fun n => by simp
  have cp : Center (point p (C d) (C h) 0) d h := by
    intro i
    cases i <;> simp [point, origin]
    all_goals rw [← coeff_zero_eq_constantCoeff]; exact sol.zero _ (by simp [Frame.coords])
  have fp := flow_of_laws sol.du sol.dv sol.da sol.db sol.ds sol.dy hz h
  have he (k : Axis) : point p (C d) (C h) 0 k = point q (C d) (C h) 0 k := by
    ext n
    exact unique cp cz slots (Or.inl (a1.trans qa.symm))
      (fun i _ => fp i) (fun i _ => fz i) k
  have hu : p.u = q.u := he .u
  have hv : p.v = q.v := he .v
  have ha : p.a = q.a := he .a
  have hb : p.b = q.b := he .b
  have hs : p.s = q.s := he .s
  have hy : p.y = q.y := he .y
  have hc := sol.c.trans qc.symm
  have hl := sol.l.trans ql.symm
  cases p; cases q
  congr

def horizontal {R : Type} [CommRing R] (u a j : R) : Frame R :=
  ⟨u, -j*u, a, j*(a+2*u), j*(-2*a^2-4*u^2), 0, 0, 0⟩

def vertical {R : Type} [CommRing R] (y a j : R) : Frame R :=
  ⟨0, 0, a, j*a, -j*a*(1+2*a), y, 0, 0⟩

theorem horizontal_flow {u a : PowerSeries K} {j : K}
    (hu : E u = 2*u*(1+2*u)) (ha : E a = 2*a*(1+2*a))
    (hrel : (1+4*u)*a+u = 0) (hj : (C j)^2 = -1)
    (d h : K) (n : ℕ) :
    Flow (point (horizontal u a (C j)) (C d) (C h) 0) n := by
  refine flow_of_laws ?_ ?_ ?_ ?_ ?_ ?_ ?_ h n
  · apply of_E
    simp only [horizontal, Nat.cast_one, hu]
    linear_combination 2*u*(a+2*u)*hj
  · apply of_E
    simp only [horizontal, Nat.cast_one, E_mul, E_neg, E_C, hu]
    ring
  · apply of_E
    simp only [horizontal, Frame.radial, Nat.cast_ofNat, ha]
    linear_combination 8*hrel
  · apply of_E
    simp only [horizontal, Nat.cast_one, E_mul, E_add, E_C, E_num 2, hu, ha]
    ring
  · apply of_E
    simp only [horizontal, Frame.spin, Nat.cast_ofNat, E_mul, E_sub, E_sq, E_neg, E_C,
      E_num 2, E_num 4, hu, ha, zero_mul, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    linear_combination (-128*(a+2*u)^2*(C j)*u)*hj + (-64*a+64*u-160)*(C j)*hrel
  · intro l
    simp [horizontal]
  · intro l
    simp

theorem vertical_flow {y a : PowerSeries K} {d : K} (j h : K)
    (hy : E y = 4*y*(1+a)) (ha : E a = 4*a*(1+a)) (hrel : 12*a = C d*y)
    (n : ℕ) : Flow (point (vertical y a (C j)) (C d) (C h) 0) n := by
  refine flow_of_laws ?_ ?_ ?_ ?_ ?_ ?_ ?_ h n
  · intro l
    simp [vertical]
  · intro l
    simp [vertical]
  · apply of_E
    simp only [vertical, Frame.radial, Nat.cast_ofNat, ha]
    linear_combination 2*hrel
  · apply of_E
    simp only [vertical, Nat.cast_one, E_mul, E_C, ha]
    ring
  · apply of_E
    simp only [vertical, Frame.spin, Nat.cast_ofNat, E_mul, E_add, E_neg, E_C,
      E_num 2, E_one, ha, zero_mul, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    linear_combination -16*C j*a*hrel
  · apply of_E
    simp only [vertical, Nat.cast_one, hy]
    ring
  · intro l
    simp

variable [CharZero K] {p : Frame (PowerSeries K)} {w : PowerSeries K} {d h j : K}

theorem toH1 (sol : Solution p d h w) (a1 : coeff 1 p.a = 0)
    (hj : j^2 = -1) (hu : coeff 2 p.u ≠ 0) (hv : coeff 2 p.v = -j*coeff 2 p.u)
    (hw : coeff 4 p.b = 6*j*(coeff 2 p.u)^2)
    (hy : coeff 4 p.y = 0) (hb : coeff 7 p.b = 0) :
    H1 p (C j) := by
  let A := coeff 2 p.u
  let u := G 2 A 2
  let a := G 2 (-A) 2
  have he : E u = 2*u*(1+2*u) := by
    simpa only [Nat.cast_ofNat, map_ofNat] using G.euler (by decide : 2 ≠ 0) A 2
  have hf : E a = 2*a*(1+2*a) := by
    simpa only [Nat.cast_ofNat, map_ofNat] using G.euler (by decide : 2 ≠ 0) (-A) 2
  have hrel : (1+4*u)*a+u = 0 := by
    have H : (1-2*(C A*X^2))*u = C A*X^2 := by
      simpa only [map_ofNat] using G.clearDen (by decide : 2 ≠ 0) A 2
    have L : (1-2*(-C A*X^2))*a = -C A*X^2 := by
      simpa only [map_ofNat,map_neg] using G.clearDen (by decide : 2 ≠ 0) (-A) 2
    linear_combination (1+2*a)*H + (1+2*u)*L
  have hJ : (C j)^2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
  obtain ⟨_,u2,u4,u7⟩ := G.twoSlots A 2
  obtain ⟨a1',_,a4,a7⟩ := G.twoSlots (-A) 2
  have eq : p = horizontal u a (C j) := by
    refine matchModel sol a1 rfl rfl a1' ?_ (horizontal_flow he hf hrel hJ d h) ?_
    · intro i
      cases i <;> simp [point, horizontal, origin, u, a, G.initialValue (by decide : 2 ≠ 0)]
    · simp only [Slots, point, horizontal, map_add, ← map_neg, coeff_C_mul, map_zero,
        show (2 : PowerSeries K) = C 2 by rw [map_ofNat], u, a, u2, u4, a4, u7, a7, hv, hw, hy, hb]
      unfold A
      constructor
      · rfl
      refine ⟨rfl,?_,True.intro,?_,True.intro⟩ <;> ring
  have hn : u ≠ 0 := fun h0 => hu (u2.symm.trans (by change coeff 2 u = 0; rw [h0,map_zero]))
  rw [eq]
  refine ⟨hn,rfl,rfl,hrel,rfl,?_⟩
  dsimp only [horizontal]
  ring

theorem toH2 (sol : Solution p d h w) (a1 : coeff 1 p.a = 0)
    (hu : coeff 2 p.u = 0) (hv : coeff 2 p.v = 0)
    (hw : coeff 4 p.b = j*(d/12)*coeff 4 p.y) (hb : coeff 7 p.b = 0) :
    H2 p (C j) (C d) := by
  let y := G 4 (coeff 4 p.y) (d/12)
  let a := C (d/12)*y
  have hrel : 12*a = C d*y := by
    have l : (12:K) * (d/12) = d := by ring
    rw [show (12:PowerSeries K) = C 12 by rw [map_ofNat]]
    dsimp only [a]
    rw [← mul_assoc, ← map_mul, l]
  have hy : E y = 4*y*(1+a) := by
    simpa only [Nat.cast_ofNat] using G.euler (by decide : 4 ≠ 0) (coeff 4 p.y) (d/12)
  have he : E a = 4*a*(1+a) := by
    rw [show a = C (d/12)*y from rfl, E_mul, E_C, hy]
    dsimp only [a]
    ring
  obtain ⟨y1,y4,y7⟩ := G.fourSlots (coeff 4 p.y) (d/12)
  have eq : p = vertical y a (C j) := by
    refine matchModel sol a1 rfl rfl ?_ ?_ (vertical_flow j h hy he hrel) ?_
    · change coeff 1 (C (d/12)*y) = 0
      rw [coeff_C_mul, show coeff 1 y = 0 from y1, mul_zero]
    · intro i
      cases i <;> simp [point, vertical, origin, a, y, G.initialValue (by decide : 4 ≠ 0)]
    · simp [Slots, point, vertical, a, y, coeff_C_mul, y4, y7, hu, hv, hw, hb, mul_assoc]
  rw [eq]
  exact ⟨rfl,rfl,hrel,rfl,rfl⟩

end
end QS.LargeTilt.Series
