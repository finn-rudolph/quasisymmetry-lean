module

public import QS.Lib.ClockEndBalanceProjection
public import QS.Lib.ClockEndBalanceValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extracting integer coefficients at a logarithmic pole

Use H = 1/k^m, allowing intervening fractional terms. Choose a linear
constant term L killing derivatives and positive orders. Weight it by
P = Dk/k before extracting coefficients. This changes the derivation to
D/P, which acts on H^j by −mj exactly, even when P is not constant.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock IntermediateField LaurentSeries TaylorField MomentField

noncomputable section

structure IntegerJet {u : Curve} (w : EndPlace u) (m d : ℕ) where
  pole : w.o u.k < 0
  pos : 0 < m
  limits : 2 ≤ d ∧ d ≤ 3
  proj : w.Projection 1

namespace IntegerJet

variable {u : Curve} {w : EndPlace u} {m d : ℕ} {x y : Ser} {a : ℂ}

theorem exists_of (hk : w.o u.k < 0) (hm : 0 < m) (hd : 2 ≤ d ∧ d ≤ 3) :
    Nonempty (IntegerJet w m d) := by
  obtain ⟨l⟩ := w.projection 1 one_ne_zero
  exact ⟨⟨hk,hm,hd,l⟩⟩

variable (J : IntegerJet w m d)

def H (_ : IntegerJet w m d) := (u.k^m)⁻¹
def ord (_ : IntegerJet w m d) := -(m:ℚ)*w.o u.k
def cut := (d:ℚ)*J.ord/2
def freq (_ : IntegerJet w m d) := EndPlace.rate u (w.index u.k)
def coeff (j : ℕ) (x : Ser) := J.proj.coeff (u.P*(x*(u.k^m)^j)) / J.freq

theorem nz : J.H ≠ 0 := inv_ne_zero (pow_ne_zero _ u.nk)
theorem alg : J.H ∈ u.E := inv_mem (pow_mem u.state.1 m)
theorem order : w.o J.H = J.ord := by
  rw [H,w.law.inv (pow_ne_zero _ u.nk),w.law.pow u.nk,ord,neg_mul]

theorem positive : 0 < J.ord :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (by exact_mod_cast J.pos)) J.pole

theorem bounds : J.ord ≤ J.cut ∧ J.cut < 2*J.ord := by
  have hl : (2:ℚ) ≤ d := by exact_mod_cast J.limits.1
  have hu : (d:ℚ) ≤ 3 := by exact_mod_cast J.limits.2
  unfold cut
  constructor <;> nlinarith [J.positive]

theorem nonzero : J.freq ≠ 0 :=
  mul_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn) (Rat.cast_ne_zero.mpr (w.positive J.pole).ne')

theorem speed : AtValue w u.P J.freq := w.speed_near

include J in
theorem punit : u.P ≠ 0 ∧ w.o u.P = 0 := Place.small.unit J.speed J.nonzero

theorem add (j : ℕ) (x y : Ser) : J.coeff j (x+y) = J.coeff j x+J.coeff j y := by
  simp only [coeff,add_mul,mul_add,map_add,add_div]

theorem sub (j : ℕ) (x y : Ser) : J.coeff j (x-y) = J.coeff j x-J.coeff j y := by
  simp only [coeff,sub_mul,mul_sub,map_sub,sub_div]

theorem mul_c (j : ℕ) (a : ℂ) (x : Ser) : J.coeff j (c a*x) = a*J.coeff j x := by
  rw [coeff,coeff,mul_assoc (c a),mul_left_comm u.P,J.proj.mul_c,mul_div_assoc]

theorem shift (j : ℕ) (x : Ser) : J.coeff (j+1) (J.H*x) = J.coeff j x := by
  rw [coeff,coeff,H,pow_succ]
  have hn := pow_ne_zero m u.nk
  congr 3
  field_simp

theorem high {j : ℕ} (hh : Higher w.o x (j*J.ord)) : J.coeff j x = 0 := by
  have hh' := hh.mul_ge w.law (OrdGe.of_eq (rfl : w.o ((u.k^m)^j) = _))
  rw [w.law.pow (pow_ne_zero _ u.nk),w.law.pow u.nk,ord,
    show (j:ℚ)*(-(m:ℚ)*w.o u.k)+j*(m*w.o u.k) = 0 by ring] at hh'
  have he := Place.small.mul hh' J.speed.regular
  rw [mul_comm _ u.P] at he
  rw [coeff,J.proj.high (by rw [div_one]; exact he),zero_div]

theorem zero (hv : AtValue w x a) : J.coeff 0 x = a := by
  have hh := J.proj.residue one_ne_zero (by rw [div_one]; exact J.speed.mul hv :
    w.small (u.P*x/1-c (J.freq*a)))
  rw [coeff,pow_zero,mul_one,hh,mul_div_cancel_left₀ _ J.nonzero]

theorem euler (j : ℕ) (hx : x ∈ u.E) :
    J.coeff j (derivative ℂ x/u.P) = -(m:ℂ)*j*J.coeff j x := by
  have he := J.proj.D (mul_mem hx (pow_mem (pow_mem u.state.1 m) j))
  rw [show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div],
    EndPlace.rate,Rat.cast_zero,mul_zero,zero_mul] at he
  have hm : derivative ℂ (x*(u.k^m)^j) =
      u.P*(derivative ℂ x/u.P*(u.k^m)^j) + c ((m:ℂ)*j)*(u.P*(x*(u.k^m)^j)) := by
    have hn := J.punit.1
    have hp (l : ℕ) : derivative ℂ (u.k^l) = c (l:ℂ)*(u.P*u.k^l) := by
      cases l with
      | zero => rw [pow_zero,derivative_one,Nat.cast_zero,map_zero,zero_mul]
      | succ l =>
        rw [derivative_pow,Nat.cast_succ,map_add,map_one,map_natCast,P,pow_succ]
        have hk := u.nk
        field_simp
    rw [← mul_assoc u.P,mul_div_cancel₀ _ hn,derivative_mul,← pow_mul,hp,Nat.cast_mul]
    ring
  rw [hm,map_add,J.proj.mul_c] at he
  rw [coeff,coeff,eq_neg_of_add_eq_zero_left he]
  ring

theorem constant (a : ℂ) (j : ℕ) : J.coeff j (c a) = if j = 0 then a else 0 := by
  cases j with
  | zero => exact J.zero (AtValue.fixed w a)
  | succ j =>
    have he := J.euler (j+1) (C_mem u.E a)
    rw [derivative_C,zero_div,J.high (Higher.zero _ _),eq_comm] at he
    have hn : -(m:ℂ)*(↑(j+1:ℕ)) ≠ 0 := mul_ne_zero
      (neg_ne_zero.mpr (by exact_mod_cast J.pos.ne')) (by exact_mod_cast Nat.succ_ne_zero j)
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact (mul_eq_zero.mp he).resolve_left hn

end IntegerJet

end

end QS.ClockCurve.Curve
