module

public import QS.Lib.ClockEndBalanceSquare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Riccati and the opposite phases at twice the first fractional order. -/

public section

namespace QS.ClockCurve.Curve.Square

open TaylorField LaurentSeries ActiveClock IntermediateField
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} (s : Square w) {j t b : ℂ}

theorem tilt_reg (hk : w.o u.k = w.o u.z)
    (hx : w.small (u.x-c (-Complex.I*u.n))) (hy : u.Y/u.k ∈ w.reg) :
    u.tilt ∈ w.reg := by
  apply w.no_resonance (a := u.tilt) (b := u.P+u.x-c Complex.I*c u.n) (s := -1)
    (by decide) u.tilt_E
  · convert (w.speed_one hk).add hx using 1
    simp only [EndPlace.rate,map_mul,map_neg,Rat.cast_neg,Rat.cast_one,map_one]
    ring
  rw [u.tilt_D,sub_right_comm,add_sub_cancel_left]
  exact w.reg.sub_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) (w.const _)) hy)
    (w.reg.mul_mem (w.reg.pow_mem (w.const _) _) (w.reg.pow_mem (w.inv_mem
      (hk.trans_lt w.pole).le) _))

theorem tilt (hk : w.o u.k = w.o u.z) (hf : s.f.order = 3/5)
    (hx : w.small (u.x-c (-Complex.I*u.n)))
    (hp : s.f.Has u.P (Complex.I*u.n) j) (hy : s.f.Has (u.Y/u.k) t b) :
    s.Has u.x (-Complex.I*u.n) 0 0 := by
  have ha : s.f.Has u.x (-Complex.I*u.n) 0 := by
    apply s.f.early s.early
    convert tilt_reg hk hx hy.reg using 1
    rw [Curve.tilt,map_mul,map_neg]
    ring
  have hx' : s.Has u.x (-Complex.I*u.n) 0 (s.l.coeff u.x) := ⟨ha,rfl⟩
  have hi := s.inv hf hp
  have h₁ := (hx'.mul hk hx').2
  have h₂ := (Has.step (s := s) ⟨hy,rfl⟩ hk hi).2
  have h₃ := (((hi.step hk hi).step hk hi).step hk hi).2
  have h₄ : s.l.coeff (1 : Ser) = 0 := by simpa only [map_one] using s.coeff_c hk 1
  have hd := s.l.D u.state.2.2.2.1
  rw [u.Dx,show u.x^2 = u.x*u.x from pow_two _,show u.K⁻¹^2 =
    u.k⁻¹*u.k⁻¹*u.k⁻¹*u.k⁻¹ by rw [K,← inv_pow]; ring,
    show 2*c u.n*u.Y/u.K = c (2*u.n)*(u.Y/u.k*u.k⁻¹) by
      rw [K,map_mul,map_ofNat]; have hn := u.nk; field_simp,
    ← map_pow,map_add,map_add,s.l.mul_c,s.l.mul_c,map_sub,h₁,h₂,h₃,h₄,s.rate,
    Fraction.speed,hf] at hd
  push_cast at hd
  refine ⟨ha,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn)
  linear_combination -5*hd/4

theorem modes {l m : ℕ} {z a : ℂ} (hk : w.o u.k = w.o u.z)
    (hz : s.f.Has (u.z/u.k) z a) (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    ∃ d e, s.Has (u.cosMode l m/u.k^m) (u.amp l m*z^m) d e ∧
      s.Has (u.sinMode l m/u.k^m) (-Complex.I*(u.amp l m*z^m)) (-Complex.I*d)
        (-Complex.I*e) := by
  obtain ⟨d,hd,hh⟩ := hz.modes hk hl hm
  refine ⟨d,_,⟨hd,rfl⟩,hh,?_⟩
  have hg : w.small (((u.cosMode l m-c Complex.I*u.sinMode l m)/u.k^m)/s.f.e^2) := by
    rw [u.minus hl hm]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
    have hs := (show w.small (u.k⁻¹/s.f.e) by
      right
      rw [w.law.div (inv_ne_zero u.nk) s.f.nz,w.law.inv u.nk]
      exact sub_pos.mpr s.early)
    have he : u.k/u.z ∈ w.reg := Or.inr (by rw [w.law.div u.nk u.nz,hk,sub_self])
    convert (hs.mul hs.regular).mul (w.reg.mul_mem (w.const (2*conj (u.amp l (r+1))))
      (w.reg.mul_mem he (w.reg.mul_mem (w.reg.pow_mem (w.inv_mem w.pole.le) r)
        (w.reg.pow_mem (w.inv_mem s.f.pole.le) r)))) using 1
    rw [pow_succ,pow_succ]
    simp only [inv_pow]
    have hn := u.nk
    have hn' := u.nz
    have hn'' := s.f.nz
    field_simp
  have he := s.l.high hg
  rw [sub_div,mul_div_assoc,map_sub,s.l.mul_c] at he
  linear_combination Complex.I*he + s.l.coeff (u.sinMode l m/u.k^m)*Complex.I_sq

end QS.ClockCurve.Curve.Square
