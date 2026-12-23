module

public import QS.Lib.IndependentClockExclusionLinearData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first two tilt coefficients. -/

public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Parameter Site TaylorField

variable {u : Site} {i : Bool} (w : Expansion u i)

theorem tilt_error : Higher u.o (((u.lower + 2*u.W)-u.n^2)*w.t.z^2) 2 := by
  have hh : Higher u.o (u.k^4)⁻¹ 0 := by
    right
    rw [u.ho.inv (pow_ne_zero _ u.kn),u.ho.pow u.kn,u.ok]
    norm_num
  have hw : Higher u.o u.W 0 := by
    by_cases hy : u.Y = 0
    · exact .inl (by rw [W,hy,mul_zero,zero_div])
    right
    rw [u.w_ord hy]
    have hb := (w.line.small i rfl).resolve_left hy
    linarith
  have he := (raise hw (.of_eq u.two_ord)).sub u.ho (raise hh (u.bounded (pow_mem u.nm 2)))
  convert (he.mul_ge u.ho (u.ho.ge_pow w.t.ge_z 2)).mono (show (2:ℚ) ≤ 0+(2:ℕ)*(1:ℚ) by
    norm_num) using 1
  rw [lower]
  ring

theorem riccati : w.v = 2*w.x ∧ w.V = 3*w.X+w.x^2+u.N^2 := by
  have hx := w.tilt
  have ht : w.t.toParameter.Fits (u.x*w.t.z) (c 1) (c w.x) (c w.X) := by rw [map_one]; exact hx
  have he := Triple.scaled_error w.t.toParameter ht (mul_mem u.xm w.t.mem) 0
  have hp : w.t.toParameter.Fits (1-c w.X*w.t.z^2) 1 0 (-c w.X) := by
    exact ⟨one_mem _,zero_mem _,neg_mem (C_mem _ _),.inl (by ring)⟩
  have hn : w.t.toParameter.Fits (u.n^2*w.t.z^2) 0 0 (u.n^2) :=
    ⟨zero_mem _,zero_mem _,pow_mem u.nm 2,.inl (by ring)⟩
  have hh := ((w.speed.mul hp).sub (hx.mul hx)).sub hn
  have hj : Higher u.o (u.P*w.t.z*(1-c w.X*w.t.z^2)-u.x*w.t.z*(u.x*w.t.z)-u.n^2*w.t.z^2) 2 := by
    convert w.tilt_error.sub u.ho he using 1
    unfold δ
    rw [derivative_mul,w.t.dz,u.dtilt,map_one,Nat.cast_zero]
    ring
  have hz := hh.sub (Fits.small hj)
  rw [sub_self] at hz
  obtain ⟨_,hv,hd⟩ := hz.zero
  constructor
  · apply c.injective
    rw [map_mul,map_ofNat]
    linear_combination hv
  apply c.injective
  simp only [map_mul,map_ofNat,map_add,map_pow,show c u.N = u.n from rfl]
  linear_combination hd

end QS.ClockExclusion.Expansion
