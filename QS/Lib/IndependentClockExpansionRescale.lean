module

public import QS.Lib.IndependentClockExpansionMotion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The exact change H = Zt in the ramified power series. It twists
degree i by t^(i/e) and subtracts one from the H speed. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open PowerSeries

noncomputable section

variable {M : Type} [Field M]

def twist (m : ℕ) : Logs M := Polynomial.C (HahnSeries.single (m:ℤ) 1)

theorem twist_pow (m i : ℕ) :
    (twist m:Logs M)^i = Polynomial.C (HahnSeries.single ((i:ℤ)*m) 1) := by
  rw [twist,← map_pow,HahnSeries.single_pow,one_pow,nsmul_eq_mul]

theorem rescale_const (r : Logs M) (c : Logs M) : rescale r (C c) = C c := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,coeff_C]
  split <;> simp_all

theorem rescale_weight (e : ℕ) (r : Logs M) (x : World M) :
    rescale r (weight e x) = weight e (rescale r x) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale,weight_read,weight_read,coeff_rescale]
  ring

variable [CharZero M]

theorem twist_rate {e m b : ℕ} (h : e*m=b) (hb : 0 < b) (i : ℕ) :
    delta b ((twist m:Logs M)^i) = number ((i:M)/e)*(twist m)^i := by
  have he : (e:M) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at h; omega)
  have hb' : (b:M) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have heq : (e:M)*m = b := by exact_mod_cast h
  rw [twist_pow,delta_C,number,← map_mul]
  congr 1
  ext n
  rw [read_clock,scalar_at,HahnSeries.coeff_single]
  split
  · subst n
    push_cast
    field_simp
    rw [← heq]
    ring
  simp

theorem rescale_psD {e m b : ℕ} (h : e*m=b) (hb : 0 < b) (x : World M) :
    psD (delta b) (rescale (twist m) x) =
    rescale (twist m) (psD (delta b) x) + weight e (rescale (twist m) x) := by
  apply PowerSeries.ext
  intro i
  rw [read_psD,coeff_rescale,(delta_rule (M:=M) b).mul,twist_rate h hb,map_add,
    weight_read,coeff_rescale,coeff_rescale,read_psD]
  simp only [RingHom.id_apply]
  ring

theorem rescale_motion {e m b : ℕ} (h : e*m=b) (hb : 0 < b) (A x : World M) :
    motion e b (rescale (twist m) A - 1) (rescale (twist m) x) =
    rescale (twist m) (motion e b A x) := by
  rw [motion,motion,rescale_psD h hb,map_add,map_mul,rescale_weight]
  ring

end
end QS.ClockExclusion.Expansion
