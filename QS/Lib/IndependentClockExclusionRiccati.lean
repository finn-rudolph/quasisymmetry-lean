module

public import QS.Lib.IndependentClockExclusionHarmonics
public import QS.Lib.IndependentClockExclusionOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! The tilt equation bounds Y as soon as the loss of differentiation is
known. Conversely the only possible extra loss, from a free tilt, is
controlled by Y/k². -/

@[expose] public section

namespace QS.ClockExclusion.Site

open MomentField ActiveClock LaurentSeries IntermediateField

noncomputable section

variable (u : Site) {a b : ℚ}

def W := u.n*u.Y/u.k^2
def lower := u.n^2*(1-(u.k^4)⁻¹)

theorem nm : u.n ∈ u.F := C_mem _ _
theorem no : u.o u.n = 0 := u.unit u.nm u.nz
theorem two : (2:Ser) ≠ 0 := two_ne
theorem two_ord : u.o 2 = 0 := u.unit (ofNat_mem _ 2) two_ne

theorem dtilt : derivative ℂ u.x = u.x^2 + u.lower + 2*u.W := by
  rw [u.dx,W,lower]
  ring

theorem lower_bound : OrdGe u.o u.lower 0 := by
  have hi : OrdGe u.o (u.k^4)⁻¹ 0 := by
    right
    rw [u.ho.inv (pow_ne_zero _ u.kn),u.ho.pow u.kn,u.ok]
    norm_num
  exact (u.ho.ge_mul (u.bounded (pow_mem u.nm 2)) (u.ho.ge_sub (.of_eq u.ho.one) hi)).mono
    (by norm_num)

theorem w_ord (hy : u.Y ≠ 0) : u.o u.W = u.o u.Y + 2 := by
  rw [W,u.ho.div (mul_ne_zero u.nz hy) (pow_ne_zero _ u.kn),u.ho.mul _ _ u.nz hy,
    u.no,u.ho.pow u.kn,u.ok]
  norm_num

theorem w_ne (hy : u.Y ≠ 0) : u.W ≠ 0 :=
  div_ne_zero (mul_ne_zero u.nz hy) (pow_ne_zero _ u.kn)

theorem spin_bound (ha : 0 ≤ a) (hx : OrdGe u.o u.x (-a)) (hp : OrdGe u.o u.P (-a))
    (hv : OrdGe u.o u.v (-a)) : OrdGe u.o u.Y (-(2+2*a)) := by
  by_cases hy : u.Y = 0
  · exact .inl hy
  have hd := u.loss u.xm hx (neg_nonpos.mpr ha) hv hp
  rw [u.dtilt] at hd
  have ht := u.ho.ge_sub hd (u.ho.ge_add ((u.ho.ge_pow hx 2).mono (by norm_num; linarith))
    (u.lower_bound.mono (by linarith)))
  rw [add_sub_cancel_left] at ht
  have h' := ht.resolve_left (mul_ne_zero two_ne (u.w_ne hy))
  rw [u.ho.mul _ _ two_ne (u.w_ne hy),u.two_ord,u.w_ord hy] at h'
  exact .inr (by linarith)

theorem initial_x (ha : 0 < a) (hx : OrdGe u.o u.x (-a)) (hp : OrdGe u.o u.P (-a))
    (hv : Higher u.o u.v (-a)) :
    Higher u.o (u.x^2+2*u.W - (a:Ser)*u.P*u.x) (-(2*a)) := by
  have hd := u.principal u.xm hx (neg_lt_zero.mpr ha) hv hp
  rw [u.dtilt,Rat.cast_neg] at hd
  convert (hd.sub u.ho (Higher.of_ge u.lower_bound (by linarith))).mono
    (show -(2*a) ≤ -a + -a by linarith) using 1
  ring

theorem x_in (hv : u.v ≠ 0) :
    u.x ∈ u.F ∧ u.v = derivative ℂ u.x ∧
      Transcendental (IndependentClock.base u.d u.s) u.x := by
  rcases u.shape with h|⟨he,hd,hx⟩
  · exact (hv h.2).elim
  exact ⟨by rw [he]; exact Torsion.mem_over,hd,hx⟩

/-- Characterize the case where the tilt motion must be kept. -/
theorem fast (hv : u.v ≠ 0) (hm : u.o u.v < 0) :
    OrdGe u.o u.x 0 ∧ u.Y ≠ 0 ∧ u.o u.Y = u.o u.v - 2 := by
  obtain ⟨hx,he,_⟩ := u.x_in hv
  have h := u.bounded (pow_mem hx 2)
  have he' : u.v + -(u.x^2+u.lower) = 2*u.W := by
    rw [he,u.dtilt]; ring
  have hd := u.ho.add_exact hv rfl (u.ho.ge_neg (u.ho.ge_add h u.lower_bound)) hm
  rw [he'] at hd
  have hy : u.Y ≠ 0 := by
    intro h'
    apply hd.1
    simp [W,h']
  have hh := hd.2
  rw [u.ho.mul _ _ two_ne (u.w_ne hy),u.two_ord,u.w_ord hy] at hh
  exact ⟨u.bounded hx,hy,by linarith⟩

end
end QS.ClockExclusion.Site
