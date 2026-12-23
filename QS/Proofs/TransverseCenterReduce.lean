module

public import QS.Proofs.TransverseCenterFlow
public import QS.Proofs.TransverseCenterIdeal
import Mathlib.Tactic.Ring

/-! Interpretation of the degree and the vanishing factors in M. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

open Projective

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def Null (v : LField) : Prop := ∃ x : u.R, x.val = v ∧ u.chart.AxisIdeal x

namespace Null

variable {u} {v w : LField}

theorem mem (h : u.Null v) : v ∈ u.R := by
  obtain ⟨x,rfl,_⟩ := h; exact x.2

theorem proj {v : u.R} (h : u.Null v.val) : u.chart.AxisIdeal v := by
  obtain ⟨x,hx,he⟩ := h
  rwa [← (show x = v from Subtype.ext hx)]

theorem add (h : u.Null v) (g : u.Null w) : u.Null (v+w) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := g
  exact ⟨x+y,rfl,hx.add hy⟩

theorem sub (h : u.Null v) (g : u.Null w) : u.Null (v-w) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := g
  exact ⟨x-y,rfl,hx.sub hy⟩

theorem neg (h : u.Null v) : u.Null (-v) := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨-x,rfl,hx.neg⟩

theorem mul (h : u.Null v) (g : w ∈ u.R) : u.Null (v*w) := by
  obtain ⟨x,rfl,hx⟩ := h
  let a : u.R := ⟨w,g⟩
  exact ⟨x*a,rfl,Chart.AxisIdeal.mul hx a⟩

theorem pow (h : u.Null v) {j : ℕ} (hj : 0 < j) : u.Null (v^j) := by
  obtain ⟨x,rfl,hx⟩ := h
  exact ⟨x^j,rfl,hx.pow hj⟩

theorem small (h : u.Small v) : u.Null v :=
  ⟨⟨_,h.mem⟩,rfl,Chart.AxisIdeal.from_boundary (u.boundary h)⟩

end Null

theorem Bound.mem0 {u : Signed z} {n : ℕ} {v : LField} (e : u.Bound n 0 v) :
    c z^n*v ∈ u.R := by simpa only [Bound,pow_zero,mul_one] using e

theorem Small.pow {u : Signed z} {v : LField} (h : u.Small v) {j : ℕ} (hj : 0 < j) :
    u.Small (v^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ']
  exact h.mul (pow_mem h.mem _)

theorem Small.neg {u : Signed z} {v : LField} (h : u.Small v) : u.Small (-v) := by
  rw [show -v = (-1:LField)*v by ring]
  exact h.scale (neg_mem (one_mem u.R))

theorem mark (h : Path z) {v : LField} {n k : ℕ} (e : Mark z n k v) :
    c z^n*v ∈ u.R ∧ (0 < k → u.Small (c z^n*v)) := by
  induction e with
  | tilt => exact ⟨(Bound.tilt u).mem0,by simp⟩
  | p => exact ⟨(Bound.p u).mem0,by simp⟩
  | t => exact ⟨(Bound.t u).mem0,by simp⟩
  | alpha => exact ⟨(Bound.alpha u).mem0,by simp⟩
  | beta => exact ⟨(Bound.beta u).mem0,by simp⟩
  | gamma => exact ⟨(Bound.gamma u).mem0,by simp⟩
  | da => exact ⟨(u.dalpha h).mem0,by simp⟩
  | r =>
    refine ⟨(Bound.base (u.rm h.toCorrect)).mem0,fun _ => ⟨0,1,?_⟩⟩
    simp only [Subalgebra.coe_zero,Subalgebra.coe_one,mul_zero,zero_add,mul_one]
    rw [pow_zero,one_mul]
    exact (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
      (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm))
  | real r => exact ⟨(Bound.real u r).mem0,by simp⟩
  | num n => exact ⟨(Bound.num u n).mem0,by simp⟩
  | one => exact ⟨(Bound.one u).mem0,by simp⟩
  | @mul i j n m x y _ _ ih jh =>
    rw [pow_add,mul_mul_mul_comm]
    refine ⟨mul_mem ih.1 jh.1,fun k => ?_⟩
    rcases Nat.add_pos_iff_pos_or_pos.mp k with a|a
    · exact (ih.2 a).mul jh.1
    rw [mul_comm]
    exact (jh.2 a).mul ih.1
  | pow _ d ih =>
    rw [pow_mul,← mul_pow]
    refine ⟨pow_mem ih.1 d,fun k => ?_⟩
    have a := Nat.pos_of_mul_pos_left k
    exact (ih.2 (Nat.pos_of_mul_pos_right k)).pow a
  | frac _ d ih =>
    rw [div_eq_mul_inv,← mul_assoc]
    exact ⟨mul_mem ih.1 (u.invNat d),fun k => (ih.2 k).mul (u.invNat d)⟩
  | @minus n k v _ ih =>
    rw [show c z^n*(-v) = -(c z^n*v) by ring]
    exact ⟨neg_mem ih.1,fun k => (ih.2 k).neg⟩

theorem lower (h : Path z) {v : LField} (e : Angle.Lower z v) : u.Small (c z^4*v) := by
  induction e with
  | add _ _ ih jh => rw [mul_add]; exact ih.add jh
  | sub _ _ ih jh => rw [mul_sub]; exact ih.sub jh
  | @term v i j hv hi hk =>
    obtain ⟨m,b⟩ := u.mark h hv
    have a : u.Bound i 0 v := by rw [Bound,pow_zero,mul_one]; exact m
    rcases hk with hlt|hj
    · simpa only [pow_zero,mul_one] using a.drop hi le_rfl (.inl hlt)
    rcases hi.eq_or_lt with rfl|hlt
    · exact b hj
    simpa only [pow_zero,mul_one] using a.drop hi le_rfl (.inl hlt)

end
end QS.RankTransverse.V.Fast.Angle.Signed
