module

public import QS.Lib.IndependentClockSupportCore
public import QS.Lib.IndependentClockSupportLoss
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Regularity of every input after accounting for its own clock pole.
This is before multiplying any of the scaled rows. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World)
open Site Site.Fibre Site.Fibre.Watch PressurePlace PressurePlace.Face

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M]
  {a : p.Pair M} (c : Chart a) {w : Window a.b}

def incl (a : p.Pair M) := a.j.comp p.ι

theorem base (z : ℂ) : c.φ (baseMap u z) = scalar (incl a z) := c.scalar _

theorem y0 : c.y 0 = scalar (incl a (orientation f.r)) := base c _
theorem y2 : c.y 2 = scalar (incl a u.N) := base c _
theorem y3 : c.y 3 = scalar (incl a u.N⁻¹) := base c _
theorem profile {i : ℕ} (hi : 25 ≤ i) {z : ℂ} (h : u.jets i = ClockExclusion.c z) :
    c.y i = scalar (incl a z) := (f.data_profile c.φ hi h).trans (base c _)

theorem signs : c.y 0^2 = -1 ∧ c.y 2*c.y 3 = 1 := by
  rw [y0,y2,y3,← map_pow,← map_pow,Site.j_sq,map_neg,map_one,map_neg,map_one,
    ← map_mul,← map_mul,mul_inv_cancel₀ u.N_ne,map_one,map_one]
  exact ⟨rfl,rfl⟩

theorem first_modes : ∃ A B : M, c.y 19 = scalar A * c.φ f.back ∧
    c.y 20 = scalar B * c.t := by
  by_cases h : u.present 1 1
  · obtain ⟨A,B,hp⟩ := u.polar f.r (.inl rfl) h
    exact ⟨incl a A,incl a B,by rw [← base,← base];exact f.first_pair c.φ hp⟩
  exact ⟨0,0,by rw [map_zero,zero_mul,zero_mul]; exact f.no_first c.φ h⟩

theorem second_modes : ∃ A B : M, c.y 21 = scalar A * c.φ f.back^2 ∧
    c.y 22 = scalar B * c.t^2 := by
  by_cases h : u.present 2 2
  · obtain ⟨A,B,hp⟩ := u.polar f.r (.inr rfl) h
    exact ⟨incl a A,incl a B,by rw [← base,← base];exact f.second_pair c.φ hp⟩
  exact ⟨0,0,by rw [map_zero,zero_mul,zero_mul]; exact f.no_second c.φ h⟩

theorem back_tick : c.φ f.back * c.t = 1 := by
  rw [Chart.t,mul_comm,← map_mul,f.tick_back,map_one]

theorem tick (w : Window a.b) : Small w c.t := by rw [Chart.t,c.tick]; exact Small.tick w

variable [CharZero M]

theorem cubic {v : World M} {d : ℕ} (h : f.Cubic c.φ d v) (hd : d ≤ 3) :
    Good w (v * c.t^3) := by
  obtain ⟨A,B,hv⟩ := h
  have ht := (tick c w).good
  rw [hv,base,base,add_mul,mul_assoc,mul_assoc,show 3 = d+(3-d) by omega,pow_add,← mul_assoc
    (c.φ f.back^d),← mul_pow,back_tick,one_pow,one_mul]
  exact ((Good.const _).mul (ht.pow _)).add ((Good.const _).mul
    ((ht.pow _).mul ((ht.pow _).mul (ht.pow _))))

structure Regular (c : Chart a) (w : Window a.b) : Prop where
  x : Good w (c.y 4)
  v : Good w (c.y 5)
  spin : Good w (c.y 12)

variable {c}

theorem Regular.act (h : Regular c w) {v : World M} (hv : Good w v) : Good w (c.D v) :=
  hv.motion ((h.x.sub h.v).sub .one) _

theorem Regular.speed (h : Regular c w) (i : ℕ) (hi : i ≤ 6) : Good w (c.y (5+i)) := by
  induction i with
  | zero => exact h.v
  | succ i ih => rw [← c.equations.speed _ hi]; exact h.act (ih (by omega))

theorem Regular.jet (h : Regular c w) (i : ℕ) (hi : i ≤ 6) : Good w (c.y (12+i)) := by
  induction i with
  | zero => exact h.spin
  | succ i ih =>
    rw [c.equations.spin _ hi]
    specialize ih (by omega)
    exact (h.act ih).add ((h.v.sub h.x).mul ih)

theorem Regular.usual (h : Regular c w) (i : ℕ) (hi : i < 19) (hn : i ≠ 1) : Good w (c.y i) := by
  by_cases hv : 12 ≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
    exact h.jet k (by omega)
  by_cases hs : 5 ≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    exact h.speed k (by omega)
  rcases (show i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl
  · rw [y0]; exact .const _
  · rw [y2]; exact .const _
  · rw [y3]; exact .const _
  exact h.x

theorem Regular.raw (h : Regular c w) (i : ℕ) :
    Good w (cover c.t (Harmonic.inputs c.y) i) := by
  have hj := h.usual 0 (by decide) (by decide)
  have hn := h.usual 2 (by decide) (by decide)
  have ht := (tick c w).good
  by_cases hi : i < 19
  · rw [cover,show cost i = 0 by unfold cost; split_ifs <;> omega,pow_zero,mul_one]
    have hy (j : ℕ) (hj : j < 19) (hj' : j ≠ 1) := h.usual j hj hj'
    have rate := hj.mul hn
    interval_cases i <;>
      simp only [Harmonic.inputs,Harmonic.model,Harmonic.rate,Harmonic.j,Harmonic.n,
        Edge.prod,Formula.val,val_power,Int.cast_one]
    · exact .one
    · exact .one
    · exact hn
    · exact hy 3 (by decide) (by decide)
    · exact rate.mul (hy 4 (by decide) (by decide))
    · exact rate.mul (hy 5 (by decide) (by decide))
    · exact (rate.pow 2).mul (hy 6 (by decide) (by decide))
    · exact (rate.pow 3).mul (hy 7 (by decide) (by decide))
    · exact (rate.pow 4).mul (hy 8 (by decide) (by decide))
    · exact (rate.pow 5).mul (hy 9 (by decide) (by decide))
    · exact (rate.pow 6).mul (hy 10 (by decide) (by decide))
    · exact (rate.pow 7).mul (hy 11 (by decide) (by decide))
    · exact hy 12 (by decide) (by decide)
    · exact rate.mul (hy 13 (by decide) (by decide))
    · exact (rate.pow 2).mul (hy 14 (by decide) (by decide))
    · exact (rate.pow 3).mul (hy 15 (by decide) (by decide))
    · exact (rate.pow 4).mul (hy 16 (by decide) (by decide))
    · exact (rate.pow 5).mul (hy 17 (by decide) (by decide))
    · exact (rate.pow 6).mul (hy 18 (by decide) (by decide))
  by_cases hh : 25 ≤ i
  · rw [cover,show cost i = 0 by unfold cost;split_ifs <;> omega,pow_zero,mul_one]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [Nat.add_comm]
    change Good w (c.y (k+25))
    suffices ∃ z, u.jets (k+25) = ClockExclusion.c z by
      obtain ⟨z,hz⟩ := this
      rw [profile c (by omega) hz];exact .const _
    by_cases hk : k ≤ 13
    · interval_cases k <;> exact ⟨_,ActiveClock.taylor_const _ _⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 14 ≤ k by omega)
    rw [Nat.add_comm 14,add_assoc]
    exact ⟨_,ActiveClock.taylor_const _ _⟩
  obtain ⟨A,B,ha,hb⟩ := first_modes c
  obtain ⟨L,R,hl,hr⟩ := second_modes c
  have h₁ : Good w (c.y 19*c.t) := by rw [ha,mul_assoc,back_tick,mul_one];exact .const _
  have h₂ : Good w (c.y 20*c.t) := by rw [hb];exact ((Good.const _).mul ht).mul ht
  have h₃ : Good w (c.y 21*c.t^2) := by
    rw [hl,mul_assoc,← mul_pow,back_tick,one_pow,mul_one];exact .const _
  have h₄ : Good w (c.y 22*c.t^2) := by
    rw [hr];exact ((Good.const _).mul (ht.pow _)).mul (ht.pow _)
  interval_cases i
  · simp only [cover,show cost 19 = 1 by decide,Harmonic.inputs,Harmonic.model,Harmonic.rate,
      Harmonic.j,Harmonic.n,Edge.prod,Edge.sum,Formula.val,pow_one,mul_assoc,add_mul]
    exact hj.mul (hn.mul (h₁.add h₂))
  · simp only [cover,show cost 20 = 1 by decide,Harmonic.inputs,Harmonic.model,Harmonic.n,
      Edge.prod,Edge.sum,Formula.val,pow_one,mul_assoc,add_mul]
    exact hn.mul (((Good.int (-1)).mul h₁).add h₂)
  · simp only [cover,show cost 21 = 2 by decide,Harmonic.inputs,Harmonic.model,Harmonic.rate,
      Harmonic.j,Harmonic.n,Edge.prod,Edge.sum,Formula.val,mul_assoc,add_mul]
    exact hj.mul (hn.mul (hn.mul (h₃.add h₄)))
  · simp only [cover,show cost 22 = 2 by decide,Harmonic.inputs,Harmonic.model,Harmonic.n,
      Edge.prod,Edge.sum,Formula.val,val_power,mul_assoc,add_mul]
    exact (hn.pow 2).mul (((Good.int (-1)).mul h₃).add h₄)
  · exact cubic c (f.cubics c.φ).1 (by decide)
  exact cubic c (f.cubics c.φ).2 (by decide)

theorem Regular.compare (h : Regular c w) (hx : Small w (c.y 4-1)) (i : ℕ) :
    Same w (cover c.t (Harmonic.inputs c.y) i) (cover c.t (Core.inputs c.y) i) := by
  refine ⟨h.raw i,?_⟩
  by_cases hi : i = 4
  · subst i
    have hj := h.usual 0 (by decide) (by decide)
    have hn := h.usual 2 (by decide) (by decide)
    simp only [cover,show cost 4 = 0 by decide,pow_zero,mul_one,Core.inputs,Core.fixed,
      ↓reduceIte,Harmonic.inputs,Harmonic.model,Harmonic.rate,Harmonic.n,Harmonic.j,
      Edge.prod,Formula.val,← mul_sub_one]
    exact hx.left (hj.mul hn)
  simp only [cover,Core.inputs,Core.fixed,ite_eq_right hi,Harmonic.inputs,sub_self]
  exact .zero

end
end QS.ClockExclusion.Support
