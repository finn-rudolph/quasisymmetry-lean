module

public import QS.Lib.IndependentClockExclusionTripleJets
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! The six scalar coefficients and the physical slot assignment
at a growing linear pole with bounded spin. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField Parameter TaylorField Site

noncomputable section

structure Expansion (u : Site) (i : Bool) where
  t : Frame u (.bounded i)
  line : u.Line (.bounded i)
  x : ℂ
  v : ℂ
  r : ℂ
  X : ℂ
  V : ℂ
  R : ℂ
  tilt : t.toParameter.Fits (u.x*t.z) 1 (c x) (c X)
  speed : t.toParameter.Fits (u.P*t.z) 1 (c v) (c V)
  spin : t.toParameter.Fits (u.Y*t.z) 0 (c r) (c R)

namespace Expansion

variable {u : Site} {i : Bool}

theorem exists_coeff {t : Parameter u} {x a : Ser}
    (h : t.Reg 2 x) (hm : a ∈ u.F) (ha : Higher u.o (x-a) 0) :
    ∃ b d, t.Fits x a (c b) (c d) := by
  obtain ⟨l,b,d,he⟩ := h
  have hf : t.Fits x (c l) (c b) (c d) := ⟨C_mem _ _,C_mem _ _,C_mem _ _,he⟩
  have hh := ha.sub u.ho hf.base
  rw [sub_sub_sub_cancel_left] at hh
  rw [← sub_eq_zero.mp (u.trivial (sub_mem (C_mem _ _) hm) hh)]
  exact ⟨b,d,hf⟩

theorem of_line (h : u.Line (.bounded i)) (hi : (LinearSpin.bounded i).stable) :
    Nonempty (Expansion u i) := by
  obtain ⟨t⟩ := h.frame
  have hq := t.through_two hi
  obtain ⟨x,X,hx⟩ := exists_coeff hq.tilt (one_mem _) t.tilt
  obtain ⟨v,V,hv⟩ := exists_coeff hq.speed (one_mem _) t.initial
  have ht := t.spin
  rw [t.small i rfl,map_zero] at ht
  obtain ⟨r,R,hr⟩ := exists_coeff hq.spin (zero_mem _) ht
  exact ⟨t,h,x,v,r,X,V,R,hx,hv,hr⟩

variable (w : Expansion u i)

def env : ℕ → Ser
  | 0 => c w.t.κ
  | 1 => c w.t.κ⁻¹
  | 2 => u.n
  | 3 => u.n⁻¹
  | 4 => c w.x
  | 5 => c w.v
  | 6 => c w.r
  | 7 => c w.X
  | 8 => c w.V
  | 9 => c w.R
  | n => if n < 19 then 0 else u.jets n

theorem env_high {n : ℕ} (h : 19 ≤ n) : w.env n = u.jets n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 19+m = m+19 from Nat.add_comm _ _]
  simp [env,show ¬m+19 < 19 by omega]

theorem root : w.t.κ^2*(Site.root i) = 1 := w.t.root

theorem κ_ne : w.t.κ ≠ 0 := by
  intro h
  have hh := w.root
  rw [h] at hh
  norm_num at hh

open Triple Packed

theorem s_tilt : Scalar w.t.toParameter w.env (u.x*w.t.z) Triple.tilt := by
  refine ⟨1,w.x,w.X,?_,Packed.var _ 4,Packed.var _ 7,?_⟩
  · simpa only [map_one,Int.cast_one,Triple.tilt] using num w.env 1
  rw [map_one]
  exact w.tilt

theorem s_speed : Scalar w.t.toParameter w.env (u.P*w.t.z) Triple.speed := by
  refine ⟨1,w.v,w.V,?_,Packed.var _ 5,Packed.var _ 8,?_⟩
  · simpa only [map_one,Int.cast_one,Triple.speed] using num w.env 1
  rw [map_one]
  exact w.speed

theorem s_spin : Scalar w.t.toParameter w.env (u.Y*w.t.z) Triple.spin := by
  refine ⟨0,w.r,w.R,?_,Packed.var _ 6,Packed.var _ 9,?_⟩
  · intro _
    rw [map_zero]; exact empty_val _
  rw [map_zero]
  exact w.spin

theorem s_p : Scalar w.t.toParameter w.env (u.p*w.t.z) (Triple.tilt.add Triple.speed) := by
  convert w.s_tilt.add w.s_speed using 1
  unfold Site.P
  ring

end Expansion
end
end QS.ClockExclusion
