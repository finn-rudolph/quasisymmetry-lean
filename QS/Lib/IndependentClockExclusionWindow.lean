module

public import QS.Lib.IndependentClockExclusionCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choice of the intermediate rate and propagation of auxiliary
variables at that rate. The speed and logarithmic spin are the only
unknowns whose jets need the bootstrap. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open TaylorField ActiveClock LaurentSeries MomentField

noncomputable section

structure Good (w : Window) : Prop where
  fast : w.u.FastSpin w.m
  p : OrdGe w.u.o w.u.p (-w.s)
  h : OrdGe w.u.o w.u.h (-w.s)
  top : w.m = 2*w.s ∨ ¬(Higher w.u.o w.u.p (-w.s) ∧ Higher w.u.o w.u.h (-w.s))

theorem make {u : Site} {m : ℚ} (hf : u.FastSpin m) : ∃ w : Window, w.u = u ∧ w.Good := by
  have hh : OrdGe u.o u.h (-m) := by
    have hd := hf.loss _ u.ym _ (OrdGe.of_eq hf.order)
    exact (u.ho.ge_div hd hf.ne).mono (by rw [hf.order]; linarith)
  have hm := hf.pos
  by_cases h : OrdGe u.o u.p 0 ∧ OrdGe u.o u.h 0
  · refine ⟨⟨u,m/2,m,by linarith,by linarith,by linarith⟩,rfl,hf,
      h.1.mono (by dsimp; linarith),h.2.mono (by dsimp; linarith),.inl (by dsimp; ring)⟩
  obtain ⟨s,hs⟩ := scale h
  have hm' : s ≤ m := by
    by_contra! he
    exact hs.attained ⟨.of_ge hf.shifted (by linarith),.of_ge hh (by linarith)⟩
  rcases le_total m (2*s) with e|e
  · exact ⟨⟨u,s,m,hs.pos,hm',e⟩,rfl,hf,hs.tilt,hs.speed,.inr hs.attained⟩
  exact ⟨⟨u,m/2,m,by linarith,by linarith,by linarith⟩,rfl,hf,
    hs.tilt.mono (by dsimp; linarith),hs.speed.mono (by dsimp; linarith),
    .inl (by dsimp; ring)⟩

structure State (w : Window) (L : ℚ) (n : ℕ) : Prop where
  p : w.Cap L n w.u.p w.s w.m
  h : w.Cap L n w.u.h w.s w.m
  x : w.Cap L n w.u.x w.s w.m
  k : w.Cap L n w.u.k 1 1
  ki : w.Cap L n w.u.k⁻¹ (-1) (-1)
  y : w.Cap L n w.u.Y (2+w.m) (2+w.m)
  yi : w.Cap L n w.u.Y⁻¹ (-(2+w.m)) (-(2+w.m))

variable {w : Window} {n : ℕ} {L : ℚ}

theorem Good.base (h : w.Good) (L : ℚ) : w.State L 0 := by
  refine ⟨.zero w.le h.p,.zero w.le h.h,.zero w.le (h.fast.tilt.mono (neg_nonpos.mpr w.pos.le)),
    .zero le_rfl (.of_eq w.u.ok),.zero le_rfl (.of_eq ?_),.zero le_rfl (.of_eq h.fast.order),
    .zero le_rfl (.of_eq ?_)⟩
  · rw [w.u.ho.inv w.u.kn,w.u.ok]
  rw [w.u.ho.inv h.fast.ne,h.fast.order]

theorem State.P (h : w.State L n) : w.Cap L n w.u.P w.s w.m := h.p.sub h.x

theorem State.W (h : w.State L n) (hl : 0 ≤ L) : w.Cap L n w.u.W (w.s+w.s) (w.m+w.m) := by
  have hm : w.u.n ∈ w.u.d.pairClockField w.u.s := C_mem _ _
  rw [Site.W,div_eq_mul_inv,← inv_pow]
  exact Cap.times hl (Cap.scalar hl hm h.y) (Cap.pow hl h.ki 2)
    (by push_cast; linarith [w.twice]) (by push_cast; linarith [w.pos,w.le]) (add_le_add w.le w.le)

theorem State.dx (h : w.State L n) (hl : 0 ≤ L) :
    w.Cap L n (derivative ℂ w.u.x) (w.s+w.s) (w.m+w.m) := by
  have hm : w.u.n ∈ w.u.d.pairClockField w.u.s := C_mem _ _
  have he := add_le_add w.le w.le
  have hk := (Cap.pow hl h.ki 4).mono (C := 0) (D := 0) (by norm_num) (by norm_num) le_rfl
  rw [w.u.dtilt,Site.lower,← inv_pow]
  refine ((Cap.pow hl h.x 2).mono (by push_cast; linarith) (by push_cast; linarith) he).add
    ((Cap.scalar hl (pow_mem hm 2) ((Cap.one w L n).sub hk)).mono (by linarith [w.pos])
      (by linarith [w.le,w.pos]) he) |>.add (Cap.scalar hl (ofNat_mem _ 2) (h.W hl))

theorem Good.advance (hg : w.Good) (hl : 0 ≤ L) (h : w.State L n)
    (hp : w.Cap L (n+1) w.u.p w.s w.m) (hh : w.Cap L (n+1) w.u.h w.s w.m) :
    w.State L (n+1) := by
  have h₀ := hg.base L
  refine ⟨hp,hh,h₀.x.succ (h.dx hl),h₀.k.succ ?_,h₀.ki.succ ?_,h₀.y.succ ?_,h₀.yi.succ ?_⟩
  · rw [w.u.dk]
    exact Cap.mul hl h.k h.P
  · rw [derivative_inv w.u.kn,w.u.dk]
    convert (Cap.mul hl h.ki h.P).neg using 1
    field_simp [w.u.kn]
  · convert Cap.mul hl h.y h.h using 1
    unfold Site.h
    field_simp [hg.fast.ne]
  rw [derivative_inv hg.fast.ne]
  convert (Cap.mul hl h.yi h.h).neg using 1
  unfold Site.h
  field_simp [hg.fast.ne]

end
end QS.ClockExclusion.Window
