module

public import QS.Lib.IndependentClockExclusionJetMin
public import QS.Lib.IndependentClockExclusionJetSolve
import Mathlib.Tactic.Linarith

/-! The invertible first variations give scalar Taylor polynomials
through degree two even when the value group admits noninteger orders. -/

public section

namespace QS.ClockExclusion.Frame

open ActiveClock MomentField Parameter Site

variable {u : Site} {i : LinearSpin} {t : Frame u i} {r n : ℚ}

structure Expansion (t : Frame u i) (s : ℚ) : Prop where
  tilt : t.toParameter.Reg s (u.x*t.z)
  speed : t.toParameter.Reg s (u.P*t.z)
  spin : t.toParameter.Reg s (u.Y*t.z)

theorem initial_expansion (t : Frame u i) : t.Expansion 0 :=
  ⟨⟨1,0,0,by simpa only [approx,map_one,map_zero,zero_mul,add_zero] using t.tilt⟩,
    ⟨1,0,0,by simpa only [approx,map_one,map_zero,zero_mul,add_zero] using t.initial⟩,
    ⟨t.S,0,0,by simpa only [approx,map_zero,zero_mul,add_zero] using t.spin⟩⟩

theorem step_of (t : Frame u i) {s : ℚ} (hp : 0 < s) (hu : s ≤ 2)
    {b : Ser} (hv : t.toParameter.Reg s (u.P*t.z-b)) (hb : OrdGe u.o b s) :
    t.toParameter.Step s := by
  refine ⟨hp,hu,?_⟩
  have hh := (hv.mul (t.toParameter.var s) hp.le hu).add (Parameter.small (improve t.zpos hb))
  rwa [sub_mul,mul_comm t.z b,sub_add_cancel] at hh

theorem advance (hi : i.stable) (h : t.Expansion r) (hr : 0 ≤ r) (hn : r < n) (hu : n ≤ 2)
    (hf : ∀ {s : ℚ} {x : Ser}, r < s → s < n → t.toParameter.Reg s x → Higher u.o x r →
      Higher u.o x s) : t.Expansion n := by
  obtain ⟨x,y,z,hx⟩ := h.tilt
  obtain ⟨p,q,w,hp⟩ := h.speed
  obtain ⟨j,k,l,hy⟩ := h.spin
  obtain ⟨s,hs,hl,ha,hb,hg,he⟩ := test_order hn hx hp hy
  have reg (a b d : ℂ) (v : Ser) : t.toParameter.Reg s (v-(v-t.toParameter.approx a b d)) := by
    rw [sub_sub_cancel]
    exact ⟨a,b,d,.inl (sub_self _)⟩
  have ht : t.Trial s (u.x*t.z-t.toParameter.approx x y z) (u.P*t.z-t.toParameter.approx p q w)
      (u.Y*t.z-t.toParameter.approx j k l) :=
    ⟨t.step_of (hr.trans_lt hs) (hl.trans hu) (reg p q w _) hb,
      ⟨by rw [map_one]; exact t.tilt,ha,reg _ _ _ _⟩,
      ⟨by rw [map_one]; exact t.initial,hb,reg _ _ _ _⟩,
      ⟨t.spin,hg,reg _ _ _ _⟩,
      sub_mem (mul_mem u.xm t.mem) (approx_mem _ _ _ _),
      sub_mem (mul_mem (sub_mem u.pm u.xm) t.mem) (approx_mem _ _ _ _),
      sub_mem (mul_mem u.ym t.mem) (approx_mem _ _ _ _)⟩
  obtain ⟨ha',hb',hg'⟩ := ht.solve hi
  have hsn : s = n := by
    by_contra hh
    have hh' := lt_of_le_of_ne hl hh
    exact hh (he (hf hs hh' ha' hx) (hf hs hh' hb' hp) (hf hs hh' hg' hy))
  subst n
  constructor
  · simpa only [sub_add_cancel] using ht.tilt.rem.add ha'
  · simpa only [sub_add_cancel] using ht.speed.rem.add hb'
  · simpa only [sub_add_cancel] using ht.spin.rem.add hg'

theorem through_two (t : Frame u i) (hi : i.stable) : t.Expansion 2 := by
  have h₁ : t.Expansion 1 :=
    advance hi t.initial_expansion le_rfl zero_lt_one (by norm_num)
      (fun hs hl h hx => h.first hx hs.le hl)
  exact advance hi h₁ zero_le_one (by norm_num) le_rfl (fun hs hl h hx => h.second hx hs.le hl)

theorem zero_trial (t : Frame u i) (hi : i.stable) : t.Trial 2 0 0 0 := by
  have he := t.through_two hi
  have hp : t.toParameter.Reg 2 (u.P*t.z-0) := by rw [sub_zero]; exact he.speed
  exact ⟨t.step_of (by norm_num) le_rfl hp (.zero _),
    ⟨by rw [map_one]; exact t.tilt,.zero _,by rw [sub_zero]; exact he.tilt⟩,
    ⟨by rw [map_one]; exact t.initial,.zero _,hp⟩,
    ⟨t.spin,.zero _,by rw [sub_zero]; exact he.spin⟩,
    zero_mem _,zero_mem _,zero_mem _⟩

end QS.ClockExclusion.Frame
