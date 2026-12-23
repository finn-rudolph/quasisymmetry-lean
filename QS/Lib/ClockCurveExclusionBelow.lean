module

public import QS.Lib.ClockCurveExclusionFractionEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! First fractional corrections to the growing spin below one.
The same two minors isolate the single 3/5 test. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

variable {u : Curve} {w : EndPlace u} {t : ℂ}

theorem Fraction.early (f : Fraction w) (ho : w.o f.e < -w.o u.k)
    {x : Ser} {a : ℂ} (h : (x-c a)*u.k ∈ w.reg) : f.Has x a 0 := by
  apply f.raw (b := 0)
  have hh : w.small (u.k⁻¹/f.e) := by
    right
    rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
    exact sub_pos.mpr ho
  simp only [map_zero,zero_div,sub_zero]
  convert hh.mul h using 1
  have hn := u.nk
  field_simp

theorem Fraction.phase (f : Fraction w) (hk : w.o u.k = w.o u.z)
    (he : (u.P-c (Complex.I*u.n))/f.e ∈ w.reg) (ht : t ≠ 0) :
    ∃ r d : ℂ, f.Has (u.z/u.k) (-u.n/(t*r)) d := by
  have ho : w.o (u.z/u.k) = 0 := by rw [w.law.div u.nz u.nk,hk,sub_self]
  have hn := div_ne_zero u.nz u.nk
  have hm := div_mem u.E_z u.state.1
  obtain ⟨a,ha⟩ := w.residue (u.mem_E.mp hm) (Or.inr ho.ge) u.nz w.pole.ne
  have ha' : a ≠ 0 := by
    intro hz
    rw [hz,map_zero,sub_zero] at ha
    exact (ha.resolve_left hn).ne ho.symm
  let x := u.z/u.k-c a
  have hx : x ∈ u.E := sub_mem hm (C_mem _ _)
  have hd : derivative ℂ x = -(u.z/u.k)*(u.P-c (Complex.I*u.n)) := by
    unfold x
    rw [map_sub,derivative_C,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,u.Dz,P]
    have hk' := u.nk
    field_simp
    ring
  have hl : x/f.e ∈ w.reg := by
    by_cases hz : x = 0
    · rw [hz,zero_div]; exact w.reg.zero_mem
    have hh := (w.derivative_exact hx hz (ha.resolve_left hz).ne').2
    have hm' : derivative ℂ x/f.e ∈ w.reg := by
      rw [hd,mul_div_assoc]
      exact w.reg.mul_mem (w.reg.neg_mem (Or.inr ho.ge)) he
    have h' := (w.derivative_exact hx hz (ha.resolve_left hz).ne').1
    have hb := (w.mem.mp hm').resolve_left (div_ne_zero h' f.nz)
    rw [w.law.div h' f.nz,hh] at hb
    exact Or.inr (by rw [w.law.div hz f.nz]; exact hb)
  obtain ⟨d,h⟩ := w.residue (u.mem_E.mp (div_mem hx f.alg)) hl u.nz w.pole.ne
  refine ⟨-u.n/(t*a),d,f.raw (b := 0) ?_⟩
  have hc : -u.n/(t*(-u.n/(t*a))) = a := by
    have h₀ := u.nn
    field_simp
  rw [hc,map_zero,zero_div,sub_zero]
  exact h

namespace EndPlace

variable (w : EndPlace u)

private theorem pairFirst {x y : Ser} (hk : w.o u.k < 0)
    (hx : x ∈ u.E) (hy : y ∈ u.E) (hs : w.small x) (ht : w.small y)
    (hn : ¬(u.k*x ∈ w.reg ∧ u.k*y ∈ w.reg)) :
    ∃ (f : Fraction w) (a b : ℂ), w.o f.e < -w.o u.k ∧
      w.small (x/f.e-c a) ∧ w.small (y/f.e-c b) ∧ ¬(a = 0 ∧ b = 0) := by
  have choose {p q : Ser} (hp : p ∈ u.E) (hq : q ∈ u.E) (hh : w.small p)
      (hn : ¬(u.k*p ∈ w.reg ∧ u.k*q ∈ w.reg))
      (he : p ≠ 0) (hl : q/p ∈ w.reg) :
      ∃ (f : Fraction w) (b : ℂ), w.o f.e < -w.o u.k ∧
        w.small (p/f.e-c 1) ∧ w.small (q/f.e-c b) := by
    have ho : w.o p < -w.o u.k := by
      by_contra! hb
      have hr : u.k*p ∈ w.reg := Or.inr (by rw [w.law.mul _ _ u.nk he]; linarith)
      apply hn
      refine ⟨hr,?_⟩
      convert w.reg.mul_mem hr hl using 1
      field_simp
    obtain ⟨b,hb⟩ := w.residue (u.mem_E.mp (div_mem hq hp)) hl u.nz w.pole.ne
    refine ⟨⟨hk,p,hp,he,hh.resolve_left he,ho.ne,by linarith⟩,b,ho,Or.inl ?_,hb⟩
    change p/p-c 1 = 0
    rw [div_self he,map_one,sub_self]
  have h : x ≠ 0 ∧ y/x ∈ w.reg ∨ y ≠ 0 ∧ x/y ∈ w.reg := by
    by_cases hx₀ : x = 0
    · right
      rw [hx₀,zero_div]
      refine ⟨fun hy₀ => hn ?_,w.reg.zero_mem⟩
      rw [hx₀,hy₀,mul_zero]
      exact ⟨w.reg.zero_mem,w.reg.zero_mem⟩
    by_cases hy₀ : y = 0
    · exact Or.inl ⟨hx₀,Or.inl (by rw [hy₀,zero_div])⟩
    rcases le_total (w.o x) (w.o y) with h | h
    · exact Or.inl ⟨hx₀,Or.inr (by rw [w.law.div hy₀ hx₀]; exact sub_nonneg.mpr h)⟩
    exact Or.inr ⟨hy₀,Or.inr (by rw [w.law.div hx₀ hy₀]; exact sub_nonneg.mpr h)⟩
  rcases h with ⟨hp,hl⟩ | ⟨hp,hl⟩
  · obtain ⟨f,b,ho,h₁,h₂⟩ := choose hx hy hs hn hp hl
    exact ⟨f,1,b,ho,h₁,h₂,fun h => one_ne_zero h.1⟩
  obtain ⟨f,a,ho,h₁,h₂⟩ := choose hy hx ht (fun h => hn h.symm) hp hl
  exact ⟨f,a,1,ho,h₂,h₁,fun h => one_ne_zero h.2⟩

theorem first_fraction (hk : w.o u.k = w.o u.z) (hg : t^2 = u.g) (ht : t ≠ 0)
    (hx : w.small (u.x-c (-Complex.I*u.n))) (hy : w.small (u.Y/u.k-c t))
    (hn : ¬(u.firstSpeed ∈ w.reg ∧ u.Y-c t*u.k ∈ w.reg)) :
    ∃ (f : Fraction w) (a b : ℂ), f.order = 3/5 ∧ u.g = -1 ∧ b ≠ 0 ∧
      w.small ((u.P-c (Complex.I*u.n))/f.e-c a) ∧
      w.small ((u.Y/u.k-c t)/f.e-c b) ∧ 5*Complex.I*a+6*u.n*b*t = 0 := by
  have hl := hk.trans_lt w.pole
  have hp : u.P ∈ u.E := div_mem (u.E_closed _ u.state.1) u.state.1
  have hY := div_mem u.state.2.2.2.2.2 u.state.1
  obtain ⟨f,a,b,ho,ha,hb,hn'⟩ := w.pairFirst hl (sub_mem hp (C_mem _ _))
    (sub_mem hY (C_mem _ _)) (w.speed_one hk) hy (by
      rw [mul_sub u.k (u.Y/u.k),mul_div_cancel₀ _ u.nk,mul_comm u.k (c t)]
      exact hn)
  have he := w.reg.add_mem ha.regular (w.const a)
  rw [sub_add_cancel] at he
  obtain ⟨r,d,hz⟩ := f.phase hk he ht
  have h₁ : f.Has u.x (-Complex.I*u.n) 0 := by
    apply f.early ho
    have hr : u.Y/u.k ∈ w.reg := by
      simpa only [sub_add_cancel] using w.reg.add_mem hy.regular (w.const t)
    have hm : u.tilt ∈ w.reg := by
      apply w.no_resonance (a := u.tilt) (b := u.P+u.x-c Complex.I*c u.n) (s := -1)
        (by decide) u.tilt_E
      · convert (w.speed_one hk).add hx using 1
        simp only [rate,map_mul,map_neg,Rat.cast_neg,Rat.cast_one,map_one]
        ring
      rw [u.tilt_D,sub_right_comm,add_sub_cancel_left]
      exact w.reg.sub_mem (w.reg.mul_mem (w.reg.mul_mem (ofNat_mem _ 2) (w.const _)) hr)
        (w.reg.mul_mem (w.reg.pow_mem (w.const _) _) (w.reg.pow_mem (w.inv_mem hl.le) _))
    convert hm using 1
    rw [tilt,map_mul,map_neg]
    ring
  have h₂ := f.raw (b := 0) (x := u.P) (a := Complex.I*u.n) (d := a) (by
    rwa [map_zero,zero_div,sub_zero])
  have h₃ := f.raw (b := 0) (x := u.Y/u.k) (a := t) (d := b) (by
    rwa [map_zero,zero_div,sub_zero])
  obtain ⟨hq,hm⟩ := f.system hg hk h₁ h₂ h₃ hz
  have hd : det (t^2) f.order = 0 := by
    by_contra he'
    exact hn' (hq.invert u.nn he')
  have hi : f.order < 1 := by
    rw [Fraction.order,EndPlace.index,← hk,← neg_div,div_lt_iff_of_neg hl]
    linarith
  obtain ⟨hs,hg'⟩ := lower_root hi hd (hq.third hm u.nn ht hn')
  have he' := hq.1
  rw [hs,hg'] at he'
  push_cast at he'
  have hh : 5*Complex.I*a+6*u.n*b*t = 0 := by linear_combination -5*he'/3
  refine ⟨f,a,b,hs,hg.symm.trans hg',?_,ha,hb,hh⟩
  intro h
  rw [h,mul_zero,zero_mul,add_zero] at hh
  exact hn' ⟨(mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero (by norm_num) Complex.I_ne_zero),h⟩

end EndPlace

end QS.ClockCurve.Curve
