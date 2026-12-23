module

public import QS.Lib.ClockSpinVariationRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Select a common variation below one or between one and two.
Riccati gives enough control on x for each use of the same test. -/

@[expose] public section

namespace QS.ClockCurve.Curve.SpinJet

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {t : ℂ}

private theorem early_pair {x y : Ser} (hk : w.o u.k < 0)
    (hx : x ∈ u.E) (hy : y ∈ u.E) (hs : w.small x) (ht : w.small y)
    (hn : ¬(u.k*x ∈ w.reg ∧ u.k*y ∈ w.reg)) :
    ∃ (f : Fraction w) (a b : ℂ), w.o f.e < -w.o u.k ∧
      AtValue w (x/f.e) a ∧ AtValue w (y/f.e) b ∧ (a = 1 ∨ b = 1) := by
  have choose {x y : Ser} (hx : x ∈ u.E) (hy : y ∈ u.E) (hs : w.small x)
      (hn : ¬(u.k*x ∈ w.reg ∧ u.k*y ∈ w.reg)) (hl : y/x ∈ w.reg) (he : x ≠ 0) :
      ∃ (f : Fraction w) (b : ℂ), w.o f.e < -w.o u.k ∧
        AtValue w (x/f.e) 1 ∧ AtValue w (y/f.e) b := by
    have ho : w.o x < -w.o u.k := by
      by_contra! hb
      have hh : u.k*x ∈ w.reg := Or.inr (by rw [w.law.mul _ _ u.nk he]; linarith)
      apply hn
      refine ⟨hh,?_⟩
      convert w.reg.mul_mem hh hl using 1
      field_simp
    obtain ⟨b,hb⟩ := w.residue (u.mem_E.mp (div_mem hy hx)) hl u.nz w.pole.ne
    refine ⟨⟨hk,x,hx,he,hs.resolve_left he,ho.ne,by linarith⟩,b,ho,?_,hb⟩
    change AtValue w (x/x) 1
    rw [div_self he]
    exact AtValue.one _
  have hp : y/x ∈ w.reg ∧ x ≠ 0 ∨ x/y ∈ w.reg ∧ y ≠ 0 := by
    by_cases hx₀ : x = 0
    · refine Or.inr ⟨Or.inl (by rw [hx₀,zero_div]),fun hy₀ => hn ?_⟩
      rw [hx₀,hy₀,mul_zero]
      exact ⟨w.reg.zero_mem,w.reg.zero_mem⟩
    by_cases hy₀ : y = 0
    · exact Or.inl ⟨Or.inl (by rw [hy₀,zero_div]),hx₀⟩
    rcases le_total (w.o x) (w.o y) with h | h
    · exact Or.inl ⟨Or.inr (by rw [w.law.div hy₀ hx₀]; exact sub_nonneg.mpr h),hx₀⟩
    exact Or.inr ⟨Or.inr (by rw [w.law.div hx₀ hy₀]; exact sub_nonneg.mpr h),hy₀⟩
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · obtain ⟨f,b,ho,hx,hy⟩ := choose hx hy hs hn h₁ h₂
    exact ⟨f,1,b,ho,hx,hy,Or.inl rfl⟩
  obtain ⟨f,a,ho,hy,hx⟩ := choose hy hx ht (fun h => hn h.symm) h₁ h₂
  exact ⟨f,a,1,ho,hx,hy,Or.inr rfl⟩

def tiltDiff (u : Curve) (t : ℂ) := u.tilt-c (-Complex.I*t*(3/2))

theorem P_mem (u : Curve) : u.P ∈ u.E := div_mem (u.E_closed _ u.state.1) u.state.1

namespace Base

variable (h : Base w t)
include h

theorem below :
    u.k*(u.P-c (speed₀ u)) ∈ w.reg ∧ u.k*(u.Y/u.k-c t) ∈ w.reg := by
  by_contra hn
  obtain ⟨f,a,b,ho,ha,hb,he⟩ := early_pair h.hk (sub_mem (P_mem u) (C_mem _ _))
    (sub_mem (div_mem u.state.2.2.2.2.2 u.state.1) (C_mem _ _)) h.speed h.hy hn
  have h₁ : f.Has u.P (speed₀ u) a := f.raw (b := 0) (by rw [map_zero,zero_div,sub_zero]; exact ha)
  have h₂ : f.Has (u.Y/u.k) t b := f.raw (b := 0) (by rw [map_zero,zero_div,sub_zero]; exact hb)
  have h₃ : f.Has u.x (-Complex.I*u.n) 0 := by
    apply f.raw (b := 0)
    simp only [map_zero,zero_div,sub_zero]
    have hi : w.small (u.k⁻¹/f.e) := by
      right
      rw [w.law.div (inv_ne_zero u.nk) f.nz,w.law.inv u.nk]
      exact sub_pos.mpr ho
    convert hi.mul h.tilt_reg using 1
    rw [Curve.tilt,map_mul,map_neg]
    have hk := u.nk
    field_simp
    ring
  obtain ⟨rfl,rfl⟩ := (show Variation.Perturb t f a b from ⟨h,h₃,h₁,h₂⟩).vanish
  exact zero_ne_one (he.elim id id)

theorem second_tilt : u.k*tiltDiff u t ∈ w.reg := by
  apply w.no_resonance (s := -2/3) (a := u.k*tiltDiff u t)
    (b := u.P+(u.P+u.x-c Complex.I*c u.n)) (by norm_num)
    (mul_mem u.state.1 (sub_mem u.tilt_E (C_mem _ _)))
  · have hv := h.speed.add h.rate
    have he : speed₀ u+EndPlace.rate u (-4/3) = EndPlace.rate u (-2/3) := by
      rw [speed₀,EndPlace.rate,EndPlace.rate]
      push_cast
      ring
    rw [he] at hv
    exact hv
  have hy := w.reg.mul_mem (w.const (2*u.n)) h.below.2
  have hh := w.reg.mul_mem (w.const (-Complex.I*t*(3/2))) (w.reg.add_mem h.below.1 h.tilt_reg)
  have hg := w.reg.mul_mem (w.const (u.n^2)) (w.inv_K h.hk).regular
  convert w.reg.sub_mem (w.reg.add_mem hy hh) hg using 1
  rw [tiltDiff,derivative_mul,map_sub,derivative_C,u.tilt_D,
    show derivative ℂ u.k = u.P*u.k by rw [Curve.P,div_mul_cancel₀ _ u.nk]]
  have h₀ := u.nk
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  simp only [Curve.tilt,K,speed₀,map_mul,map_neg,map_div₀,map_ofNat,map_pow]
  field_simp
  linear_combination 4*c u.n*c t*u.k^3*ci_sq

theorem tilt_variation (f : Fraction w) : f.Has u.x (-Complex.I*u.n) 0 := by
  apply f.raw (b := -Complex.I*t*(3/2))
  rw [map_zero,sub_zero]
  convert f.short.mul h.second_tilt using 1
  rw [tiltDiff,Curve.tilt,map_mul,map_neg,neg_mul (c Complex.I),sub_neg_eq_add]
  have hn := u.nk
  field_simp

theorem above {p y : ℂ}
    (hp : Jet w u.P (speed₀ u) p) (hy : Jet w (u.Y/u.k) t y) :
    ((u.P-c (speed₀ u))*u.k-c p)*u.k ∈ w.reg ∧
    ((u.Y/u.k-c t)*u.k-c y)*u.k ∈ w.reg := by
  let a : Residual w := ⟨u.P,speed₀ u,p,P_mem u,hp⟩
  let b : Residual w := ⟨u.Y/u.k,t,y,div_mem u.state.2.2.2.2.2 u.state.1,hy⟩
  have hd : a.done ∧ b.done ∧ a.done := by
    by_contra hn
    obtain ⟨f,p₁,y₁,p₂,_,hp₁,hy₁,hp₂,he⟩ := a.first b a h.hk hn
    obtain ⟨h₁,h₂⟩ := (show Variation.Perturb t f p₁ y₁ from
      ⟨h,h.tilt_variation f,hp₁,hy₁⟩).vanish
    have h₃ := (show Variation.Perturb t f p₂ y₁ from
      ⟨h,h.tilt_variation f,hp₂,hy₁⟩).vanish.1
    simp [h₁,h₂,h₃] at he
  have hi (r : Residual w) (hr : r.done) : ((r.x-c r.a)*u.k-c r.b)*u.k ∈ w.reg := by
    unfold Residual.done at hr
    convert hr using 1
    rw [Residual.err]
    have hn := u.nk
    field_simp
  exact ⟨hi a hd.1,hi b hd.2.1⟩

end Base

end

end QS.ClockCurve.Curve.SpinJet
