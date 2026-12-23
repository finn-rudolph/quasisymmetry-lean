module

public import QS.Lib.IndependentClockExclusionRapid
public import QS.Lib.IndependentClockExclusionSmoothRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! In the normalized Riccati equation the first unbounded
derivative only occurs through X. -/

public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Parameter TaylorField Site TrivSqZeroExt

variable {u : Site} {w : Rapid u} {n : ℕ} {s : ℚ} {a b g : Ser}

theorem κ_ne (w : Rapid u) : w.κ ≠ 0 := by
  intro hk
  have hh := w.root
  rw [hk] at hh
  norm_num at hh

theorem riccati (w : Rapid u) :
    w.δ w.X+w.V*w.X = w.X*w.X + (u.lower+2*u.W)*w.z^2 := by
  unfold X V δ
  rw [derivative_mul,w.dz,u.dtilt]
  ring

theorem Trial.source (h : w.Trial n s a b g) :
    u.Probe n s ((u.lower+2*u.W)*w.z^2) 0 := by
  have hf (r : ℂ) := Probe.fixed h.upper (u.clock_smooth (C_mem _ r) (n+1))
  have hv : u.Smooth n (u.P*w.z) := h.speed.smooth
  have h₀ := (hf (u.N^2)).lower hv h.upper (j := 2) (by decide)
  have h₁ := (hf (-(u.N^2)*w.κ⁻¹^4)).lower hv h.upper (j := 6) (by decide)
  have h₂ := ((hf (2*u.N*w.κ⁻¹^2)).mul h.spin h.upper).lower hv h.upper (j := 3) (by decide)
  have hh := (h₀.add h₁).add h₂
  rw [zero_add,zero_add] at hh
  convert hh using 1
  unfold Site.lower Site.W U
  simp only [map_mul,map_pow,map_neg,map_inv₀,map_ofNat,show HahnSeries.C u.N = u.n from rfl,← w.k]
  field_simp [u.kn,w.nz]
  ring

theorem Trial.variation (h : w.Trial n s a b g) :
    Higher u.o (((1-rate n s:ℚ):Ser)*a) s := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hl := (h.tilt.deriv w.toParameter h.speed.smooth h.upper w.Xm).add
    (h.speed.mul h.tilt h.upper)
  have hr := (h.tilt.mul h.tilt h.upper).add h.source
  have he := hr.app.sub u.ho hl.app
  rw [w.riccati,sub_sub_sub_cancel_left] at he
  convert he using 1
  change ((1-rate n s:ℚ):Ser)*a = -(rate n s:Ser)*a+(1*a+b*0)-(0*a+a*0+0)
  push_cast
  ring

end QS.ClockExclusion.Rapid
