module

public import QS.Lib.IndependentClockExclusionJetRegular
public import QS.Lib.IndependentClockExclusionSecondFace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Use M at weight two, after all more singular oscillatory terms have dropped out. -/

public section

namespace QS.ClockExclusion.Frame

open ActiveClock MomentField Site Parameter Edge PressurePlace.Face Cert

variable {u : Site} {i : LinearSpin} (t : Frame u i)

theorem mid_regular (h : u.Line i) (ha : ¬u.present 1 1) (hi : i.stable) :
    t.toParameter.Reg 2 (24*(u.n⁻¹*(u.x*(u.p*u.b 2 2)))*t.z^4) := by
  have h₁ := t.regular_pure hi (d := 4) (at_point tail_m)
  have h₂ := t.row_bound rest_m
  have h₃ : Higher u.o (eval u.jets (rest mid (modeRow tailM))*t.z^4) 2 :=
    Higher.of_ge (u.ho.ge_mul h₂ (u.ho.ge_pow t.ge_z 4)) (by norm_num)
  have hh : eval u.jets (pureRow tailM)+eval u.jets (modeRow tailM) = 0 :=
    (split_eval pureTerm tailM u.jets).trans (tail_zero h.toGrowing le_rfl)
  have he := split_eval mid (modeRow tailM) u.jets
  rw [mid_val ha,eq_neg_of_add_eq_zero_right hh] at he
  rw [eq_sub_of_add_eq he,sub_mul]
  have h₀ := Parameter.scalar t.toParameter 2 0
  rw [map_zero] at h₀
  convert (h₀.sub h₁).sub (Parameter.small h₃) using 1
  ring

theorem second (t : Frame u i) (h : u.Line i) (ha : ¬u.present 1 1) (hi : i.stable) :
    ∃ d, Higher u.o (u.test d 0 0 0 4) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht := t.zero_trial hi
  have hb : u.b 2 2 ∈ u.F := u.extra 22 (by decide)
  have hn : 24*u.n⁻¹*u.b 2 2 ∈ u.F :=
    mul_mem (mul_mem (ofNat_mem _ 24) (inv_mem u.nm)) hb
  have hx := ht.tilt.mul ht.p ht.step
  have he := raise hx.base (u.bounded hn)
  rw [map_mul,map_one,map_ofNat] at he
  have hh : Higher u.o (((u.x*t.z)*(u.p*t.z)-1*2)*(24*u.n⁻¹*u.b 2 2)*t.z^2) 2 :=
    (he.mul_ge u.ho (u.ho.ge_pow t.ge_z 2)).mono (by norm_num)
  have hr : t.toParameter.Reg 2 ((48*u.n⁻¹*u.b 2 2)*t.z^2) := by
    convert (t.mid_regular h ha hi).sub (Parameter.small hh) using 1
    ring
  obtain ⟨d,hd⟩ := hr.coeff₂ (u.bounded (mul_mem (mul_mem (ofNat_mem _ 48) (inv_mem u.nm)) hb))
  refine ⟨-(d*(u.N/12)),?_⟩
  convert raise hd (u.bounded (C_mem _ (u.N/12))) using 1
  simp only [Site.test,linear,map_mul,map_neg,map_div₀,map_ofNat,map_zero,zero_mul,
    show c u.N = u.n from rfl]
  field_simp [u.nz]
  ring

end QS.ClockExclusion.Frame
