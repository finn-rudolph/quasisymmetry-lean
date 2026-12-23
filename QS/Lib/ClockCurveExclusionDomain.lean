module

public import QS.Lib.ClockCurveExclusionModes
public import QS.Lib.ClockCurveExclusionPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Order estimates on the algebraic closure of the phase inside the ambient field. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField Pressure ActiveClock IntermediateField MomentField

noncomputable section

variable (u : Curve)

def E : IntermediateField ℂ Ser := (algebraicClosure (adjoin ℂ {u.z}) Ser).restrictScalars ℂ

theorem mem_E {a : Ser} : a ∈ u.E ↔ IsAlgebraic (adjoin ℂ {u.z}) a :=
  mem_algebraicClosure_iff

theorem E_closed : ∀ a ∈ u.E, derivative ℂ a ∈ u.E := by
  apply laurentD.closure_mem
  refine laurentD.adjoin_mem (S := {u.z}) le_rfl (D_C_mem _) ?_
  rintro _ rfl
  rw [u.Dz]
  exact mul_mem (C_mem _ _) (mem_adjoin_simple_self _ _)

theorem state : u.k ∈ u.E ∧ taylorAt u.d.σ u.s ∈ u.E ∧ taylorAt u.d.τ u.s ∈ u.E ∧
    u.x ∈ u.E ∧ u.p ∈ u.E ∧ u.Y ∈ u.E := by
  obtain ⟨hk, hs, ht, hx, hp, hy, _⟩ := u.finite.2 0
  simp only [series_zero] at hk hs ht hx hp hy
  exact ⟨u.mem_E.mpr (u.algebraic hk), u.mem_E.mpr (u.algebraic hs),
    u.mem_E.mpr (u.algebraic ht), u.mem_E.mpr (u.algebraic hx),
    u.mem_E.mpr (u.algebraic hp), u.mem_E.mpr (u.algebraic hy)⟩

theorem modes {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.cosMode j m ∈ u.E ∧ u.sinMode j m ∈ u.E :=
  ⟨u.mem_E.mpr (algebraic_of_mem (u.pair_mem hj hm).1),
    u.mem_E.mpr (algebraic_of_mem (u.pair_mem hj hm).2)⟩

/-- The phase has a pole. The order has arbitrary positive scale. -/
structure EndPlace (u : Curve) extends Place where
  pole : o u.z < 0

theorem infinity : Nonempty (EndPlace u) := by
  obtain ⟨v,hv⟩ := u.phase.pole
  exact ⟨⟨v,hv⟩⟩

namespace EndPlace

variable {u} (v : EndPlace u) {a b : Ser} {t : ℚ}

theorem D_ge (ha : a ∈ u.E) (h : OrdGe v.o a t) : OrdGe v.o (derivative ℂ a) t :=
  v.log_bound u.Dz (mul_ne_zero Complex.I_ne_zero u.nn) u.nz v.pole.ne (u.mem_E.mp ha) h

theorem D_gt (ha : a ∈ u.E) (h : Higher v.o a t) : Higher v.o (derivative ℂ a) t := by
  rcases h with he | he
  · rw [he, map_zero]; exact .zero _ _
  exact Higher.of_ge (v.D_ge ha (OrdGe.of_eq rfl)) he

theorem jet_ge {f : ℝ → ℝ} (ha : taylorAt f u.s ∈ u.E) (h : OrdGe v.o (taylorAt f u.s) t)
    (l : ℕ) : OrdGe v.o (taylorAt (deriv^[l] f) u.s) t := by
  suffices h : taylorAt (deriv^[l] f) u.s ∈ u.E ∧ OrdGe v.o (taylorAt (deriv^[l] f) u.s) t from h.2
  induction l with
  | zero => exact ⟨ha, h⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply', taylor_deriv]
    exact ⟨u.E_closed _ ih.1, v.D_ge ih.1 ih.2⟩

def ring : Subalgebra ℂ Ser where
  carrier := {a | a ∈ u.E ∧ a ∈ v.reg}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  one_mem' := ⟨one_mem _, one_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_mem ha.2 hb.2⟩
  algebraMap_mem' a := ⟨u.E.algebraMap_mem _, by rw [algebraMap_C]; exact v.const _⟩

theorem stable : ∀ a ∈ v.ring, derivative ℂ a ∈ v.ring :=
  fun a ha => ⟨u.E_closed a ha.1, v.D_ge ha.1 ha.2⟩

theorem ord_c {t : ℂ} (hn : c t ≠ 0) : v.o (c t) = 0 :=
  v.trivial _ ((map_ne_zero c).mp hn)

theorem cancel (hn : a ≠ 0) (h₀ : v.o a = 0) (h : OrdGe v.o (a * b) t) :
    OrdGe v.o b t := by
  by_cases hb : b = 0
  · exact Or.inl hb
  have hh := h.resolve_left (mul_ne_zero hn hb)
  rw [v.law.mul _ _ hn hb, h₀, zero_add] at hh
  exact Or.inr hh

theorem phase_bounds {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    OrdGe v.o (u.cosMode j m) t ↔ OrdGe v.o (u.sinMode j m) t := by
  obtain ⟨ha, hb⟩ := u.modes hj hm
  obtain ⟨da, db⟩ := oscillator_D u.hr u.hs hj hm
  have hn := frequency_ne u.hr hm
  constructor
  · intro h
    have hh := v.D_ge ha h
    rw [cosMode, da] at hh
    exact v.cancel (neg_ne_zero.mpr hn) (by rw [v.law.neg hn, v.ord_c hn]) hh
  · intro h
    have hh := v.D_ge hb h
    rw [sinMode, db] at hh
    exact v.cancel hn (v.ord_c hn) hh

theorem phase_strict {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m)
    (h : Higher v.o (u.sinMode j m) t) : Higher v.o (u.cosMode j m) t := by
  have hh := v.D_gt (u.modes hj hm).2 h
  rw [sinMode, (oscillator_D u.hr u.hs hj hm).2] at hh
  have hn := frequency_ne u.hr hm
  exact Higher.cancel v.law hn (v.ord_c hn) hh

theorem pole_mode {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) (ha : u.present j m)
    (ha' : u.cosMode j m ∈ v.reg) (hb' : u.sinMode j m ∈ v.reg) : False := by
  have hh := v.reg.add_mem ha' (v.reg.mul_mem (v.const Complex.I) hb')
  rw [u.plus hj hm, v.toPlace.mem] at hh
  have hc := (map_ne_zero c).mpr (mul_ne_zero two_ne_zero ((u.amp_ne hj hm).mpr ha))
  have hq := (v.cancel hc (v.ord_c hc) hh).resolve_left (pow_ne_zero m u.nz)
  rw [v.law.pow u.nz] at hq
  exact hq.not_gt (mul_neg_of_pos_of_neg (by exact_mod_cast hm.1 : (0 : ℚ) < m) v.pole)

end EndPlace

end

end QS.ClockCurve.Curve
