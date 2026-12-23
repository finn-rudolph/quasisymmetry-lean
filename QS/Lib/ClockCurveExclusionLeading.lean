module

public import QS.Lib.ClockCurveExclusionFacesVal
public import QS.Lib.ClockCurveExclusionWeak
public import QS.Lib.ClockCurveExclusionImpact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Use C₃₂ to improve the second-harmonic estimate before
evaluating the two remaining faces. -/

@[expose] public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure ActiveClock MomentField Cert Ray RowLift

noncomputable section

variable {u : Curve} (v : EndPlace u) {t : ℚ} {s : Bool}

def replaceP (u : Curve) (i : ℕ) := if i = 5 then u.x else masked u.d u.s i

def replaceY (u : Curve) (s : Bool) (i : ℕ) :=
  if i = 12 then value u s else if i = 21 then 0 else replaceP u i

theorem row_higher (hk : 0 < v.o u.k) (ht : t ≤ 0) (hs : s = true ↔ t < 0)
    {y : ℕ → Ser} (h : ∀ i, Initial v.o (masked u.d u.s i) (y i) (wtAt t (v.o u.k) i))
    {n : ℕ} {b : ℤ} {p : CPoly} {f : Form} (hc : Form.check n p f = true)
    (hl : limit b p = true) (he : eval (jetVars u.d u.s) p = 0) :
    Higher v.o (eval y (top s n b p)) (n*t-b*v.o u.k) := by
  obtain ⟨hb,_,h₂₃,h₂₄⟩ := Form.check_sound hc y
  have h0 : eval (masked u.d u.s) p = 0 := by
    refine (eval_match ?_).trans he
    intro i hi
    unfold masked
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact hi h₂₃
    · exact hi h₂₄
  exact (Ray.row v.law (fun a => v.toPlace.mem.mp (intCast_mem v.reg a)) ht hk hs h hb hl).finish
    v.law h0

theorem improve_second (hk : 0 < v.o u.k) (ht : t ≤ 0) (hs : s = true ↔ t < 0)
    (hx : OrdGe v.o u.x (t-2*v.o u.k))
    (hb : ∀ i, OrdGe v.o (masked u.d u.s i) (wtAt t (v.o u.k) i))
    (he : eval (jetVars u.d u.s) jet_C32_0 = 0) :
    Higher v.o (u.sinMode 2 2) (9*t-12*v.o u.k) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hi : ∀ i, Initial v.o (masked u.d u.s i) (replaceP u i) (wtAt t (v.o u.k) i) := by
    intro i
    unfold replaceP
    split
    · subst i
      norm_num [wtAt,wt,cost]
      exact v.initial_p (by linarith) hx
    · exact .refl (hb i)
  obtain ⟨hl,hf⟩ := edge_eval (cEdge_ok s) (show replaceP u 5 = replaceP u 4 from rfl)
  have h₀ := v.row_higher hk ht hs hi Form.check_column hl he
  rw [hf,Form.column_val, Nat.cast_ofNat,Int.cast_ofNat] at h₀
  exact Higher.cancel v.law (by norm_num : (-12 : Ser) ≠ 0)
    (by simpa only [map_neg, map_ofNat] using v.trivial (-12) (by norm_num)) h₀

theorem rays_initial (hk : 0 < v.o u.k) (ht : t ≤ 0) (hs : s = true ↔ t < 0)
    (hx : OrdGe v.o u.x (t-2*v.o u.k))
    (hd : Higher v.o (u.sinMode 2 2) (9*t-12*v.o u.k))
    (hb : ∀ i, OrdGe v.o (masked u.d u.s i) (wtAt t (v.o u.k) i)) :
    ∀ i, Initial v.o (masked u.d u.s i) (replaceY u s i) (wtAt t (v.o u.k) i) := by
  intro i
  unfold replaceY replaceP
  split_ifs with h₁₂ h₂₁ h₅
  · subst i
    norm_num [wtAt,wt,cost]
    exact v.weak_Y hk ht hs hx
  · subst i
    norm_num [wtAt,wt,cost]
    exact .zero (v.phase_strict (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hd)
  · subst i
    norm_num [wtAt,wt,cost]
    exact v.initial_p (by linarith) hx
  · exact .refl (hb i)

end

end QS.ClockCurve.Curve.EndPlace
