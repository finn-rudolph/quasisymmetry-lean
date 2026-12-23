module

public import QS.Lib.IndependentClockExclusionPulse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Soundness of the clock denominator shifts and the last quadratic
reduction. Both operations apply to the whole residual. -/

public section

namespace QS.ClockExclusion.Series.Pulse

open ActiveClock Cert PressurePlace PressurePlace.Face Packed RowLiftAlt

variable {K : Type*} [Field K] {y : ℕ → K}

theorem shifts_val (h : Kinematics y) (p : Packed) :
    Gives y (shifts p) (y 0^8*y 2^8*val y p) := by
  intro he
  have hb : lauBound 0 2 8 8 (orAll p.terms) = true := (Bool.and_eq_true_iff.mp he).2
  exact eval_lauSort y (by decide : 0 ≠ 1) (by decide : 2 ≠ 3)
    (by decide : 2 ≠ 0) (by decide : 2 ≠ 1) h.k h.n _ (lauBound_spec hb)

theorem tiltTerm_val (hs : 2*y 39^2+y 2^2 = 0) (a : ℤ) (m : ℕ) :
    Gives y (tiltTerm (a,m)) ((a:K)*mono y m) := by
  let j := digit m 2 / 2
  have hm := (mono_sub_units y (j := 2) (2*j) m (by unfold j;omega)).1
  have hr : y 2^2 = -2*y 39^2 := by linear_combination hs
  rw [pow_mul,hr] at hm
  have hq : Gives y (raw [(a,m-2*j*256^2)]) ((a:K)*mono y (m-2*j*256^2)) :=
    fun _ => by rw [val,raw,eval_cons,eval_nil,add_zero]
  rw [hm,← mul_assoc]
  apply hq.mul
  have hf := pack_val (y := y) (power (Edge.prod [.c (-2),power Cubic.A 2]) j)
  simpa only [Cubic.A,val_power,Edge.prod,Formula.val,Int.cast_neg,Int.cast_ofNat] using hf

theorem restore (y : ℕ → K) (p : Packed) (b : Bool) : val y ⟨p.terms,b⟩ = val y p := rfl

theorem eval_terms (hs : 2*y 39^2+y 2^2 = 0) (p : Packed) :
    Gives y (collect (p.terms.map tiltTerm)) (val y p) := by
  intro he
  rw [collect_val he,List.map_map]
  unfold val eval
  congr 1
  apply List.map_congr_left
  intro e hm
  exact tiltTerm_val hs e.1 e.2 (List.all_eq_true.mp he _
    (List.mem_map.mpr ⟨e,hm,rfl⟩))

theorem normal_val (h : Kinematics y) (hs : 2*y 39^2+y 2^2 = 0)
    (hc : ∀ c ∈ transported ++ Cubic.lastInputs, Gives y c.2 (y c.1)) (p : Packed) :
    Gives y (normal p) (y 0^8*y 2^8*val y p) := by
  intro he
  let f := p.substs (transported ++ Cubic.lastInputs)
  let u := contract (shifts f)
  have hh : u.ok = true ∧ (collect (u.terms.map tiltTerm)).ok = true :=
    Bool.and_eq_true_iff.mp he
  have h₁ : (shifts f).ok = true := (Bool.and_eq_true_iff.mp hh.1).1
  have h₂ : f.ok = true := (Bool.and_eq_true_iff.mp h₁).1
  have hu : val y u = y 0^8*y 2^8*val y p := by
    rw [contract_val h _ hh.1,shifts_val h _ h₁,substs_val p hc h₂]
  rw [normal,restore,← hu]
  exact eval_terms hs u hh.2

theorem ok_base {p : Packed} (h : (normal p).ok = true) : p.ok = true := by
  unfold normal contract shifts at h
  simp only [Bool.and_eq_true] at h
  exact substs_ok h.1.1.1

end QS.ClockExclusion.Series.Pulse
