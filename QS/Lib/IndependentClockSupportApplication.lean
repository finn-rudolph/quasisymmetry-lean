module

public import QS.Lib.IndependentClockSupportBorder
import Mathlib.Tactic.Ring

/-! The five comparisons for `IndependentClockExclusion`. After `expansion h.place`, set
`g : Support.Given c ep := ⟨hp,h.speeds,h.rank⟩`. The same c supplies all five comparisons.
See `Given.jets`, `Given.below`, `Given.column`, `Given.tilt_one` and `Given.row_one`. The
latter uses the actual face (free tilt), the two terms read by `Given.first_border` and
`Given.second_border`, and the filters below.

Proof map in dependency order (module names after IndependentClockSupport).

* Series, Window and Loss give the two-index product and oscillator bounds.
* Core, Inputs and Rows read the unforced equations at X = 1.
* Variation, Linear, Minors and Rank give the indicial test.
* Motion, Pivot and Point apply it to the chart with all logs.
* Negative is the first induction. Ground and Flat finish order zero.
* Positive, Unit and Sharp treat the gap, the tilt and resonant rates.
* Coefficient, Direct and Border locate the explicit sources. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry)
open Site Site.Fibre Site.Fibre.Watch PressurePlace PressurePlace.Face Cert RowLift
open Harmonic (inputs first second third part row)

noncomputable section

variable {q : CPoly} {d l : ℤ} {e i : ℕ}

theorem direct_at (d : ℤ) (he : 0 < e) (j : ℕ) (q : CPoly) :
    direct d e (j*e) q = q.filter fun v =>
      decide ((Harmonic.loss d v.2).toNat = j ∧ debt v.2+1 = j) := by
  apply List.filter_congr
  intro v _
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,mul_comm e,mul_left_inj' he.ne']
  omega

theorem direct_free (h : Harmonic.Support d l q) (he : 0 < e) :
    direct d e e q = q.filter (fun v =>
      decide (first v.2 = 0 ∧ second v.2 = 0 ∧ third v.2 = 0 ∧ Harmonic.loss d v.2 = 1)) := by
  have hh := direct_at d he 1 q
  rw [one_mul] at hh
  rw [hh]
  apply List.filter_congr
  intro v hv
  have hz := h v hv
  unfold Harmonic.shape at hz
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  simp only [debt,decide_eq_true_eq]
  omega

theorem direct_first (h : Harmonic.Support d l q) (he : 0 < e) :
    direct d e (2*e) q = part first d 2 q := by
  rw [direct_at d he]
  apply List.filter_congr
  intro v hv
  have hz := h v hv
  unfold Harmonic.shape at hz
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  simp only [debt,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem direct_second (h : Harmonic.Support d l q) (he : 0 < e) :
    direct d e (3*e) q = part second d 3 q := by
  rw [direct_at d he]
  apply List.filter_congr
  intro v hv
  have hz := h v hv
  unfold Harmonic.shape at hz
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  simp only [debt,Bool.and_eq_true,decide_eq_true_eq]
  omega

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a}

/-- The cubic profile combination in M drops out of its variation.
Keep its value here for consumers of the fourth equation. -/
theorem Given.mRem (g : Given c ep) :
    let R := incl a ep.speed
    let G := (incl a ep.spin)^2
    (-12)*cubicProfile a + R^2*(192*G^2+123*G+12) +
      R*(-90*G^2-151*G-16)+14*G^2+44*G+6 = 0 := by
  let := p.char
  have hz := p.entries _ _ g.place.2.2.1 g.place.2.2.2
  have hq := Station.read hz p.K_ne p.J_sq Station.q_check f.q
  have hm := Station.read hz p.K_ne p.J_sq Station.m_check f.m
  rw [Station.qForm,Formula.val,Formula.val] at hq
  have he := (mul_eq_zero.mp hq).resolve_left (by norm_num)
  rw [Station.mForm,Formula.val,Formula.val,Formula.val,he,mul_zero,zero_add,Formula.val] at hm
  have hh := congrArg a.j ((mul_eq_zero.mp hm).resolve_left (by norm_num))
  simp only [Station.mRem,Station.q₀,Station.g,Station.R,Station.T,Edge.prod,Edge.sum,
    Formula.val,val_power,Watch.env,map_add,map_mul,map_pow,map_intCast,map_zero] at hh
  dsimp only [cubicProfile,incl,RingHom.comp_apply]
  simp only [map_add,map_mul]
  push_cast at hh
  linear_combination hh

/-- Single application of the common expansion with the support
hypotheses bundled, retaining the very same fibre and watch. -/
theorem charts (place : ∃ (f : u.Fibre) (p : f.Watch), p.Realizes ep)
    (sp : Speed ep.speed (ep.spin^2)) (rank : LowRank ep.speed (ep.spin^2)) :
    ∃ (f : u.Fibre) (p : f.Watch), p.Realizes ep ∧
      ∃ (M : Type) (_ : Field M) (_ : CharZero M) (a : p.Pair M) (c : Chart a), Given c ep := by
  obtain ⟨f,p,hp,M,mf,mc,a,⟨c⟩⟩ := expansion place
  exact ⟨f,p,hp,M,mf,mc,a,c,hp,sp,rank⟩

end
end QS.ClockExclusion.Support
