module

public import QS.Lib.ClockMixedJetPivot
public import QS.Lib.ClockMixedJetCurrent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Reconstruct one order, using only coefficients of explicit
polynomials. Tilt, phase, then the two by two solve. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

variable {e : Input} {r t : State} {m : ℕ} {I R : ℂ}

def bump (m : ℕ) (p : Polynomial ℂ) (d : ℂ) := p + C d*X^m

theorem bump_same (m : ℕ) (p : Polynomial ℂ) (d : ℂ) : Agree m p (bump m p d) := by
  refine agree_iff.mpr fun i hi => ?_
  rw [bump,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    ite_eq_right hi.ne,mul_zero,add_zero]

theorem bump_coeff (m : ℕ) (p : Polynomial ℂ) (d : ℂ) :
    (bump m p d).coeff m = p.coeff m+d := by
  rw [bump,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    ite_eq_left rfl,mul_one]

def tilt (e : Input) (m : ℕ) (R : ℂ) (t : State) : State :=
  {t with x := bump m t.x (if m = 2 then R-t.x.coeff 2 else
    -(t.ric e).coeff m/((m:ℂ)-2))}

def phase (m : ℕ) (t : State) : State :=
  {t with P := bump m t.P (-t.link.coeff m)}

def complete (m : ℕ) (t : State) (z y : ℂ) : State :=
  {t with P := bump m t.P (m*z), y := bump m t.y y, z := bump m t.z z}

/-- Keep the unit U² in this solve. Before imposing Q₃ = 0, the
order-four equation includes [X]U² times the unused third row.
This fixes the polynomial representative used in the projection. -/
def firstRow (e : Input) (m : ℕ) (I : ℂ) (t : State) :=
  if m = 3 then (t.H e).coeff 3-e.params.next e.a e.b*e.E else
    (t.U^2*t.quad e I).coeff m

def finish (e : Input) (m : ℕ) (I : ℂ) (t : State) : State :=
  let u := firstRow e m I t
  let v := (t.cub e I).coeff m
  complete m t ((pivot e m).dz u v) ((pivot e m).dy u v)

def step (e : Input) (m : ℕ) (R I : ℂ) (t : State) : State :=
  finish e m I (phase m (tilt e m R t))

namespace System

variable (s : System e I r)

include s in
theorem tilt_match (h : Match m r t) (hm : 2 ≤ m) (hu : m ≤ 6) (hr : R = r.x.coeff 2) :
    Moving e m r (tilt e m R t) := by
  have hp : 0 < m := by omega
  refine ⟨⟨h.x.trans (bump_same _ _ _),h.P,h.y,h.z⟩,s.toStart,hp,?_⟩
  simp only [tilt,bump_coeff]
  split
  next h2 => subst m; rw [hr]; ring
  next h2 =>
    have hn : (m:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
    have he := h.ric s.toStart hp
    rw [Polynomial.X_pow_dvd_iff.mp s.ric m (by omega)] at he
    rw [← sub_eq_iff_eq_add',eq_div_iff hn]
    linear_combination -he

include s in
theorem phase_match (h : Moving e m r t) (hu : m ≤ 6) :
    Moving e m r (phase m t) ∧
    diff m r.P (phase m t).P = m*diff m r.z (phase m t).z := by
  refine ⟨⟨⟨h.x,h.P.trans (bump_same _ _ _),h.y,h.z⟩,h.st,h.pos,h.fixed⟩,?_⟩
  have he := h.toMatch.link s.toStart h.pos
  rw [Polynomial.X_pow_dvd_iff.mp s.link m (by omega)] at he
  simp only [phase,diff,bump_coeff]
  linear_combination -he

theorem complete_match (h : Moving e m r t)
    (hp : diff m r.P t.P = m*diff m r.z t.z) {z y : ℂ}
    (hz : diff m r.z t.z = z) (hy : diff m r.y t.y = y) :
    Match (m+1) r (complete m t z y) := by
  refine ⟨h.x.step h.fixed,(h.P.trans (bump_same _ _ _)).step ?_,
    (h.y.trans (bump_same _ _ _)).step ?_,(h.z.trans (bump_same _ _ _)).step ?_⟩
  · rw [bump_coeff,← hz,← hp,diff]; ring
  · rw [bump_coeff,← hy,diff]; ring
  · rw [bump_coeff,← hz,diff]; ring

/-- At the second step I may be replaced by zero. -/
theorem current_ok (st : Start e r) {J : ℂ} (hj : m = 2 ∨ J = I) :
    Agree (m+1) (r.quad e J) (r.quad e I) ∧
    (r.cub e J).coeff m = (r.cub e I).coeff m := by
  rcases hj with rfl|rfl
  · exact ⟨(Current.second st J).1.trans (Current.second st I).1.symm,
      ((Current.second st J).2.1.trans (Current.second st I).2.1.symm).at_lt (by decide)⟩
  exact ⟨Agree.refl _ _,rfl⟩

theorem leading_quad (h : Moving e m r t) {J : ℂ} (hv : Agree (m+1) (r.quad e J) 0) :
    (t.U^2*t.quad e J).coeff m = (t.quad e J).coeff m := by
  have ht := (h.toMatch.quad e J).symm.trans (hv.mono (Nat.le_succ m))
  have hu := State.U_first ((h.z.at_lt h.pos).symm.trans h.st.z.1)
  have hu2 : (t.U^2).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,hu,one_pow]
  rw [mul_comm]
  have ha := ht.lead (t.U^2)
  rw [sub_zero,Polynomial.coeff_zero,sub_zero,hu2,mul_one] at ha
  exact ha

include s in
theorem rows (h : Moving e m r t) (hp : diff m r.P t.P = m*diff m r.z t.z)
    (hu : m ≤ 6) {J : ℂ} (hj : m = 2 ∨ J = I) :
    firstRow e m J t + ((pivot e m).a*diff m r.z t.z + (pivot e m).b*diff m r.y t.y) = 0 ∧
    (t.cub e J).coeff m + ((pivot e m).c*diff m r.z t.z + (pivot e m).d*diff m r.y t.y) = 0 := by
  obtain ⟨hq,hc⟩ := current_ok s.toStart hj
  have hv := hq.trans ((Agree.zero s.quad).mono (by omega))
  rw [Polynomial.X_pow_dvd_iff.mp s.cub m (by omega)] at hc
  constructor
  · by_cases h3 : m = 3
    · subst m
      have hh := h.H_change (by decide)
      rw [diff,s.third] at hh
      simp [firstRow,pivot]
      linear_combination -hh
    · have he := h.quad_change J
      rw [hp,diff,Polynomial.X_pow_dvd_iff.mp hv.dv m (Nat.lt_succ_self m)] at he
      simp only [firstRow,pivot,ite_eq_right h3,leading_quad h hv]
      linear_combination -he
  · have he := h.cub_change J
    rw [hp,diff,hc] at he
    simp only [pivot]
    linear_combination -he

include s in
theorem next (he : Regular e) (h : Match m r t) (hm : 2 ≤ m) (hu : m ≤ 6)
    (hr : R = r.x.coeff 2) {J : ℂ} (hj : m = 2 ∨ J = I) :
    Match (m+1) r (step e m R J t) := by
  obtain ⟨ht,hp⟩ := s.phase_match (s.tilt_match h hm hu hr) hu
  obtain ⟨ha,hb⟩ := s.rows ht hp hu hj
  obtain ⟨hz,hy⟩ := (pivot e m).solve (he.nonzero ht.pos) ha hb
  exact complete_match ht hp hz hy

end System

end
end QS.ClockCurve.Curve.Mixed.Jet
