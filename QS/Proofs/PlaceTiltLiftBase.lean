module

public import QS.Proofs.PlaceSpinLiftInput
public import QS.Lib.ParticularPlaceLinearProfile
public import QS.Lib.ParticularPlaceLinearLimit
import Mathlib.Tactic.IntervalCases
import QS.Lib.CertSum
import QS.Lib.RowLiftSound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Common inputs for linear poles with bounded or divergent spin. The coordinate is z = 1/k.
All rows use the same extended profile vector, including the four
extra slots in the exact residual of `PlaceProjection`. The leading part of M
vanishes identically once its profile coefficient is zero. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def fullN : CPoly := rowN ++ negP Lift.remainder

theorem n_bound : Spec.goodRow (weight 1 1 1) 7 fullN = true := by decide +kernel
theorem m_bound : Spec.goodRow (weight 1 1 1) 4 leanM = true := by decide +kernel

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A Z : ℂ}

structure Base (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ)
    (A Z : ℂ) : Prop where
  place : IsPlace v
  pole : 1 < v k
  motion : Motion h (e 2) x p Y
  inv : e 2 * e 3 = 1
  slot : e 34 = e 32 * (e 3)^2
  q : eval (jet h x p Y e) rowQ = 0
  C : eval (jet h x p Y e) rowC = 0
  m : eval (jet h x p Y e) leanM = 0
  n : eval (jet h x p Y e) fullN = 0
  na : A ≠ 0
  tilt : HasLimit v (k⁻¹*x) A
  speed : HasLimit v (k⁻¹*(p-x)) A
  spin : HasLimit v (k⁻¹*Y) Z
  D : 2 - 4*e 25 + 2*e 27 - e 37 = 8 + 20*(4*A^2 + Z^2)
  chief : chiefParam.val e = 0
  M : eval (amplitudes e 1 A (2*A) Z A A) lineM = 0

theorem Base.nz (l : Base h v x p Y e A Z) : k⁻¹ ≠ 0 := inv_ne_zero l.motion.nk

theorem Base.sz (l : Base h v x p Y e A Z) : v k⁻¹ < 1 := limit_zero.mp (limit_inv_pole l.pole)

private theorem ext_aux {E : Type*} [CommRing E] {b e : ℕ → E} {P : CPoly}
    (hb : ∀ i, i < 39 → b i = e i) (hp : P.all (fun a => decide (a.2 < 256^39)) = true) :
    eval b P = eval e P := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [eval_cons,eval_cons,ih hp.2,RowLift.mono_eq_prod_lt _ hp.1,RowLift.mono_eq_prod_lt _ hp.1]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hb i (Finset.mem_range.mp hi)]

private theorem ext_eval {b e : ℕ → ℂ} {P : CPoly}
    (hb : ∀ i, i < 39 → b i = e i) (hp : P.all (fun a => decide (a.2 < 256^39)) = true) :
    eval (jet h x p Y b) P = eval (jet h x p Y e) P := by
  refine ext_aux (fun i hi => ?_) hp
  by_cases hu : i < 25
  · interval_cases i <;> first | rfl | exact congrArg (algebraMap ℂ F) (hb _ hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hu)
  rw [Nat.add_comm] at hi ⊢
  exact congrArg (algebraMap ℂ F) (hb _ hi)

private theorem leading (l : Local h v x p Y e) (ha : A ≠ 0)
    (hx : HasLimit v (k⁻¹*x) A) (hl : HasLimit v (k⁻¹*(p-x)) A)
    (hy : HasLimit v (k⁻¹*Y) Z) :
    2 - 4*e 25 + 2*e 27 - e 37 = 8 + 20*(4*A^2 + Z^2) ∧ chiefParam.val e = 0 ∧
    eval (jet h x p Y e) leanM = 0 ∧ eval (amplitudes e 1 A (2*A) Z A A) lineM = 0 := by
  have hp := hl.add hx
  rw [← mul_add,sub_add_cancel,← two_mul] at hp
  have hc := line_chart (h := h) l.place l.pole hx hp hy (by rwa [l.motion.log_k]) e
  have hq := hc.vanish line_q l.q
  have eq := checked_ok line_Q_test (args e 1 Complex.I A 0 Z) (by simp [args]) l.inv Complex.I_sq
  have em : (fun i => (lineVal i).val (args e 1 Complex.I A 0 Z)) =
      amplitudes e 1 A (2*A) Z A A := line_match rfl rfl
  rw [em,hq,val] at eq
  have hf := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num [val,args,power,ha])
  refine ⟨?_,?_⟩
  · norm_num only [lineQ,lineG,sideD,highParam,val,val_power,args] at hf
    linear_combination hf
  have hm := hc.vanish line_m l.m
  rw [line_chief] at hm
  let y := amplitudes e 1 A (2*A) Z A A
  have hn := right_ne_zero_of_mul_eq_one l.inv
  have he := check_ok side_chief y
  change eval y sideChief = _ at he
  rw [show eval y sideChief = 0 from hm,chiefTerm,val] at he
  have hp' := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [y,val,amplitudes,power])
  rw [val] at hp'
  have hi : chiefParam.val e = (0 : ℂ) :=
    (mul_eq_zero.mp hp').resolve_left (by norm_num [y,val,amplitudes,power,hn,ha])
  have hg := congrArg (algebraMap ℂ F) hi
  have h0 : chiefParam.val (jet h x p Y e) = 0 := by
    simp only [chiefParam,val,map_add,map_mul,map_zero,map_intCast] at hg ⊢
    exact hg
  have hm' := side_rest _ h0 (by rw [← clean_eval]; exact l.m)
  exact ⟨hi,hm',hc.vanish line_l hm'⟩

theorem base_of_orbit {d : PressureData} {U : Set ℝ} {s : ℝ} (a : Orbit d U s)
    {v : Valuation (d.germField s) ℤᵐ⁰} (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (ha : A ≠ 0) (hx : HasLimit v ((d.coord s 0)⁻¹ * d.germX s) A)
    (hl : HasLimit v ((d.coord s 0)⁻¹ * (d.coord s 2 - d.germX s)) A)
    (hy : HasLimit v ((d.coord s 0)⁻¹ * d.coord s 3) Z) :
    Base a.curve v (d.germX s) (d.coord s 2) (d.coord s 3) (Lift.coefficients d s) A Z := by
  have l := inputs a hv hk
  have hE (i : ℕ) (hi : i < 39) : constants d s i = Lift.coefficients d s i := by
    unfold Lift.coefficients Lift.args
    rw [ite_eq_right (by omega)]
    rfl
  have ex {P : CPoly} (hp : P.all (fun t => decide (t.2 < 256^39)) = true) :=
    ext_eval (h := a.curve) (x := d.germX s) (p := d.coord s 2) (Y := d.coord s 3) hE hp
  have hN := Lift.n_jet a.reg a.mem a.part a.rows.1 (fun t ht => (a.rows.2 t ht).2.1) a.curve
  rw [ex (P := rowN) (by decide +kernel)] at hN
  have ll : Local a.curve v (d.germX s) (d.coord s 2) (d.coord s 3) (Lift.coefficients d s) :=
    ⟨hv,hk,a.motion,l.inv,l.slot,(ex (by decide +kernel)).symm.trans l.q,
      (ex (by decide +kernel)).symm.trans l.C,(ex (by decide +kernel)).symm.trans l.m,
      _,hN,fun _ _ => rfl⟩
  obtain ⟨hd,hc,hm,hM⟩ := leading ll ha hx hl hy
  refine ⟨hv,hk,ll.motion,ll.inv,ll.slot,ll.q,ll.C,hm,?_,ha,hx,hl,hy,hd,hc,hM⟩
  rw [fullN,eval_append,eval_negP,hN,add_neg_cancel]

end
end QS.PressurePlace.LiftJet.Line
