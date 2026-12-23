module

public import QS.Lib.ClockOrdinaryPoleDivergentJets
public import QS.Lib.ClockOrdinaryPoleVariation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Supply the actual place coefficients, including the first two oscillators, to the four-row test. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Eliminate
open Slice.Lift (asPacked embed)
open Pressure

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {r s : ℂ}

def coordinates (w : Approx h r r s 6) (i : ℕ) : ℂ :=
  if i = 2 then u.n else if i = 3 then u.n⁻¹ else if i = 4 then u.Δ else
  if i = 5 then u.W else if i = 6 then (u.n⁻¹)^4 else
  if i = 7 then (w.modes 20).coeff 0 / u.n^3 else
  if i < 25 then (w.modes i).coeff 0 else
  if i < 39 then (PressureRowModel.vars u.d i u.s : ℂ) else
  if i = 39 then r else if i = 40 then s else
  if i < 59 then
    let j := (i-41)/3+1
    if (i-41)%3 = 0 then w.x.coeff j else if (i-41)%3 = 1 then w.p.coeff j else w.y.coeff j
  else (w.modes (19+(i-59)%6)).coeff ((i-59)/6+1)

theorem integer (w : Approx h r r s 6) : whole.Data (.int h 6) (coordinates w) := by
  refine ⟨Int.cast_one,⟨w.x,w.hx,?_⟩,⟨w.p,w.hp,?_⟩,⟨w.y,w.hy,?_⟩,rfl,rfl,?_⟩
  · intro j hj
    interval_cases j
    · exact w.x₀
    all_goals rfl
  · intro j hj
    interval_cases j
    · exact w.p₀
    all_goals rfl
  · intro j hj
    interval_cases j
    · exact w.y₀
    all_goals rfl
  intro i hi hj
  change (Probe.int h 6).Has (coordinates w) _ (tail i)
  by_cases ht : i < 25
  · refine ⟨_,w.hm i hi ht,?_⟩
    intro j hj'
    interval_cases i <;> interval_cases j <;> rfl
  have he : jetVars u.d u.s i = c (PressureRowModel.vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  rw [he,tail,ite_eq_right ht]
  apply Probe.cn
  rw [Form.val,coordinates,ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 3),
    ite_eq_right (by omega : i ≠ 4),ite_eq_right (by omega : i ≠ 5),
    ite_eq_right (by omega : i ≠ 6),ite_eq_right (by omega : i ≠ 7),ite_eq_right ht,ite_eq_left hj]

theorem root_of {z : ℕ → ℂ} {f : Form} (hh : f.val z = 0) : Root z (asPacked f) := by
  intro ho
  exact (embed z f ho).trans hh

theorem scalar_val (z : ℕ → ℂ) (a : ℤ) (s : Seq) (j : ℕ) :
    (Seq.mul (Seq.cn (.num a)) s j).val z = (Form.times (.num a) (s j)).val z := by
  rw [Seq.mul, Seq.sum_val, Finset.sum_eq_single 0]
  · simp [Seq.cn, Form.val]
  · intro i _ hi
    simp [Seq.cn, hi, Form.val]
  · simp

theorem collect_row (z : ℕ → ℂ) (d j : ℕ) (p : CPoly) :
    Packed.Gives z (Packed.collect (p.map (contribution d j)))
      ((row true d whole.slot p j).val z) := by
  intro ho
  refine (Packed.collect_val (x := z) (ps := p.map (contribution d j)) ho).trans ?_
  change (p.map (contribution d j)).all Packed.ok = true at ho
  induction p with
  | nil => simp [row, Seq.cn, Form.val]
  | cons a p ih =>
    obtain ⟨ha,hp⟩ := Bool.and_eq_true_iff.mp ho
    rw [List.map_cons, List.map_cons, List.sum_cons, ih hp, row, Seq.add, Form.val]
    congr 1
    unfold contribution
    rw [embed _ _ ha]
    simp only [Seq.shift]
    split_ifs <;> first | rfl | exact (scalar_val _ _ _ _).symm

theorem row_root (w : Approx h r r s 6) {p : CPoly} {d : ℕ} (hg : p.all (guard d) = true)
    (he : Cert.eval (jetVars u.d u.s) p = 0) (j : ℕ) (hj : j ≤ 6) :
    Root (coordinates w) (packedRow d p j) := by
  have hh := (integer w).input.eval hg
  rw [he,zero_div] at hh
  have hr : Root (coordinates w) (Packed.collect (p.map (contribution d j))) :=
    fun ho => (collect_row _ d j p ho).trans (hh.zero j hj)
  exact hr.add hr

theorem ric_root (w : Approx h r r s 6) (j : ℕ) (hj : j ≤ 6) :
    Root (coordinates w) (asPacked (ric j)) := by
  let t := Probe.int h 6
  let z := coordinates w
  have hh := integer w
  have hs := t.cn z (a := u.n^2) (b := Form.sq (.v 2)) (by
    change u.n*u.n = u.n^2
    exact (pow_two _).symm)
  have ht := t.cn z (a := -u.n^2) (b := .times (.num (-1)) (Form.sq (.v 2))) (by
    change ((-1:ℤ):ℂ)*(u.n*u.n) = -u.n^2
    rw [Int.cast_neg,Int.cast_one,neg_one_mul,pow_two])
  have hm := t.cn z (a := 2*u.n) (b := .times (.num 2) (.v 2)) (by
    change ((2:ℤ):ℂ)*u.n = 2*u.n
    norm_num)
  have hl := hh.V.mul (hh.X.add (hh.X.diff (div_mem u.state.2.2.2.1 u.state.1) hh.a))
  have he := (hh.X.mul hh.X).add ((hs.shift 2).add ((ht.shift 6).add ((hm.mul hh.U).shift 3)))
  have hr := hl.add ((t.num z (-1)).mul he)
  have hn := u.nk
  have hd := nP u
  have ee : u.P/u.k * (u.x/u.k + derivative ℂ (u.x/u.k) / u.P) +
      ((-1:ℤ):Ser) * (u.x/u.k*(u.x/u.k) +
        (q u^2*c (u.n^2) + (q u^6*c (-u.n^2) + q u^3*(c (2*u.n)*(u.Y/u.k))))) = 0 := by
    rw [div_eq_mul_inv u.x,derivative_mul,derivative_inv hn,k_D,u.Dx,q,K,
      map_mul,map_ofNat,map_neg,map_pow,Int.cast_neg,Int.cast_one]
    field_simp
    ring
  rw [ee] at hr
  exact root_of (hr.zero j hj)

theorem osc_root (w : Approx h r r s 6) (i k : ℕ) (m : ℤ)
    (hi : 19 ≤ i) (hi' : i < 25) (hk : 19 ≤ k) (hk' : k < 25)
    (hd : derivative ℂ (jetVars u.d u.s i) = -c ((m:ℂ)*u.n)*jetVars u.d u.s k)
    (j : ℕ) (hj : j ≤ 6) :
    Root (coordinates w) (asPacked (osc i k m j)) := by
  have hh := integer w
  have ha := hh.tail i hi (by omega)
  have hb := hh.tail k hk (by omega)
  change (Probe.int h 6).Has _ _ (tail i) at ha
  change (Probe.int h 6).Has _ _ (tail k) at hb
  rw [tail,ite_eq_left hi'] at ha
  rw [tail,ite_eq_left hk'] at hb
  have he : jetVars u.d u.s i ∈ u.E := by
    rw [pick_eq u i hi hi']
    exact vec_mem u _
  have hn := (Probe.int h 6).cn (coordinates w) (a := (m:ℂ)*u.n)
    (b := .times (.num m) (.v 2)) rfl
  have ht := (hh.V.mul (ha.diff he hh.a)).add ((hn.mul hb).shift 1)
  have hz : u.P/u.k * (derivative ℂ (jetVars u.d u.s i) / u.P) +
      q u^1*(c ((m:ℂ)*u.n)*jetVars u.d u.s k) = 0 := by
    have hr := nP u
    rw [hd,pow_one,q]
    field_simp
    ring
  rw [hz] at ht
  exact root_of (ht.zero j hj)

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
