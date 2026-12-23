module

public import QS.Lib.ClockZeroPlaceSigned
public import QS.Lib.ClockZeroPlaceSlowCode
public import QS.Lib.ClockZeroPlaceSpeed
import QS.Lib.CertSum
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact transfer from the P4 equations to the three slow rows. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Code.Slow

open LaurentSeries TaylorField ActiveClock UnitPlace PressurePlace PressurePlace.Face Cert RowLift

noncomputable section

def Z (u : Curve) (j : ℂ) := PhaseTest.q u j/u.K

def data (u : Curve) (j : ℂ) (i : ℕ) :=
  if i = 4 then u.shift j else if i < 5 then PhaseTest.data u j i else
  if i < 12 then (derivative ℂ)^[i-5] u.P else
  if i < 19 then (derivative ℂ)^[i-12] (Z u j) else PhaseTest.data u j i

variable {u : Curve} {v : Place} {j : ℂ} {y : ℕ → ℂ}

theorem frame (h : Frame u v (PhaseTest.data u j) y u.x u.p (PhaseTest.q u j)) :
    Frame u v (data u j) y (u.shift j) u.P (Z u j) := by
  refine ⟨h.k,h.ki,?_,rfl,mem_P u,_root_.div_mem h.eq (mem_K u),?_,?_⟩
  · rintro i (rfl|rfl|hi)
    · exact h.fixed _ (Or.inl rfl)
    · exact h.fixed _ (Or.inr (Or.inl rfl))
    rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact h.fixed _ (by omega)
  · intro i hi
    rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  intro i hi
  rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel_left]

namespace Input

open Packed PhaseSlow

variable {p : Packed} {a : Ser}

theorem coords_ok (u : Curve) (hj : j^2 = -1) :
    ∀ b ∈ coords, Gives (env u j) b.2 (laurentD.intDeriv (env u j b.1)) := by
  intro b hb
  simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h : derivative ℂ u.k = u.k * u.P := (mul_div_cancel₀ _ u.nk).symm
    change Gives _ _ (derivative ℂ u.k)
    rw [h]
    exact (var _ 0).mul (var _ 46)
  · have h : env u j 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
    change Gives _ _ (derivative ℂ (env u j 1))
    rw [h,laurentD.inv,show -derivative ℂ u.k*u.k⁻¹^2 = -(env u j 1*u.P) by
      rw [h,Curve.P]; field_simp [u.nk]]
    exact ((var _ 1).mul (var _ 46)).neg
  · exact PhaseSlow.rate_eval u hj
  all_goals exact var _ _

theorem step_ok (hj : j^2 = -1) (h : Gives (env u j) p a) (l : ℕ) :
    Gives (env u j) (step^[l] p) ((derivative ℂ)^[l] a) := by
  have hf : ∀ i ∈ [2,3,39], laurentD.intDeriv (env u j i) = 0 := by
    intro i hi
    rw [env,ite_eq_left (by simp at hi; omega)]
    exact Tilt.fixed_ok _ _ _ hi
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    intro ho
    have h₀ : (step^[l] p).ok = true := by
      simp only [step,diff,Bool.and_eq_true] at ho
      exact ho.1.1.1
    rw [← ih h₀]
    exact diff_val _ laurentD.intDeriv (coords_ok _ hj) hf ho

theorem subs_ok (u : Curve) (hj : j^2 = -1) :
    ∀ b ∈ subs, Gives (env u j) b.2 (env u j b.1) := by
  have hp := transfer (Tilt.p_val u j) (by decide +kernel)
  have hy : Gives (env u j) spin u.Y := by
    have he : c j * (u.K*(PhaseTest.q u j/u.K)+ -u.p) = u.Y := by
      have hh : c j^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
      rw [mul_div_cancel₀ _ u.nK,PhaseTest.q]
      linear_combination -u.Y*hh
    rw [← he]
    exact (j_eval u j).mul (((var _ 0).square.mul (z_eval u j)).add hp.neg)
  intro b hb
  simp only [subs,List.mem_append,List.mem_singleton,List.mem_map,List.mem_range] at hb
  rcases hb with (rfl|⟨i,hi,rfl⟩)|⟨i,hi,rfl⟩
  · exact transfer (Tilt.x_val u j) (by decide +kernel)
  · change Gives (env u j) (step^[i] Tilt.p₀) (env u j (5+i))
    rw [env,ite_eq_left (by omega),Tilt.env,ite_eq_left (by omega),
      jet_p _ _ _ (by omega),← Tilt.taylor_iter]
    exact step_ok hj hp i
  change Gives (env u j) (step^[i] spin) (env u j (12+i))
  rw [env,ite_eq_left (by omega),Tilt.env,ite_eq_left (by omega),
    jet_Y _ _ _ (by omega),← Tilt.taylor_iter]
  exact step_ok hj hy i

private theorem retained (i : ℕ) (hi : i ∈ positions) :
    i < 4 ∨ 19 ≤ i ∧ i ≤ 40 ∨ 46 ≤ i ∧ i < 58 := by
  rcases List.mem_append.mp hi with h|h
  · rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hk
    omega
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hk
  omega

/-- The two successive blocks of six jets become the derivatives of
P and Z. Among the profile variables only the modes change position. -/
theorem encode_ok (u : Curve) (j : ℂ) (i : ℕ) (hi : i ∈ positions) :
    (encode i).val (data u j) = env u j i := by
  rcases retained i hi with h|⟨hl,hu⟩|⟨hl,hu⟩
  · rw [encode,ite_eq_left (by omega),Formula.val,data,ite_eq_right (by omega),
      ite_eq_left (by omega),PhaseTest.data,ite_eq_left (by omega),
      env,ite_eq_left (by omega),Tilt.env,ite_eq_left (by omega)]
  · by_cases hm : i < 39
    · rw [env,ite_eq_left (by omega),Tilt.env,ite_eq_left hm,encode,ite_eq_right (by omega)]
      by_cases ho : i < 25
      · rw [ite_eq_left ho,Formula.val,data,ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega),ite_eq_right (by omega),PhaseTest.data,
          ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
          Nat.add_sub_cancel]
      rw [ite_eq_right ho,ite_eq_left hm,Formula.val,data,ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        PhaseTest.data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right ho,ite_eq_left hm]
    rcases (show i = 39 ∨ i = 40 by omega) with rfl|rfl
    · rfl
    -- Slot 40 is the zeroth jet of the shift. Reduce the indices explicitly
    -- so the kernel need not unfold the shift in the Laurent field.
    simp -implicitDefEqProofs [encode,Formula.val,data,env,Tilt.env]
  rw [encode,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]
  by_cases hp : i < 52
  · rw [ite_eq_left hp,Formula.val,data,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),env,ite_eq_left hp,Tilt.env,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),Nat.sub_sub]
  rw [ite_eq_right hp,Formula.val,data,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega),env,ite_eq_right hp,Nat.sub_sub,Z]

theorem row_zero (hh : valid p = true) (hj : j^2 = -1) (he : Gives (env u j) p 0) :
    eval (data u j) (row p) = 0 := by
  simp only [valid,Bool.and_eq_true] at hh
  have hk : data u j 0 * data u j 1 = 1 := by
    change u.k * jetVars u.d u.s 1 = _
    rw [jet_k_inv u.hr u.hs]
    exact mul_inv_cancel₀ u.nk
  have hn : data u j 2 * data u j 3 = 1 := by
    change jetVars u.d u.s 2 * jetVars u.d u.s 3 = _
    rw [jet_n,jet_n_inv]
    exact mul_inv_cancel₀ u.cn
  have hj' : data u j 19 ^ 2 = -1 := by
    change c j ^ 2 = _
    rw [← map_pow,hj,map_neg,map_one]
  rw [row,reduce_ser _ hk hn hj',Formula.eval_poly _ hh.2,move,val_substitute _ _ hh.1.2]
  refine (eval_match ?_).trans ((substs_val p (subs_ok u hj) hh.1.1.1).trans
    (he (substs_ok hh.1.1.1)))
  intro i hi
  exact encode_ok u j i (suppOk_spec hh.1.1.2 i hi)

theorem raw_zero (u : Curve) (j : ℂ) {l : CPoly}
    (h : eval (jetVars u.d u.s) l = 0) (hs : suppOk (List.range 39) 39 (orAll l) = true) :
    Gives (env u j) (Packed.raw l) 0 := by
  intro _
  refine (eval_match ?_).trans h
  intro i hi
  have hh := List.mem_range.mp (suppOk_spec hs i hi)
  rw [env,ite_eq_left (by omega),Tilt.env,ite_eq_left hh]

theorem pilots (u : Curve) (j : ℂ) :
    Gives (env u j) Q₂ 0 ∧ Gives (env u j) R 0 ∧ Gives (env u j) E 0 := by
  have h := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  have hm := jet_model u.hr u.hs u.rows
  have h₁ := eval_jet_Q2_1 _ _ hm.rates_ok hm.consts_ok
  have h₂ := eval_jet_Q2_2 _ _ hm.rates_ok hm.consts_ok
  rw [h.q2,map_zero] at h₁
  rw [h.q2,map_zero,map_zero] at h₂
  have hQ := raw_zero u j h.q2 (by decide +kernel)
  have hC := raw_zero u j h.c32 (by decide +kernel)
  have hQ₁ := raw_zero u j h₁ (by decide +kernel)
  have hQ₂ := raw_zero u j h₂ (by decide +kernel)
  have hE := raw_zero u j h.q3 (by decide +kernel)
  have hm' : Gives (env u j) Tilt.mult (Packed.val (env u j) Tilt.mult) := fun _ => rfl
  have ht : Gives (env u j) coef (Packed.val (env u j) coef) := fun _ => rfl
  refine ⟨hQ,?_,?_⟩
  · have hr := (hC.add (hm'.mul hQ).neg).add
      ((Packed.num _ (-16)).mul ((var _ 39).mul hQ₁))
    simp only [mul_zero,neg_zero,zero_add] at hr
    exact hr
  have hr := hE.add ((var _ 1).square.mul (((Packed.num _ 20).mul hQ₂).add
    (((Packed.num _ (-56)).mul ((var _ 40).mul hQ₁)).add (ht.mul hQ).neg)))
  simp only [mul_zero,neg_zero,zero_add] at hr
  exact hr

end Input

theorem rows (u : Curve) (hj : j^2 = -1) (ch : Checks) :
    eval (data u j) first = 0 ∧ eval (data u j) second = 0 ∧ eval (data u j) third = 0 := by
  obtain ⟨hq,hr,he⟩ := Input.pilots u j
  exact ⟨Input.row_zero ch.q hj hq,Input.row_zero ch.r hj hr,Input.row_zero ch.e hj he⟩

theorem cut_eq (hB : u.B = 0) (hI : u.d.profiles.I₂ = 0) {p : CPoly}
    (he : eval (data u j) p = 0) : eval (data u j) (cut p) = 0 := by
  have h26 : data u j 26 = 0 := by
    change Pressure.taylorAt (fun _ => u.d.profiles.b 1 1) u.s = _
    rw [ActiveClock.taylor_const,show (u.d.profiles.b 1 1:ℂ) = 0 from hB,map_zero]
  have h35 : data u j 35 = 0 := by
    change Pressure.taylorAt (fun _ => u.d.profiles.I₂) u.s = _
    rw [ActiveClock.taylor_const,hI,Complex.ofReal_zero,map_zero]
  rwa [eval_cut h26 h35]

end

end QS.ClockCurve.Curve.ZeroPlace.Code.Slow
