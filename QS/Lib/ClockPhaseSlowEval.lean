module

public import QS.Lib.ClockPhaseSlowChecks
public import QS.Lib.ClockPhaseShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Extend Tilt's environment by Z and its derivatives in slots 52 through 57.
The rate formula follows from shifted Riccati before taking residues. -/

@[expose] public section

namespace QS.ClockCurve.PhaseSlow

open Pressure ActiveClock Packed Cert RowLift LaurentSeries TaylorField MomentField
open Curve Curve.PhaseTest Curve.Ramification

noncomputable section

variable {u : Curve} {j : ℂ} {a : Ser} {p : Packed}

def env (u : Curve) (j : ℂ) (i : ℕ) :=
  if i < 52 then Tilt.env u j i else (derivative ℂ)^[i-52] (q u j/u.K)

theorem base_eval (u : Curve) (hj : j^2 = -1) :
    Gives (Tilt.env u j) baseQ 0 ∧ Gives (Tilt.env u j) baseR 0 := by
  obtain ⟨hq,hd,hc⟩ := Tilt.pilots u j
  have hm : Gives (Tilt.env u j) Tilt.mult (val (Tilt.env u j) Tilt.mult) := fun _ => rfl
  have h := (hc.add (hm.mul hq).neg).add
    ((num _ (-16)).mul ((var _ 39).mul hd))
  simp only [mul_zero,neg_zero,zero_add] at h
  exact ⟨hq.rewriteAll (Tilt.rules_ok _ hj),h.rewriteAll (Tilt.rules_ok _ hj)⟩

theorem transfer (h : Gives (Tilt.env u j) p a)
    (hs : suppOk (List.range 52) 52 (orAll p.terms) = true) :
    Gives (env u j) p a := by
  intro ho
  refine (eval_match ?_).trans (h ho)
  intro i hi
  rw [env,ite_eq_left (List.mem_range.mp (suppOk_spec hs i hi))]

theorem n_eval (u : Curve) (j : ℂ) : Gives (env u j) (v 2) (c u.n) := by
  rw [← show env u j 2 = c u.n from taylor_const _ _]
  exact var _ _

theorem s_eval (u : Curve) (j : ℂ) : Gives (env u j) Tilt.S (u.shift j) :=
  var (env u j) 40

theorem z_eval (u : Curve) (j : ℂ) : Gives (env u j) Z (q u j/u.K) :=
  var (env u j) 52

theorem j_eval (u : Curve) (j : ℂ) : Gives (env u j) Tilt.J (c j) :=
  var (env u j) 39

theorem rate_eval (u : Curve) (hj : j^2 = -1) :
    Gives (env u j) rate (derivative ℂ (u.shift j)) := by
  have he : derivative ℂ (u.shift j) =
      u.shift j^2+c u.n^2+↑(2:ℤ)*(c j*(c u.n*(q u j/u.K))) := by
    rw [u.shifted_rate hj,Int.cast_ofNat,mul_assoc (2:Ser),mul_assoc (2:Ser),mul_assoc (c j)]
    rfl
  rw [he]
  exact ((s_eval u j).square.add (n_eval u j).square).add
    ((num _ 2).mul ((j_eval u j).mul ((n_eval u j).mul (z_eval u j))))

theorem step_eval (hj : j^2 = -1) (h : Gives (env u j) p a) :
    Gives (env u j) (step p) (derivative ℂ a) := by
  have hc : ∀ b ∈ coords, Gives (env u j) b.2 (laurentD.intDeriv (env u j b.1)) := by
    intro b hb
    simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rate_eval u hj
    all_goals exact var _ _
  have hf : ∀ i ∈ [2,39], laurentD.intDeriv (env u j i) = 0 := by
    intro i hi
    change derivative ℂ _ = _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · rw [show env u j 2 = c u.n from taylor_const _ _,derivative_C]
    exact derivative_C _
  intro ho
  have ho' : p.ok = true := by
    simp only [step,diff,Bool.and_eq_true] at ho
    exact ho.1.1.1
  rw [← h ho']
  exact diff_val _ laurentD.intDeriv hc hf ho

theorem replace_eval (u : Curve) (hj : j^2 = -1) :
    ∀ b ∈ replace, Gives (env u j) b.2 (env u j b.1) := by
  have he (i : ℕ) : Gives (env u j) (step^[i] rate) ((derivative ℂ)^[i+1] (u.shift j)) := by
    induction i with
    | zero => exact rate_eval u hj
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact step_eval hj ih
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  have hn := List.mem_range.mp hi
  change Gives (env u j) (step^[i] rate) (env u j (41+i))
  rw [env,ite_eq_left (by omega),Tilt.env,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),show 41+i-40=i+1 by omega]
  exact he i

theorem clean_eval (u : Curve) (hj : j^2 = -1) :
    ∀ r ∈ Tilt.clean, Rule.Holds r (env u j) := by
  have hJ : Tilt.rj.Holds (env u j) := by
    apply Tilt.binary _ (const (-1)) 39 39
    change Gives (env u j) _ (c j*c j)
    rw [← pow_two,← map_pow,hj,map_neg,map_one]
    simpa using num (env u j) (-1)
  have hK : Tilt.rk.Holds (env u j) := by
    have h₁ : env u j 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
    apply Tilt.binary _ (const 1) 0 1
    rw [show env u j 0 = u.k from rfl,h₁,mul_inv_cancel₀ u.nk]
    simpa using num (env u j) 1
  have hN : Tilt.rn.Holds (env u j) := by
    have h₂ : env u j 2 = c u.n := taylor_const _ _
    have h₃ : env u j 3 = (c u.n)⁻¹ := jet_n_inv u.d u.s
    apply Tilt.binary _ (const 1) 2 3
    rw [h₂,h₃,mul_inv_cancel₀ u.cn]
    simpa using num (env u j) 1
  simp [Tilt.clean,hJ,hK,hN]

theorem reduce_eval (hj : j^2 = -1) (h : Gives (env u j) p a) :
    Gives (env u j) (reduce p) a := by
  apply Gives.rewriteAll _ (clean_eval u hj)
  intro ho
  exact (substs_val p (replace_eval u hj) ho).trans (h (substs_ok ho))

end
end QS.ClockCurve.PhaseSlow
