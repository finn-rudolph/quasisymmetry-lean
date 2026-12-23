module

public import QS.Proofs.AlgFastConicScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Realize the corrected polar orbit on the actual Laurent series.
Use the Riccati equation for the Taylor derivative model, and the three
identities of `ParticularAlgebraicity` for its rows. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ActiveClock ActiveClock.Polar ParticularAlg ParticularAlg.Fast.Branch Pressure
  TaylorField LaurentSeries Cert RowLift

private theorem phase {K : Type*} [Field K] [CharZero K] {y : ℕ → K}
    {δ : Derivation ℤ K K} {a w : K} (h : RowLift.Model y δ)
    (hq : eval y jet_Q2_0 = 0) (hc : eval y Symbols.angularRow = 0)
    (hm : eval y Rows.Mrow = 0) (hg : y 5 ^ 2 + y 12 ^ 2 ≠ 0)
    (hp : δ (y 5) = a * y 5 - w * y 12) (hy : δ (y 12) = a * y 12 + w * y 5) :
    Orbit20 (phasePoint y δ a w) δ := by
  refine ⟨phase_model h a w,
    (phase_eval y δ a w (p := jet_Q2_0) (by decide +kernel)).trans hq,
    (phase_eval y δ a w (p := Symbols.angularRow) (by decide +kernel)).trans hc,
    (phase_eval y δ a w (p := Rows.Mrow) (by decide +kernel)).trans hm,
    hp, hy, ?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp only [phasePoint]; ring
  · simp only [phasePoint]; ring
  · simp only [phasePoint]
    have hG : δ (y 5 ^ 2 + y 12 ^ 2) = 2 * a * (y 5 ^ 2 + y 12 ^ 2) := by
      rw [map_add, pow_two, pow_two, Derivation.leibniz, Derivation.leibniz, hp, hy]
      simp only [smul_eq_mul]
      ring
    rw [Derivation.leibniz_inv, Derivation.leibniz, hG]
    simp only [show δ 24 = 0 by simpa using δ.map_natCast 24, smul_eq_mul, mul_zero, add_zero]
    field_simp
  · simp only [phasePoint]
    field_simp

variable {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s)

def state := phasePoint (jetVars (Rows.auxData d) s) laurentD.intDeriv (polar h).α (polar h).β

theorem state_norm : state h 5^2 + state h 12^2 = (polar h).G := (polar h).norm.symm

include h in
private theorem match_row {p : CPoly}
    (hu : suppOk Symbols.slots 39 (orAll p) = true)
    (he : eval (lift d s) p = 0) : eval (jetVars (Rows.auxData d) s) p = 0 := by
  rw [← he]
  exact eval_match (fun i hi =>
    (lift_spec h.regular h.center h.particular _ (suppOk_spec hu i hi)).symm)

theorem orbit : Orbit20 (state h) laurentD.intDeriv := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hr : TaylorRowsThrough (Rows.auxData d) s 0 := by
    refine ⟨?_,fun m h₁ h₂ => by omega⟩
    have he : (fun l => 2 * d.τ l + d.kSq l * deriv d.σ l +
        d.profiles.n * ((d.kSq l)⁻¹ + d.kSq l * (1 + d.σ l ^ 2)) - 2 * d.profiles.I₂)
        =ᶠ[nhds s] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (h.regular.isOpen.mem_nhds h.center)
        fun l hl => sub_eq_zero.mpr (h.rows.1 l hl)
    exact (ParticularAlg.taylor_congr he).trans (by simp [ParticularAlg.taylor_const])
  obtain ⟨hq,hc⟩ := lift_rows h.regular h.center h.particular h.rows
  exact phase (jet_model (Rows.auxRegular h.regular) h.center hr)
    (match_row h Symbols.radial_slots hq) (match_row h Symbols.angular_slots hc)
    (match_row h Rows.M_slots (m_row h)) ((polar h).norm ▸ (polar h).hg)
    (polar h).components.1 (polar h).components.2

end

/-! All zero-weight input slots except the norm guard belong to
the curvature field. The five added slots are constants. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock ActiveClock.Polar Pressure

def slow := [0,1,2,3,19,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38]

variable {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s)

private theorem plain {i : ℕ} (hi : i ∈ slow) : state h i = lift d s i := by
  have hh : ∀ i ∈ slow, i ∈ Symbols.slots ∧ i < 40 := by decide
  obtain ⟨hl,hu⟩ := hh _ hi
  rw [lift_spec h.regular h.center h.particular _ hl]
  unfold state phasePoint
  split <;> first | rfl | omega

theorem slow_base {i : ℕ} (hi : i ∈ slow) : state h i ∈ base (polar h).k := by
  rw [plain h hi]
  have hk : (polar h).k ∈ base (polar h).k :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  have hc := (base (polar h).k).algebraMap_mem
  simp only [slow,List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hk
  · exact inv_mem hk
  · exact hc (d.profiles.n : ℂ)
  all_goals exact hc (constants d s _)

theorem extra_zero (j : ℕ) (hj : j ∈ extra) : laurentD.intDeriv (state h j) = 0 := by
  have he : ∀ j ∈ extra, j ∈ slow := by decide
  rw [plain h (he _ hj)]
  simp only [extra,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [lift,Tilt.initial,Tilt.input]
    rw [algebraMap_C]
    exact TaylorField.derivative_C _

end

end QS.Conic20
