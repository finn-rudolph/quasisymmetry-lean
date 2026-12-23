module

public import QS.Lib.ClockZeroPlaceWeights
public import QS.Lib.ClockPhaseSlots
public import QS.Lib.ClockCurveExclusionFourth
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! Common jet slots. The two functions whose derivatives occur in
a signed chart can have different orders. The derivative cost is
measured with the ordinary parameter, including ramified places. -/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace PressurePlace.Face Cert RowLift

noncomputable section

def vals (y : ℕ → ℂ) (X P Q μ a b : ℂ) (i : ℕ) : ℂ :=
  if i < 2 then 1 else if i = 4 then X else if i < 5 then y i else
  if i < 12 then rise μ a P (i-5) else if i < 19 then rise μ b Q (i-12) else y i

variable {u : Curve} {v : Place} {z : ℕ → Ser} {y : ℕ → ℂ}
  {x p q : Ser} {X P Q D : Vec} {μ a b j : ℂ} {l : Scales}

structure Frame (u : Curve) (v : Place) (z : ℕ → Ser) (y : ℕ → ℂ)
    (x p q : Ser) : Prop where
  k : z 0 = u.k
  ki : z 1 = u.k⁻¹
  fixed : ∀ i, i = 2 ∨ i = 3 ∨ 19 ≤ i → At v (z i) (y i)
  tilt : z 4 = x
  ep : p ∈ u.E
  eq : q ∈ u.E
  pf : ∀ i, i ≤ 6 → z (5+i) = (derivative ℂ)^[i] p
  qf : ∀ i, i ≤ 6 → z (12+i) = (derivative ℂ)^[i] q

/-- Order of a normalization relative to the derivative scale. -/
def Rate (w : UnitPlace.Chart u v) (l : Scales) (a : Vec) (μ b : ℂ) : Prop :=
  (l.order v a : ℂ) * μ = b * (w.θ : ℂ)

theorem rise_jet (μ d A : ℂ) (i : ℕ) : rise μ (d*μ) A i = jet μ d A i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [jet,rise,ih]; ring

theorem iter_scaled (w : UnitPlace.Chart u v) (hs : At v (l.atW D/w.t) μ)
    (hp : At v (p*l.atW P) a) (he : p ∈ u.E) (hr : Rate w l P μ b) (i : ℕ) :
    At v ((derivative ℂ)^[i] p * l.atW (P+i • D)) (rise μ b a i) := by
  let d : ℂ := l.order v P / w.θ
  have hn : (w.θ:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr w.pos.ne'
  have hb : b = d * μ := by
    unfold Rate at hr
    unfold d; rw [div_mul_eq_mul_div,hr,mul_div_cancel_right₀ _ hn]
  rw [hb,rise_jet,l.plus,l.nsmul]
  exact w.jets he hp hs (fun _ => by rw [l.ord]; exact (div_mul_cancel₀ _ hn).symm)
    (l.nonzero P) (l.nonzero D) _

theorem Frame.slots (f : Frame u v z y x p q) (w : UnitPlace.Chart u v)
    (hk : l.k = u.k) (hs : At v (l.atW D/w.t) μ)
    (hp : Rate w l P μ a) (hq : Rate w l Q μ b)
    {X₀ P₀ Q₀ : ℂ} (hx : At v (x*l.atW X) X₀)
    (hp₀ : At v (p*l.atW P) P₀) (hq₀ : At v (q*l.atW Q) Q₀) :
    Slots l v (weights X P Q D) z (vals y X₀ P₀ Q₀ μ a b) := by
  intro i
  by_cases h : i < 5
  · interval_cases i
    · simpa [weights,Scales.atW,vals,f.k,hk,u.nk] using At.one v
    · simpa [weights,Scales.atW,vals,f.ki,hk,u.nk] using At.one v
    · simpa [weights,vals,l.z] using f.fixed 2 (by simp)
    · simpa [weights,vals,l.z] using f.fixed 3 (by simp)
    simpa [weights,vals,f.tilt] using hx
  by_cases h' : i < 12
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    simp only [weights,vals,f.pf i (by omega),ite_eq_left (show 5+i < 19 by omega),
      ite_eq_right (show 5+i ≠ 0 by omega),ite_eq_right (show 5+i ≠ 1 by omega),
      ite_eq_right (show ¬ 5+i < 2 by omega),ite_eq_right (show 5+i ≠ 4 by omega),
      ite_eq_right h,ite_eq_left h',Nat.add_sub_cancel_left]
    exact iter_scaled w hs hp₀ f.ep hp i
  by_cases h'' : i < 19
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    simp only [weights,vals,f.qf i (by omega),ite_eq_left h'',
      ite_eq_right (show 12+i ≠ 0 by omega),ite_eq_right (show 12+i ≠ 1 by omega),
      ite_eq_right (show ¬ 12+i < 2 by omega),ite_eq_right (show 12+i ≠ 4 by omega),
      ite_eq_right h,ite_eq_right h',Nat.add_sub_cancel_left]
    exact iter_scaled w hs hq₀ f.eq hq i
  simpa only [vals,ite_eq_right h,ite_eq_right h',ite_eq_right h'',l.z,mul_one,
    ite_eq_right (show ¬ i < 2 by omega),ite_eq_right (show i ≠ 4 by omega)] using
    f.fixed i (by omega)

theorem center (w : UnitPlace.Chart u v) : PhaseTest.At u v w.ζ :=
  ⟨At.ne w.close u.nz w.hz,w.close⟩

def signProfile (u : Curve) (y : ℕ → ℂ) (j : ℂ) (i : ℕ) : ℂ :=
  if i = 19 then j else if 19 ≤ i ∧ i < 25 then 0 else PhaseTest.profile u y i

theorem signed_frame (w : UnitPlace.Chart u v) (j : ℂ) :
    ∃ y, Frame u v (PhaseTest.data u j) (signProfile u y j) u.x u.p (PhaseTest.q u j) := by
  obtain ⟨y,hy⟩ := PhaseTest.profile_limits (center w) j
  refine ⟨y,rfl,jet_k_inv u.hr u.hs,?_,rfl,u.state.2.2.2.2.1,
    sub_mem u.state.2.2.2.2.1 (mul_mem (memC u _) u.state.2.2.2.2.2),?_,?_⟩
  · rintro i (rfl|rfl|hi)
    · rw [PhaseTest.data,ite_eq_left (by decide : 2 < 12),jet_n]
      exact At.fixed _ _
    · change At v (Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) u.s) _
      rw [ActiveClock.taylor_const]
      exact At.fixed _ _
    by_cases hi' : i < 25
    · interval_cases i
      · exact At.fixed _ _
      all_goals exact At.zero.mpr (Or.inl rfl)
    rw [signProfile,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact hy _ (by omega)
  · intro i hi
    rw [PhaseTest.data,ite_eq_left (by omega),jet_p _ _ _ hi,← Tilt.taylor_iter]
    rfl
  intro i hi
  rw [PhaseTest.data,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem raw_frame (w : UnitPlace.Chart u v) :
    ∃ y, Frame u v (jetVars u.d u.s) y u.x u.p u.Y ∧ y 2 = u.n ∧ y 3 = u.n⁻¹ := by
  obtain ⟨y,hy⟩ := PhaseTest.profile_limits (center w) 0
  let z := fun i => if 19 ≤ i ∧ i < 25 then y (i+20) else if i < 39 then PhaseTest.profile u y i else 0
  refine ⟨z,⟨rfl,jet_k_inv u.hr u.hs,?_,rfl,u.state.2.2.2.2.1,u.state.2.2.2.2.2,?_,?_⟩,
    rfl,Complex.ofReal_inv _⟩
  · rintro i (rfl|rfl|hi)
    · rw [jet_n]; exact At.fixed _ _
    · change At v (Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) u.s) _
      rw [ActiveClock.taylor_const]
      exact At.fixed _ _
    by_cases hi' : i < 25
    · have h := hy (i+20) (by omega)
      simp only [PhaseTest.data,PhaseTest.profile,ite_eq_right (show ¬ i+20 < 12 by omega),
        ite_eq_right (show ¬ i+20 < 19 by omega),ite_eq_right (show i+20 ≠ 19 by omega),
        ite_eq_right (show ¬ i+20 < 25 by omega),ite_eq_right (show ¬ i+20 < 39 by omega),
        ite_eq_left (show i+20 < 45 by omega),Nat.add_sub_cancel] at h
      simpa only [z,ite_eq_left (And.intro hi hi')] using h
    by_cases hl : i < 39
    · rw [show z i = PhaseTest.profile u y i by simp [z,hi',hl],PhaseTest.constants u y i (by omega) hl]
      exact At.fixed _ _
    rw [show z i = 0 by simp [z,hi',hl]]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 39 ≤ i by omega)
    rw [Nat.add_comm]
    have hz : jetVars u.d u.s (n+39) = c 0 := by
      simp [jetVars,PressureRowModel.vars,ActiveClock.taylor_const]
    rw [hz]; exact At.fixed v 0
  · intro i hi; rw [jet_p _ _ i hi,← Tilt.taylor_iter]; rfl
  intro i hi; rw [jet_Y _ _ i hi,← Tilt.taylor_iter]; rfl

end

end QS.ClockCurve.Curve.ZeroPlace
