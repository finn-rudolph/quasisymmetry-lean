module

public import QS.Lib.IndependentClockExclusionJetFaces
public import QS.Lib.IndependentClockExclusionJetStep
import QS.Lib.ActiveClockFieldQuadratic
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring

/-! Specialize all non-oscillatory jet slots. -/

@[expose] public section

namespace QS.ClockExclusion.Frame

open ActiveClock LaurentSeries TaylorField MomentField Edge Parameter Site

noncomputable section

variable {u : Site} {i : LinearSpin} (t : Frame u i)

structure Trial (s : ℚ) (a b g : Ser) : Prop where
  step : t.toParameter.Step s
  tilt : t.toParameter.Var s (u.x*t.z) 1 a
  speed : t.toParameter.Var s (u.P*t.z) 1 b
  spin : t.toParameter.Var s (u.Y*t.z) t.S g
  am : a ∈ u.E
  bm : b ∈ u.E
  gm : g ∈ u.E

def tab (s : ℚ) (a b g : Ser) (n : ℕ) : DualNumber Ser :=
  if n = 0 then ⟨c t.κ,0⟩
  else if n = 1 then ⟨c t.κ⁻¹,0⟩
  else if n = 4 then ⟨1,a⟩
  else if 5 ≤ n ∧ n < 12 then jetData s 2 b (a+b) (n-5)
  else if 12 ≤ n ∧ n < 19 then jetData s t.S b g (n-12)
  else ⟨u.jets n,0⟩

variable {t} {s : ℚ} {a b g : Ser}

theorem Trial.p (h : t.Trial s a b g) : t.toParameter.Var s (u.p*t.z) 2 (a+b) := by
  convert h.tilt.add h.speed using 1
  · unfold Site.P; ring
  norm_num

theorem Trial.table (h : t.Trial s a b g) : t.toParameter.All s (t.tab s a b g) := by
  intro n hn
  by_cases he : n = 0
  · subst n
    rw [show point.w 0 = 1 by decide,zpow_one,show u.jets 0 = u.k from rfl,t.k]
    exact (Var.const _ _ _).symbol
  by_cases hi : n = 1
  · subst n
    rw [show point.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,← mul_inv, t.k,← map_inv₀]
    exact (Var.const _ _ _).symbol
  by_cases hx : n = 4
  · subst n
    rw [show point.w 4 = 1 by decide,zpow_one]
    exact h.tilt.symbol_at (by rw [map_one]; rfl) rfl
  by_cases hp : 5 ≤ n ∧ n < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp.1
    have hw : point.w (5+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | (simp; omega)
    rw [hw,zpow_natCast,Site.jets,jet_p _ _ j (by omega),iter]
    simp only [tab,he,hi,hx,hp,Nat.add_sub_cancel_left]
    exact Parameter.jets h.step h.speed h.p u.pm h.bm (add_mem h.am h.bm) j
  by_cases ht : 12 ≤ n ∧ n < 19
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht.1
    have hw : point.w (12+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | simp
    rw [hw,zpow_natCast,Site.jets,jet_Y _ _ j (by omega),iter]
    simp only [tab,he,hi,hx,hp,ht,ite_false,Nat.add_sub_cancel_left]
    exact Parameter.jets h.step h.speed h.spin u.ym h.bm h.gm j
  have hz : point.w n = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
    split_ifs <;> omega
  rw [hz,zpow_zero,mul_one]
  simp only [tab,he,hi,hx,hp,ht,ite_false]
  have hv : u.jets n ∈ (⊥ : IntermediateField ℂ Ser) := jet_const _ _ _ _ (by omega)
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp hv
  rw [ActiveClock.algebraMap_C] at hr
  rw [← hr]
  exact (Var.const _ _ r).symbol

end
end QS.ClockExclusion.Frame
