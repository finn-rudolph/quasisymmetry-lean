module

public import QS.Lib.IndependentClockExclusionRapid
public import QS.Lib.IndependentClockExclusionSmoothRows
import QS.Lib.ActiveClockFieldQuadratic
import QS.Lib.ActiveClockFieldBounds

/-! The complete input for the two principal variations. -/

@[expose] public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField LaurentSeries TaylorField Site Parameter Edge ParticularAlg

noncomputable section

variable {u : Site} {t : Rapid u} {m : ℕ} {s : ℚ} {a b g : Ser}

def tab (t : Rapid u) (m : ℕ) (s : ℚ) (a b g : Ser) (n : ℕ) : DualNumber Ser :=
  if n = 0 then ⟨c t.κ,0⟩
  else if n = 1 then ⟨c t.κ⁻¹,0⟩
  else if n = 4 then ⟨0,a⟩
  else if 5 ≤ n ∧ n < 12 then jetData (rate m s) 1 b (a+b) (n-5)
  else if 12 ≤ n ∧ n < 19 then jetData (rate m s) 0 b g (n-12)
  else ⟨u.jets n,0⟩

theorem Trial.table (h : t.Trial m s a b g) : Table t.toParameter m s (t.tab m s a b g) := by
  intro n
  by_cases he : n = 0
  · subst n
    rw [show point.w 0 = 1 by decide,zpow_one,show u.jets 0 = u.k from rfl,t.k]
    exact Probe.fixed h.upper (u.clock_smooth (C_mem _ _) _)
  by_cases hi : n = 1
  · subst n
    rw [show point.w 1 = -1 by decide,zpow_neg,zpow_one,u.jet1,← mul_inv, t.k,← map_inv₀]
    exact Probe.fixed h.upper (u.clock_smooth (C_mem _ _) _)
  by_cases hx : n = 4
  · subst n
    rw [show point.w 4 = 1 by decide,zpow_one]
    exact h.tilt
  by_cases hp : 5 ≤ n ∧ n < 12
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp.1
    have hw : point.w (5+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | (simp; omega)
    rw [hw,zpow_natCast,Site.jets,jet_p _ _ j (by omega),iter]
    simp only [tab,he,hi,hx,hp,Nat.add_sub_cancel_left]
    exact h.jets h.p u.pm j
  by_cases ht : 12 ≤ n ∧ n < 19
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht.1
    have hw : point.w (12+j) = ((j+1:ℕ):ℤ) := by
      unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
      split_ifs <;> first | omega | simp
    rw [hw,zpow_natCast,Site.jets,jet_Y _ _ j (by omega),iter]
    simp only [tab,he,hi,hx,hp,ht,ite_false,Nat.add_sub_cancel_left]
    exact h.jets (r := 0) (by rw [map_zero]; exact h.spin) u.ym j
  have hz : point.w n = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin point
    split_ifs <;> omega
  rw [hz,zpow_zero,mul_one]
  simp only [tab,he,hi,hx,hp,ht,ite_false]
  exact Probe.fixed h.upper (u.clock_smooth (u.extra_clock n (by omega)) _)

theorem base (t : Rapid u) (m : ℕ) (s : ℚ) (a b g : Ser) : Fast.Base (t.tab m s a b g) := by
  constructor
  · change (c t.κ)^2 = (-4:Ser)
    rw [← map_pow,t.root,map_neg,map_ofNat]
  all_goals norm_num [tab,jetData,initialJet,TrivSqZeroExt.fst,TrivSqZeroExt.snd,map_add,
    map_natCast,map_one,map_zero,map_mul]
  · exact map_ofNat c 2
  exact map_ofNat c 6

end
end QS.ClockExclusion.Rapid
