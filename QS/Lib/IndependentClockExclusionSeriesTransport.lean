module

public import QS.Lib.IndependentClockExclusionSeriesKinematics
import QS.Lib.ActiveClockFieldModes
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring

/-! The two transported oscillators in the ordinary z-coordinate.
A vanishing pair also satisfies these equations. -/

public section

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site PowerSeries Series Pressure

variable {u : Site} (w : Rapid u)

theorem env3 : w.env 3 = u.constant u.N⁻¹ := by
  rw [w.env_low (by decide)]
  have he : w.input 3 = u.scalar u.N⁻¹ := Subtype.ext (by
    rw [w.input_other (by decide)]
    exact (jet_n_inv _ _).trans (map_inv₀ c u.N).symm)
  rw [he]; rfl

theorem pair_of {m i : ℕ} (hi : i + 1 < 9)
    (ha : diff (w.source i) = -c ((m:ℂ)*u.N)*(w.source (i+1):Ser))
    (hb : diff (w.source (i+1)) = c ((m:ℂ)*u.N)*(w.source i:Ser)) :
    Series.pair w.env m i := by
  have h₁ : u.Δ (w.source i) = -u.scalar ((m:ℂ)*u.N)*w.source (i+1) := Subtype.ext ha
  have h₂ : u.Δ (w.source (i+1)) = u.scalar ((m:ℂ)*u.N)*w.source i := Subtype.ext hb
  have he := congrArg w.series h₁
  have hf := congrArg w.series h₂
  simp only [w.delta,map_mul,map_neg,w.const,map_natCast] at he hf
  intro j _
  simp only [w.stateV,w.state_val hi,w.state_val (show i < 9 by omega),w.env2,
    map_mul,map_natCast]
  constructor
  · congr 1
    simpa only [neg_mul,neg_inj] using he
  congr 1
  rw [← neg_inj]
  simpa only [neg_mul,neg_neg] using hf

theorem transport {m i : ℕ} (hi : 3 ≤ i) (hh : i+1 < 9)
    (hm : m ≤ 4) (hs : TransportPairs.slot m m)
    (ha : u.jets (16+i) = u.a m m) (hb : u.jets (16+(i+1)) = u.b m m) :
    Series.pair w.env m i := by
  have hx (l : ℕ) (hl : 3 ≤ l) : (w.source l:Ser) = u.jets (16+l) := by
    rw [source,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      w.input_other (by omega)]
  obtain ⟨he,hf⟩ := oscillator_D u.data.regular u.data.center hm hs
  apply w.pair_of hh
  · rw [hx _ hi,hx (i+1) (by omega),ha,hb]
    exact he
  rw [hx _ hi,hx (i+1) (by omega),ha,hb]
  exact hf

theorem kinematics : Kinematics w.env := by
  refine ⟨?_,?_,?_,fun _ _ => by rw [w.series_riccati],?_,?_⟩
  · rw [w.env0,w.env1,← map_mul,mul_inv_cancel₀ w.κ_ne,map_one]
  · rw [w.env2,w.env3,← map_mul,mul_inv_cancel₀ u.N_ne,map_one]
  · rw [w.env0,← map_pow,w.root,map_neg,map_ofNat]
  · exact w.transport (by decide) (by decide) (by decide)
      (by unfold TransportPairs.slot; decide) rfl rfl
  exact w.transport (by decide) (by decide) (by decide)
    (by unfold TransportPairs.slot; decide) rfl rfl

end QS.ClockExclusion.Rapid
