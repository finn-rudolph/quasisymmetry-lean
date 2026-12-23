module

public import QS.Lib.IndependentClockExpansionFamily
public import QS.Lib.IndependentClockExpansionGenerators
import Mathlib.Tactic.Ring

/-! The displacement is zero in dimension two. In dimension three we
solve Riccati for it. In both cases the one resulting map intertwines
the derivation on the entire first valuation ring. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch.Pair

open ActiveClock Expansion PowerSeries

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M] [CharZero M]
  (a : p.Pair M)

structure Straight (a : p.Pair M) where
  φ : u.Loc →+* World M
  initial : ∀ x, constantCoeff (φ x) = Polynomial.C (a.ψ (u.red x))
  param : φ (Fibre.param u) = PowerSeries.X^a.e
  tick : φ f.tick = Expansion.embed (HahnSeries.single (a.b:ℤ) 1)
  scalar : ∀ c, φ (baseMap u c) = Expansion.embed (HahnSeries.C (a.j (p.ι c)))
  tilt : u.free → let y := f.dataAt φ
    motion a.e a.b (y 4-y 5) (y 4) = y 4^2-1+(PowerSeries.X^a.e)^4-2*PowerSeries.X^a.e*y 12*y 3

theorem straighten : Nonempty a.Straight := by
  by_cases hf : u.free
  case neg =>
    exact ⟨⟨a.startMap,a.initial_map,a.param_map,a.clock_map,a.scalar_map,
      fun h => (hf h).elim⟩⟩
  obtain ⟨g⟩ := a.family hf
  let y := fun v => f.dataAt (g.φ v)
  let A := fun v => y v 4-y v 5
  let T := fun v => 2*(y v 12*y v 3)
  have hy (i) : Varies (fun v => y v i) := by
    unfold y
    simp only [← f.data_map]
    exact g.varies _
  have hA : Varies A := (hy _).sub (hy _)
  have hT : Varies T :=
    Varies.mul (f := fun _ => 2) (fun _ _ _ _ => by rw [sub_self]; exact dvd_zero _) ((hy _).mul (hy _))
  obtain ⟨x,hx,_⟩ := a.regular _ _ p.tilt
  obtain ⟨s,hs⟩ := Special.of_bound p.ho p.v_bound
  obtain ⟨v,hv,_⟩ := a.regular _ _ hs
  have h₀ (w) : constantCoeff (A w) = Polynomial.C (HahnSeries.ofPowerSeries ℤ M (x-v)) := by
    unfold A y
    rw [map_sub,← f.data_map,← f.data_map,g.initial,g.initial,u.reduction,u.reduction,
      f.data_map,f.data_map,f.data_X,f.data_U,map_sub,map_sub,← hx,← hv]
    rfl
  obtain ⟨w,hw⟩ := solve_tilt_riccati a.e a.b a.ep a.bp A T hA hT (x-v) x h₀
    (by intro w; rw [← hx]; exact a.tilt_motion _)
  refine ⟨⟨g.φ w,g.initial w,g.param w,g.tick w,g.scalar w,fun _ => ?_⟩⟩
  have hX : y w 4 = Expansion.embed (HahnSeries.ofPowerSeries ℤ M x) + PowerSeries.X*w := by
    unfold y
    rw [← f.data_map,g.tilt,← hx]
  change motion a.e a.b (A w) (y w 4) = y w 4^2-1+(PowerSeries.X^a.e)^4-2*PowerSeries.X^a.e*y w 12*y w 3
  rw [hX,hw]
  unfold T
  ring

namespace Straight

variable {a} (s : a.Straight)

def speed := f.dataAt s.φ 4-f.dataAt s.φ 5
def D := motion a.e a.b s.speed

theorem chain (x : u.Loc) : s.D (s.φ x) = s.φ (f.act x) := by
  apply f.transfer s.φ (by rw [s.param]; exact pow_ne_zero _ X_ne_zero)
    s.D (motion_rule _ _ _)
  · intro c
    rw [s.scalar]
    exact scalar_motion _ _ _ _
  · rw [s.tick]
    exact tick_motion _ _ a.bp _
  · rw [f.act_param,map_mul,map_sub,f.data_map,f.data_map,s.param]
    exact param_motion _ _ a.ep _
  intro hf
  rw [f.act_tilt,map_sub,map_add,map_sub,map_pow,map_one,map_pow,map_mul,map_mul,map_mul,
    map_ofNat,s.param,f.data_map,f.data_map,f.data_map]
  exact s.tilt hf

theorem equations : Harmonic.System s.D (Expansion.embed (HahnSeries.single (a.b:ℤ) 1))
    (PowerSeries.X^a.e) (f.dataAt s.φ) := by
  rw [← s.tick,← s.param]
  exact f.system_of_map s.φ s.D s.chain

end Straight
end
end QS.ClockExclusion.Site.Fibre.Watch.Pair
