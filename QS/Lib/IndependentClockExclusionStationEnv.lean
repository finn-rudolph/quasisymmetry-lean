module

public import QS.Lib.IndependentClockExclusionStationJets
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Profile entries and the two signs of the normalized rate. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch

open ActiveClock MomentField Station PressurePlace PressurePlace.Face Edge

noncomputable section

variable {u : Site} {f : Fibre u} (p : Watch f)

def paired := u.offset-orientation f.r*u.B₁₁

def env (r t : p.L) : ℕ → p.L
  | 0 => r
  | 1 => t
  | 2 => p.ι (paired (f := f))
  | 3 => p.ι (orientation f.r*u.B₁₁)
  | 4 => p.ι u.d₀
  | 5 => p.ι (u.C₃₀-u.C₁₂+orientation f.r*u.C₂₁)
  | 6 => p.ι (u.N*u.d.profiles.I₂)
  | 7 => p.ι (u.d.profiles.b 2 0)
  | 8 => p.ι u.C₁₂
  | _ => p.ι (orientation f.r*u.C₂₁)

def item (r t : p.L) (i : ℕ) :=
  p.K^weight i*p.J^phase i*Values (p.env r t) i

variable (r t : p.L)

theorem item_at {i : ℕ} {z : p.L} (hz : Special p.ho (f.coord i) z)
    (he : p.item r t i = z) : Special p.ho (f.coord i) (p.item r t i) := by
  rw [he]; exact hz

theorem fixed_at {i : ℕ} {a : ℂ} (hi : 25 ≤ i) (he : u.jets i = QS.ClockExclusion.c a)
    (hv : p.item r t i = p.ι a) : Special p.ho (f.coord i) (p.item r t i) := by
  rw [hv,f.coord_const hi he]
  exact p.val a

theorem rate_inv : p.K^(-1:ℤ)*p.J = p.ι u.N⁻¹ := by
  rw [zpow_neg,zpow_one]
  apply mul_left_cancel₀ p.K_ne
  rw [← mul_assoc,mul_inv_cancel₀ p.K_ne,one_mul,K,J,← map_mul,mul_assoc,
    mul_inv_cancel₀ u.N_ne,mul_one]

theorem base_n : p.ι u.N = -(p.K*p.J) := by
  rw [K,J,← map_mul,show orientation f.r*u.N*orientation f.r =
    orientation f.r^2*u.N by ring,j_sq,neg_one_mul,map_neg,neg_neg]

theorem at2 : Special p.ho (f.coord 2) (p.item r t 2) := by
  rw [f.coord_n]
  convert p.val u.N using 1
  norm_num [item,weight,phase,Values,Station.model,Formula.val,p.base_n]

theorem at3 : Special p.ho (f.coord 3) (p.item r t 3) := by
  have he : u.jets 3 = QS.ClockExclusion.c u.N⁻¹ :=
    (jet_n_inv _ _).trans (map_inv₀ QS.ClockExclusion.c u.N).symm
  rw [f.coord_other (by decide),he,u.ρ_c]
  convert p.val u.N⁻¹ using 1
  simpa [item,weight,phase,Values,Station.model,Formula.val] using p.rate_inv

theorem at35 : Special p.ho (f.coord 35) (p.item r t 35) := by
  apply p.fixed_at r t (i := 35) (a := u.d.profiles.I₂) (by decide) (ActiveClock.taylor_const u.d.profiles.I₂ u.s)
  have he := p.rate_inv
  rw [zpow_neg,zpow_one] at he
  norm_num [item,weight,phase,Values,Station.model,Formula.val,env,Station.W]
  rw [he]
  simp only [map_inv₀]
  rw [← mul_assoc,inv_mul_cancel₀ ((map_ne_zero_iff _ p.ι.injective).mpr u.N_ne),one_mul]

end
end QS.ClockExclusion.Site.Fibre.Watch
