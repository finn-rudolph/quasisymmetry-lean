module

public import QS.Lib.IndependentClockExclusionJointRows
import QS.Lib.ActiveClockFieldInfinity
import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Order four of M at linear tilt. Separate its one oscillator
from the three profile coefficients before taking the limit. -/

@[expose] public section

namespace QS.ClockExclusion.Edge

open PressurePlace PressurePlace.Face Formula ActiveClock RowLift Cert MomentField

noncomputable section

def mA := add (.c 3208) (mul (.c (-200)) profileD)
def mB := add (.c 504) (mul (.c 120) profileD)

def mC := sum [
  mul (.c 144) (power (x 25) 2), prod [.c (-252),x 25,x 27], prod [.c 18,x 25,x 37],
  mul (.c 84) (x 25),mul (.c (-108)) (power (x 26) 2),mul (.c 144) (power (x 27) 2),
  prod [.c 18,x 27,x 37],mul (.c (-42)) (x 27),mul (.c (-108)) (x 28),
  mul (.c 108) (x 30),mul (.c 9) (power (x 37) 2),mul (.c 21) (x 37),.c 108]

def mixedM :=
  let f := sum [mul (.c 14992) (power p2 2),prod [.c (-11468),p2,y2],
    mul (.c (-3804)) (power y2 2)]
  mul p2 (sum [mul mA p2,prod [.c 54,x 5,x 12,x 19,x 3],mul mB y2,mul mC k2,
    mul f (power (x 1) 2)])

theorem mixed_m : test point point 4 4 unit unit true tailM mixedM = true := by
  decide +kernel

theorem abc (u : Site) :
    ∃ A B C : ℂ, mA.val (environment u 1 1) = c A ∧
      mB.val (environment u 1 1) = c B ∧ mC.val (environment u 1 1) = c C := by
  let b := u.d.profiles.b
  let p := u.d.profiles.pp
  have h₂₀ : environment u 1 1 25 = c (b 2 0) := ActiveClock.taylor_const _ _
  have h₁₁ : environment u 1 1 26 = c (b 1 1) := ActiveClock.taylor_const _ _
  have h₀₂ : environment u 1 1 27 = c (b 0 2) := ActiveClock.taylor_const _ _
  have h₃₀ : environment u 1 1 28 = c (b 3 0) := ActiveClock.taylor_const _ _
  have h₁₂ : environment u 1 1 30 = c (b 1 2) := ActiveClock.taylor_const _ _
  have hp : environment u 1 1 37 = c p := ActiveClock.taylor_const _ _
  simp only [mA,mB,mC,prod,sum,Formula.val,val_power,d_val,h₂₀,h₁₁,h₀₂,h₃₀,h₁₂,hp,
    ← map_intCast c,← map_mul,← map_add,← map_pow]
  exact ⟨_,_,_,rfl,rfl,rfl⟩

def mRest {K : Type*} [CommRing K] (A B C r t : K) :=
  A*r + B*t + C + (14992*r^2-11468*r*t-3804*t^2)

variable {u : Site}

theorem mixed_row (h : u.Growing 1) :
    ∃ A B C : ℂ, Higher u.o (mRest (c A) (c B) (c C) u.square (u.T^2) +
      (54*u.a 1 1*u.n⁻¹)*(u.Y/u.P*u.square)) 0 := by
  have he : Between point point (1/2) (1/2) 1 1 := by constructor <;> norm_num [point]
  have hy := h.speed.spin
  rw [max_self] at hy
  have hu : unit.val (environment u 1 1) = ((1:ℚ):Ser) := by simp [unit,Formula.val]
  have ht := he.row h.speed h.tilt hy hu hu mixed_m (tail_zero h le_rfl)
  obtain ⟨A,B,C,hA,hB,hC⟩ := abc u
  refine ⟨A,B,C,?_⟩
  let v := mRest (c A) (c B) (c C) u.square (u.T^2) +
    (54*u.a 1 1*u.n⁻¹)*(u.Y/u.P*u.square)
  suffices hs : Higher u.o (v*u.k^2) (-2) by
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 u.kn)] using Site.normalize_k hs
  have hn : environment u 1 1 3 = u.n⁻¹ := jet_n_inv _ _
  have hk : environment u 1 1 1 = u.k⁻¹ := jet_k_inv u.data.regular u.data.center
  simp only [mixedM,prod,sum,Formula.val,k2,p2,y2,val_power,hA,hB,hC,hn,hk,
    show environment u 1 1 0 = u.k from rfl,show environment u 1 1 5 = u.P from rfl,
    show environment u 1 1 12 = u.Y from rfl,show environment u 1 1 19 = u.a 1 1 from rfl] at ht
  apply Site.dropSpeed h.speed
  convert ht using 1
  · unfold v mRest Site.T Site.square
    push_cast
    field_simp [u.nz,u.kn,h.speed.ne]
    ring
  norm_num

end
end QS.ClockExclusion.Edge
