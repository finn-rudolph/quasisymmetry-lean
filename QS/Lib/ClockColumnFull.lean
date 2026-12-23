module

public import QS.Lib.ClockColumnTop
public import QS.Lib.IndependentClockExclusionTests
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At R = 1 use the same normalized four rows for all three equations.
The tilt part of the free equation and the contributions of both cubic
profiles enter before the row operations of Corner. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open PressurePlace PressurePlace.Face Corner

noncomputable section

variable {M : Type} [Field M] {z : Base M} {d : Axis} {y : ℕ → M} {w : M}

/-- Undo the row operations defining M′ and J. This returns the
integer row normalizations (3,24,12,360). -/
def Base.restore (z : Base M) (b : Col M) : Col M :=
  ⟨3*b.q,24*b.c,12*b.m+27*z.r*b.q/2,
    24*b.n-96*b.m-12*(9*z.B+9*z.r-4*z.W)*b.q⟩

/-- Linear response to tilt alone at rate one. -/
def Base.slope (z : Base M) : Col M :=
  let g := z.T^2
  ⟨2*(16*g+z.r),6*z.T*(96*g+6*z.r+1),
    6*(1568*g^2+142*g*z.r+30*g+3*z.r^2+2*z.r),
    -16*(111*z.B*g+24*z.B*z.r+1194*g^2+4*g*z.r-28*g*z.W+49*g+6*z.r^2+13*z.r)⟩

/-- M′ in the free equation. Its value is immaterial to the final
minor, but it participates in J through the fourth row. -/
def Base.freeM (z : Base M) :=
  let g := z.T^2
  z.T*(18*z.B+36*z.b+433*z.r*g+23*z.r+4108*g^2+36*g*z.W+388*g+36*z.W-18)/2

def Base.project (z : Base M) : Axis → Col M
  | .free => freeCol z.T z.r z.freeM
  | .first => firstCol z.T
  | .second => secondCol z.T

def relation (v u t x : Col M) (y : ℕ → M) (p : Col M → M) :=
  p v = p u*y 5 + p t*y 12 + p x*y 4

structure Linear (z : Base M) (y : ℕ → M) : Prop where
  q : relation (z.variation y) (z.restore (speedCol z.T)) (z.restore (spinCol z.T)) z.slope y Col.q
  curl : relation (z.variation y) (z.restore (speedCol z.T)) (z.restore (spinCol z.T)) z.slope y Col.c
  m : relation (z.variation y) (z.restore (speedCol z.T)) (z.restore (spinCol z.T)) z.slope y Col.m
  n : relation (z.variation y) (z.restore (speedCol z.T)) (z.restore (spinCol z.T)) z.slope y Col.n

variable [CharZero M]

-- Expand the four linear forms with independent tilt, speed and spin variation.
set_option maxHeartbeats 800000 in
theorem Top.linear (h : Top z d y w) (hz : Valid z) (hr : z.R = 1) : Linear z y := by
  have hs : d.speed z.R = 1 := by cases d <;> rw [hr] <;> norm_num [Axis.speed]
  have hu : y 6 = y 5 := by rw [h.du,hs,one_mul]
  have hu' : y 7 = y 5 := by rw [h.ddu,hu,hs,one_mul]
  have hv : y 13 = z.T*(y 5-y 4) := by rw [h.v,hs,hr,sub_self,zero_mul,zero_add]
  have ha : y 14 = -z.T*(y 5-y 4) := by rw [h.a,hs,hr,sub_self,zero_mul,zero_add,neg_one_mul]
  have hb : y 15 = z.T*(y 5-y 4) := by rw [h.b,hs,hr,sub_self,zero_mul,zero_add,one_pow,one_mul]
  constructor
  · simp only [relation,Base.variation,Base.restore,Base.slope,speedCol,spinCol,Taylor.q,
      Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,Taylor.r,Taylor.R,Station.g,Station.R,
      Station.T,Station.B,Edge.sum,Edge.prod,Formula.val,val_power,Base.sample,hu,hv,ha,hr,Base.r]
    push_cast
    ring
  · simp only [relation,Base.variation,Base.restore,Base.slope,speedCol,spinCol,Taylor.curl,
      Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,Taylor.r,Taylor.R,Station.g,Station.R,
      Station.T,Station.B,Station.e,Edge.sum,Edge.prod,Formula.val,val_power,Base.sample,hu,hv,ha,
      hz.chi,hr,Base.r]
    push_cast
    ring
  · simp only [relation,Base.variation,Base.restore,Base.slope,speedCol,spinCol,Taylor.m,
      Taylor.X,Taylor.U,Taylor.D,Taylor.t,Taylor.V,Taylor.A,Taylor.r,Taylor.R,Station.g,Station.R,
      Station.T,Station.B,Station.e,Station.chi,Station.q₀,Edge.sum,Edge.prod,Formula.val,val_power,
      Base.sample,hu,hv,ha,hz.chi,hz.cubic hr,hr,Base.r]
    push_cast
    ring
  simp only [relation,Base.variation,Base.restore,Base.slope,speedCol,spinCol,Taylor.n,
    Taylor.X,Taylor.U,Taylor.D,Taylor.D₂,Taylor.t,Taylor.V,Taylor.A,Taylor.L,Taylor.r,
    Station.g,Station.T,Station.B,Station.e,Station.W,Station.q₀,Edge.sum,Edge.prod,Formula.val,
    val_power,Base.sample,hu,hu',hv,ha,hb,hz.chi,hz.cubic hr,hr,Base.r]
  push_cast
  ring


def corrected (z : Base M) (d : Axis) (p : Col M → M) :=
  p (z.source d) + z.x d * p z.slope = p (z.restore (z.project d))

structure Correct (z : Base M) (d : Axis) : Prop where
  q : corrected z d Col.q
  curl : corrected z d Col.c
  m : corrected z d Col.m
  n : corrected z d Col.n

-- All four direct terms at Zt, with the two profile equations imposed.
set_option maxHeartbeats 600000 in
theorem Valid.free (hz : Valid z) (hr : z.R = 1) : Correct z .free := by
  constructor
  · simp only [corrected,Base.source,Base.seed,Base.free,Base.x,Base.tilt,Base.slope,
      Base.project,freeCol,Base.restore,Direct.q₀,Direct.g,Direct.T,Direct.r,Edge.sum,
      Edge.prod,Formula.val,val_power,Base.values,hr]
    push_cast
    ring
  · simp only [corrected,Base.source,Base.seed,Base.free,Base.x,Base.tilt,Base.slope,
      Base.project,freeCol,Base.restore,Direct.c₀,Direct.g,Direct.T,Direct.r,Direct.E,
      Direct.F,Direct.W,Edge.sum,Edge.prod,Formula.val,val_power,Base.values,
      hz.chi,hz.cubic hr,hr]
    push_cast
    ring
  · simp only [corrected,Base.source,Base.seed,Base.free,Base.fixM,Base.x,Base.tilt,Base.slope,
      Base.project,freeCol,Base.restore,Base.freeM,Direct.m₀,Direct.g,Direct.T,Direct.r,Direct.E,
      Direct.F,Direct.W,Direct.B,Direct.b,Edge.sum,Edge.prod,Formula.val,val_power,Base.values,
      hz.chi,hz.cubic hr,hr]
    push_cast
    ring
  simp only [corrected,Base.source,Base.seed,Base.free,Base.fixN,Base.x,Base.tilt,Base.slope,
    Base.project,freeCol,Base.restore,Base.freeM,Direct.n₀,Direct.g,Direct.T,Direct.r,Direct.E,
    Direct.F,Direct.W,Direct.B,Direct.b,Edge.sum,Edge.prod,Formula.val,val_power,Base.values,
    hz.chi,hz.cubic hr,hr]
  push_cast
  ring

theorem Valid.correct (hz : Valid z) (hr : z.R = 1) (d : Axis) : Correct z d := by
  cases d with
  | free => exact hz.free hr
  | first =>
    constructor <;> simp only [corrected,Base.source,Base.seed,Base.fixM,Base.fixN,Base.x,
      Base.tilt,Base.restore,Base.project,firstCol,hz.chi,hr,zero_mul] <;> ring
  | second =>
    constructor <;> simp only [corrected,Base.source,Base.seed,Base.fixM,Base.fixN,Base.x,
      Base.restore,Base.project,secondCol,zero_mul] <;> ring

private theorem restore_null {a b c : Col M} {u v : M}
    (h : Col.Null (z.restore a) (z.restore b) (z.restore c) u v w) : Col.Null a b c u v w := by
  obtain ⟨hq,hc,hm,hn⟩ := h
  simp only [Col.equation,Base.restore] at hq hc hm hn
  constructor <;> unfold Col.equation
  · linear_combination hq/3
  · linear_combination hc/24
  · linear_combination hm/12 - (3*z.r/8)*hq
  linear_combination hn/24 + hm/3 + ((9*z.B-4*z.W)/6)*hq

theorem Top.full (h : Top z d y w) (hz : Valid z) (hr : z.R = 1) :
    Col.Null (speedCol z.T) (spinCol z.T) (z.project d) (y 5) (y 12) w := by
  have hrow (p : Col M → M)
      (he : p (z.variation y) + w*p (z.source d) = 0)
      (hl : relation (z.variation y) (z.restore (speedCol z.T)) (z.restore (spinCol z.T))
          z.slope y p)
      (hc : corrected z d p) :
      Col.equation (z.restore (speedCol z.T)) (z.restore (spinCol z.T)) (z.restore (z.project d))
        p (y 5) (y 12) w := by
    unfold relation at hl
    unfold corrected at hc
    rw [hl,h.tilt] at he
    unfold Col.equation
    linear_combination he - w*hc
  have hl := h.linear hz hr
  have hc := hz.correct hr d
  exact restore_null (z := z) ⟨hrow _ h.eq.q hl.q hc.q,hrow _ h.eq.curl hl.curl hc.curl,
    hrow _ h.eq.m hl.m hc.m,hrow _ (h.eq.n hr) hl.n hc.n⟩

theorem Logs.full {L : M} {δ : ℕ → ℕ → M} (h : Logs z d L δ) (hl : L ≠ 0) (hr : z.R = 1) :
    Responds z.T (z.project d) :=
  h.respond hl (fun _ _ hp => hp.full h.valid hr)

end
end QS.ClockExclusion.Column
