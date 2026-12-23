module

public import QS.Proofs.MixedArcHighField
public import QS.Data.MixedArcCompatibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Coordinates and rates for the high-angle projection chart. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angular

variable {p : Germ K} {r θ : ℚ} {L l N g i a t Y u b : K} {c : Profile}

open Polynomial

def speed (e L N t Y u : K) : K := 2*Y^2-u*Y+L*N*t^2/4+L*e*t/4

def mass (i l g a t Y : K) : K := a*t+2*i*Y*l*g

def turn (e L N t Y u b : K) : K :=
  b+(e*L*t/4)*(2*u+L*Y/2)+u*speed e L N t Y u

def torque (e P I H04 H13 H22 L l N g i a t Y u b : K) : K :=
  b*(2*speed e L N t Y u+L*(1+e*t)/2) +
  6*(e*L*t/4)*(e*L*t/4*Y-u) - 3*e*L*Y*(a*t)*mass i l g a t Y/2 +
  3*i*e*g*(a*t)*speed e L N t Y u/2 -
  i*(L*(H22*(a*t)^3/2+3*H13*t*(a*t)^2/2+3*H04*t^2*(a*t))+3*H04*l*g^2*(a*t)^3+
    e/4*(2*L*i*Y*(a*t)^2+L*(2*I+P/2-1/2)*(a*t)^3-I^2*g*(a*t)^3+(a*t)^3))

structure Point (p : Germ K) (θ : ℚ) (c : Profile) (L l N g i a t Y u b : K) : Prop where
  he : c.e ≠ 0
  coeff : Free p L
  free : ∀ A B : Polynomial ℝ, A ≠ 0 → p.v.Exact (aeval L A+aeval L B*N) 0
  hl : p.Reg l
  hN : p.Reg N
  hg : p.Van g
  hi : p.Reg i
  ha : p.Van a
  mt : t ∈ p.F
  ht : p.v.Exact t θ
  pos : 0 < θ
  hY : p.Van (Y-1)
  hu : p.Reg u
  hb : p.Reg b
  si : i^2 = -1
  il : L*l = 1
  gn : g*N = a^2
  yy : Y^2 = 1-N*t^2
  di : p.D i = 0
  dl : p.D l = -(2+L*(1+algebraMap ℝ K c.e*t)/2)*l
  dL : p.D L = L*(2+L*(1+algebraMap ℝ K c.e*t)/2)
  dN : p.D N = N*(-(L*(1+algebraMap ℝ K c.e*t))/2-2*a*mass i l g a t Y)
  dg : p.D g = L*(1+algebraMap ℝ K c.e*t)*g/2
  da : p.D a = -a^2*mass i l g a t Y
  dt : p.D t = t*(speed (algebraMap ℝ K c.e) L N t Y u+a*mass i l g a t Y)
  du : p.D u = turn (algebraMap ℝ K c.e) L N t Y u b
  db : p.D b = torque (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
    (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
    (algebraMap ℝ K (c.higher 2 2)) L l N g i a t Y u b
  row : Pull.angular (algebraMap ℝ K c.e) (algebraMap ℝ K c.P) (algebraMap ℝ K c.I)
      (algebraMap ℝ K (c.higher 0 4)) (algebraMap ℝ K (c.higher 1 3))
      (algebraMap ℝ K (c.higher 2 2)) (algebraMap ℝ K (c.higher 3 1)) (algebraMap ℝ K c.a₃) L l g i Y t u b (a*t) (N*t^2) = 0

namespace Point

variable (h : Point p θ c L l N g i a t Y u b)

include h

theorem hL : p.Reg L := h.coeff.reg

theorem tsmall : p.Van t := ⟨h.mt,h.ht.bound.small h.pos⟩

theorem yreg : p.Reg Y := by simpa only [sub_add_cancel] using h.hY.term.add p.one

theorem y_error : p.Err (3*θ) (Y-(1-N*t^2/2)) := by
  have hy : p.v.Exact (Y+1) 0 := by
    apply (p.v.num 2).of_diff
    rw [show Y+1-2=Y-1 by ring]; exact h.hY.sm
  have hs : p.v.Bound (Y-1) (2*θ) := by
    have h0 := (h.hN.bd.mul (h.ht.bound.pow 2)).neg
    rw [show -(N*t^2)=(Y+1)*(Y-1) by linear_combination -h.yy] at h0
    exact (h0.cancel hy).mono (by push_cast; linarith)
  have hq : Y-(1-N*t^2/2) = -(Y-1)^2/2 := by linear_combination h.yy/2
  rw [hq]
  exact ⟨div_mem (neg_mem (pow_mem h.hY.mem 2)) (ofNat_mem _ 2),
    ((hs.pow 2).neg.div (p.v.num 2)).small (by push_cast;linarith [h.pos])⟩

end Point

end Angular

end
end QS.RankMixed.MixedArc
