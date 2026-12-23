module

public import QS.Lib.IndependentClockSupportRows
public import QS.Lib.IndependentClockSupportLinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The leading motion, retaining the logarithmic derivative. The
speed error acts on the weighted series, which has no scalar part. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry weight entry_time entry_weight entry_add)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

variable {i : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {A R T : M} {x : World M}

theorem Near.weight (h : Near s x A) (e : ℕ) : Fits s.P (Expansion.weight e x) := by
  intro j m k he
  apply h (i := j) (n := m) (k := k)
  rw [entry_weight] at he
  have hj : j ≠ 0 := by intro hh; simp [hh] at he
  rw [read_sub,read_scalar,ite_eq_right (by simp [hj]),sub_zero]
  exact right_ne_zero_of_mul he

theorem Near.time (h : Near s x A) (b : ℕ) :
    Fits s.P (Expansion.psD (Expansion.delta b) x) := by
  intro j m k he
  by_contra hn
  have ha (l : ℕ) := (show Fits s.P (x-scalar A) from h).out hn l
  simp only [read_sub,sub_eq_zero,read_scalar] at ha
  apply he
  rw [entry_time,ha,ha]
  split_ifs <;> simp_all

structure Leading (c : Chart a) (s : Probe i n) (R T : M) : Prop where
  x : Near s (c.y 4) 1
  v : Near s (c.y 5) (1-R)
  spin : Near s (c.y 12) T

def freq (a : p.Pair M) (R : M) (i : ℕ) (n : ℤ) := n/(a.b:M)+(R-1)*(i/(a.e:M))

theorem Leading.error (h : Leading c s R T) :
    Fits s.P (c.y 4-c.y 5-scalar R) := by
  have he := h.x.sub h.v
  rw [sub_sub_cancel] at he
  exact he

variable [CharZero M]

theorem Leading.act (h : Leading c s R T) (hx : Near s x A) : Near s (c.D x) 0 := by
  rw [Near.zero,Chart.D,Expansion.motion]
  have hw := hx.weight a.e
  have hz := (h.error.product hw s.join).add (hw.scale (R-1))
  refine (hx.time a.b).add ?_
  rw [map_sub,map_one] at hz
  convert hz using 1
  ring

theorem Leading.read (h : Leading c s R T) (hx : Near s x A) (k : ℕ) :
    entry (c.D x) i n k = freq a R i n * entry x i n k + entry x i n (k+1) := by
  rw [c.differential R]
  exact add_eq_left.mpr (s.cross h.error (hx.weight a.e) k)

theorem Leading.jet₁ (h : Leading c s R T) : Near s (c.y 13) (-R*T) := by
  rw [show c.y 13 = _ from c.equations.spin 0 (by decide)]
  have he := (h.act h.spin).add ((h.v.sub h.x).mul h.spin)
  simpa only [zero_add,sub_right_comm (1:M) R 1,sub_self,zero_sub] using he

theorem Leading.jet₂ (h : Leading c s R T) : Near s (c.y 14) (R^2*T) := by
  rw [show c.y 14 = _ from c.equations.spin 1 (by decide)]
  have he := (h.act h.jet₁).add ((h.v.sub h.x).mul h.jet₁)
  rw [show (0:M)+(1-R-1)*(-R*T) = R^2*T by ring] at he
  exact he

theorem Leading.spin_read (h : Leading c s R T) (hx : Near s x A) (k : ℕ) :
    entry (c.D x + (c.y 5-c.y 4)*x) i n k =
      (freq a R i n-R)*entry x i n k + entry x i n (k+1) +
        A*(entry (c.y 5) i n k - entry (c.y 4) i n k) := by
  rw [entry_add,h.read hx,(h.v.sub h.x).read_mul hx,read_sub]
  ring

theorem Leading.riccati (h : Leading c s R T) (k : ℕ) :
    entry (c.y 4) i n (k+1) + (freq a R i n-2)*entry (c.y 4) i n k =
      entry ((c.t*PowerSeries.X^a.e)^4-2*(c.t*PowerSeries.X^a.e)*c.y 12*c.y 3) i n k := by
  have he := congrArg (fun y => entry y i n k) c.equations.riccati
  have h1 : entry (1 : World M) i n k = 0 := by simpa only [map_one] using s.read (1:M) k
  rw [h.read h.x,← c.tick,read_sub,entry_add,read_sub,sq (c.y 4),
    h.x.read_mul h.x,h1] at he
  rw [read_sub,Chart.t]
  linear_combination he

end
end QS.ClockExclusion.Support
