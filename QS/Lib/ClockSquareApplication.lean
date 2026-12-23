module

public import QS.Lib.ClockSquareRead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Second-pair square in `IndependentClockExclusion`, at the two zero-spin endpoints.
Rows and Source separate the paid oscillator. Cut and Linear then read
the first column. Half and Band bound its possible complements. Spin
and Product isolate the square with its log factorial. Motion and Read
supply the second column, including the tilt correction. Here we use
the four quadratic spin slots in Q and M and divide the full-speed
second derivatives by two. -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site hiding scalar entry freq
open Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

variable [CharZero M] {A B : ℂ} {h : Bool}

namespace Data

def product (h : Bool) (k : ℕ) (v w : M) :=
  if k = Square.level h then (k.factorial:M)*(v*w) else 0

def env (a : p.Pair M) (j : ℕ) : M :=
  if j = 3 then incl a (orientation f.r*u.B₁₁) else incl a u.d₀

omit [CharZero M] in
theorem pressure_eq (a : p.Pair M) : pressure a = env a 4-3*env a 3 := by
  simp only [pressure,env,show (4:ℕ) ≠ 3 by decide,↓reduceIte,map_sub,map_mul,map_ofNat]
  ring

theorem shift_eq (g : Data c ep h A B) : Support.shift a = 1/2-rate h := by
  have hc := g.givenAt.chi
  rw [g.limit,g.spin,map_zero] at hc
  linear_combination hc/2

theorem raw (g : Data c ep h A B) (ht : Square.above (Square.order h) (T c))
    (hk : Square.level h ≤ k) :
    let v := T c (Square.order h)
    let w := if h then -v else 0
    let z := if h then v else 0
    let D := Square.twiceRate h * U c k + U c (k+1)
    let G := product h k v v
    let P := product h k v w
    let W := product h k v z
    let L := product h k w w
    Core.dq (1-rate h) 0 0 (U c k) D G P W L = 0 ∧
    Core.dm (1/2-rate h) (pressure a) (1-rate h) 0 0 0 0 0 (U c k) D G P W L +
      (-24*incl a u.N*incl a A*((2-rate h)*X c k) - 96*incl a A*T c k) = 0 := by
  let v := T c (Square.order h)
  let w := if h then -v else 0
  let z := if h then v else 0
  have hw : entry (c.y 13) (3*a.e) a.b (Square.order h) = w := by
    rw [(g.jets _).1,Square.jet,ht _ (by omega)]
    unfold w v
    split <;> ring
  have hz : entry (c.y 14) (3*a.e) a.b (Square.order h) = z := by
    rw [(g.jets _).2]
    simp only [Square.jet,ht (Square.order h+1) (by omega),ht (Square.order h+1+1) (by omega)]
    unfold z v
    split <;> ring
  obtain ⟨h₀,h₁,h₂⟩ := g.rays ht
  have hu : Var (double a.bp a.e) k (c.y 5) (1-rate h) (U c k) := ⟨g.v,rfl⟩
  have hd : Var (double a.bp a.e) k (c.y 6) 0 _ := ⟨g.speed_jet,g.speed_motion k⟩
  have hg : Var (double a.bp a.e) k (c.y 12^2) 0 (product h k v v) := by
    rw [sq];exact ⟨h₀.pair h₀ a.bp,h₀.read h₀ hk⟩
  have hp : Var (double a.bp a.e) k (c.y 12*c.y 13) 0 (product h k v w) :=
    ⟨h₀.pair h₁ a.bp,by rw [h₀.read h₁ hk,hw];rfl⟩
  have ha : Var (double a.bp a.e) k (c.y 12*c.y 14) 0 (product h k v z) :=
    ⟨h₀.pair h₂ a.bp,by rw [h₀.read h₂ hk,hz];rfl⟩
  have hl : Var (double a.bp a.e) k (c.y 13^2) 0 (product h k w w) := by
    rw [sq];exact ⟨h₁.pair h₁ a.bp,by rw [h₁.read h₁ hk,hw];rfl⟩
  have hq := g.q (g.test hk)
  have hm := g.mRow (g.test hk)
  rw [stress,Core.read_q hu hd hg hp ha hl] at hq
  rw [moment,Core.read_m hu hd hg hp ha hl,g.shift_eq,g.source_read] at hm
  exact ⟨hq,hm⟩

theorem high (g : Data c ep h A B) (ht : Square.above (Square.order h) (T c))
    (hk : Square.level h < k) :
    Square.stress h (env a) (U c k) (Square.twiceRate h*U c k+U c (k+1)) 0 = 0 := by
  have hq := (g.raw ht hk.le).1
  simp only [Core.dq,product,ite_eq_right hk.ne'] at hq
  rw [Square.stress_read]
  linear_combination hq

theorem top (g : Data c ep h A B) (ht : Square.above (Square.order h) (T c))
    (hu : Square.above (Square.level h) (U c)) :
    let v := T c (Square.order h)
    let y := Square.lead h (U c)
    Square.stress h (env a) y (Square.twiceRate h*y) v = 0 ∧
      Square.moment h (env a) y (Square.twiceRate h*y) v +
        Square.harmonic h (incl a u.N) (incl a A) v (Square.lead h (X c)) = 0 := by
  obtain ⟨hq,hm⟩ := g.raw ht le_rfl
  simp only [Core.dq,Core.dm,pressure_eq,product,
    hu (Square.level h+1) (by omega)] at hq hm
  dsimp only
  rw [Square.stress_read,Square.moment_read]
  cases h
  · have ht₂ : T c 2 = 0 := ht 2 (by decide)
    norm_num only [rate,Square.lead,Square.level,Square.order,Square.harmonic,ht₂,
      Nat.factorial,Bool.false_eq_true,↓reduceIte] at hq hm ⊢
    constructor
    · linear_combination hq/2
    linear_combination hm/2
  norm_num only [rate,Square.lead,Square.level,Square.order,Square.harmonic,
    Nat.factorial,↓reduceIte] at hq hm ⊢
  constructor
  · linear_combination hq
  linear_combination hm

theorem logs (g : Data c ep h A B) :
    Square.Logs h (incl a u.N) (incl a A) (env a) (T c) (X c) (U c) where
  spin_fin := finite _ _ _
  tilt_fin := finite _ _ _
  speed_fin := finite _ _ _
  spin := g.spin_eq _
  tilt := g.tilt_eq
  speed := fun ht _ _ hk => g.high ht hk
  top := fun ht _ hu => g.top ht hu

theorem response (g : Data c ep h A B) : Square.Response h u.N A :=
  ⟨M,inferInstance,inferInstance,incl a,env a,T c,X c,U c,g.logs⟩

end Data

theorem response (g : Given c ep) (ha : ¬u.present 1 1) (pol : u.Polar ep.rev 2 A B)
    (hr : ep.speed = rate h) (ht : ep.spin = 0) : Square.Response h u.N A := by
  rw [g.place.1] at pol
  exact (show Data c ep h A B from ⟨g,ha,pol,hr,ht⟩).response

end
end QS.ClockExclusion.ClockSquare
