module

public import QS.Lib.ClockSquareRows
public import QS.Lib.IndependentClockExclusionSquareEnd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Restore the signed, scaled sources for the second pair. The paid
opposite mode retains four extra clock powers. The two growing terms
at Z² and Z³ will both be read at the square. -/

@[expose] public section

namespace QS.ClockExclusion.ClockSquare

open Site hiding scalar
open Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry entry_add)
open Cert RowLift PressurePlace PressurePlace.Face

noncomputable section

variable {i j k : ℕ} {n m : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {x y : World M}

def rate (h : Bool) : M := if h then 1/2 else 1

structure Data (c : Chart a) (ep : u.EndPoint) (h : Bool) (A B : ℂ) : Prop where
  givenAt : Given c ep
  absent : ¬u.present 1 1
  polar : u.Polar f.r 2 A B
  speed : ep.speed = rate h
  spin : ep.spin = 0

def move (c : Chart a) (d l : ℕ) (x : World M) :=
  x*c.t^l*PowerSeries.X^(d*a.e)

theorem read_move (c : Chart a) (d l : ℕ) (x : World M) (i : ℕ) (n : ℤ) (k : ℕ) :
    entry (move c d l x) i n k =
      if d*a.e ≤ i then entry x (i-d*a.e) (n-l*a.b) k else 0 := by
  rw [move,Chart.t,c.tick,Expansion.embed,← map_pow,← map_pow,HahnSeries.single_pow,
    one_pow,nsmul_eq_mul,Expansion.entry,PowerSeries.coeff_mul_X_pow']
  split
  · rw [PowerSeries.coeff_mul_C,Polynomial.coeff_mul_C,HahnSeries.coeff_mul_single,mul_one]
    rfl
  rw [Polynomial.coeff_zero,HahnSeries.coeff_zero,mul_zero]

def cSource (c : Chart a) (A B : M) :=
  scalar (-12*A)*move c 3 1 1 + scalar (12*B)*move c 3 5 1

def tail (c : Chart a) :=
  24*c.y 2*((1+c.y 4)*(c.y 5-1)) -
    12*(-8*param c*c.y 12-2*c.y 35*param c^2+7*c.y 2*param c^4)

def mSource (c : Chart a) (A B : M) :=
  scalar (-24*incl a u.N*A)*move c 2 0 ((c.y 4-1)*(1+c.y 5)) +
  scalar (-96*A)*move c 3 1 (c.y 12) +
  scalar (-24*A)*move c 4 2 (c.y 35) +
  scalar (84*incl a u.N*A)*move c 6 4 1 +
  scalar B*move c 2 4 (tail c)

variable {h : Bool} {A B : ℂ} {s : Probe i n}

namespace Data

theorem limit (g : Data c ep h A B) : incl a ep.speed = rate h := by
  rw [g.speed]
  cases h <;> simp [rate,map_ofNat]

theorem start (g : Data c ep h A B) (hs : Band c ep s.P) : Leading c s (rate h) 0 := by
  have hh : Start c ep s := Band.start hs
  unfold Start at hh
  rw [g.limit,g.spin,map_zero] at hh
  exact hh

theorem nz (a : p.Pair M) : incl a u.N ≠ 0 :=
  (map_ne_zero_iff _ (incl a).injective).mpr u.N_ne

theorem param_eq (c : Chart a) : c.φ (Fibre.param u) = param c := by
  rw [c.param,ClockSquare.param,Chart.t,c.tick]

theorem slice_eq (c : Chart a) (d : ℤ) (q : CPoly) :
    f.contribution c.φ d q = slice c d q := by
  rw [Fibre.contribution,param_eq,← f.data_inputs]
  rfl

open Harmonic (onlySecond)

theorem sources (g : Data c ep h A B) :
    let scale := scalar (-(incl a u.N)^2)
    slice c 3 (onlySecond jet_C_0) = scale*cSource c (incl a A) (incl a B) ∧
    slice c 2 (onlySecond jet_M_0) = scale*mSource c (incl a A) (incl a B) := by
  obtain ⟨_,hc,hm⟩ := f.second_source c.φ g.polar
  dsimp only at hc hm ⊢
  rw [slice_eq,param_eq,Support.base,Support.base] at hc hm
  have h2 : f.dataAt c.φ 2 = scalar (incl a u.N) := y2 c
  rw [h2,← Chart.t] at hc hm
  rw [← Chart.y] at hm
  have hp (k : ℕ) (x : World M) :
      c.t^(k+2)*c.φ f.back^2*x = c.t^k*x := by
    rw [pow_add,mul_assoc (c.t^k),← mul_pow,mul_comm c.t,back_tick,one_pow,mul_one]
  constructor
  · rw [hc,cSource]
    simp only [move,param,map_mul,map_neg,map_pow,map_ofNat]
    linear_combination 12*(scalar (incl a u.N))^2*scalar (incl a A)*
      (PowerSeries.X^a.e)^3 * (hp 1 1)
  rw [hm,mSource]
  simp only [move,tail,param,y2,map_mul,map_neg,map_pow,map_ofNat]
  let Z : World M := PowerSeries.X^a.e
  let N := scalar (incl a u.N)
  apply sub_eq_zero.mp
  calc
    _ = -12*N^2*scalar (incl a A)*(
        2*N*Z^2*((1-c.y 4)*(1+c.y 5))*(c.t^(0+2)*c.φ f.back^2*1-c.t^0*1) +
        (-8*Z^3*c.y 12)*(c.t^(1+2)*c.φ f.back^2*1-c.t^1*1) +
        (-2*c.y 35*Z^4)*(c.t^(2+2)*c.φ f.back^2*1-c.t^2*1) +
        7*N*Z^6*(c.t^(4+2)*c.φ f.back^2*1-c.t^4*1)) := by
      unfold Z N
      simp only [show ∀ d, PowerSeries.X^(d*a.e) = ((PowerSeries.X: World M)^a.e)^d from fun d => by rw [mul_comm d, pow_mul]]
      ring
    _ = 0 := by rw [hp,hp,hp,hp];ring

theorem compare (g : Data c ep h A B) (r : ReadAt c i n k) {d l : ℤ} {q : CPoly}
    {F : Formula} {z : World M} (hl : 1 ≤ l) (hd : d < 4) (hs : Harmonic.Support d l q)
    (hf : Core.matchesFace (Fibre.face d q) F = true) (he : slice c d q = 0)
    (hz : slice c d (onlySecond q) = scalar (-(incl a u.N)^2)*z) :
    entry (F.val c.y) i n k + entry z i n k = 0 := by
  have hh := r.reduce g.absent hl hd hs
  rw [he,read_zero,Core.read _ (signs c).1 (signs c).2 hf,y2,← map_pow,← map_neg,
    hz,read_scale,read_scale,← mul_add] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ (nz a)))

def stress (c : Chart a) := Core.q (scalar (Support.shift a)) (c.y 5) (c.y 6)
    (c.y 12^2) (c.y 12*c.y 13) (c.y 12*c.y 14) (c.y 13^2)
def curl (c : Chart a) := Core.c (scalar (Support.shift a)) (c.y 5) (c.y 6) (c.y 12) (c.y 13) (c.y 14)
def moment (c : Chart a) := Core.m (scalar (Support.shift a)) (scalar (pressure a)) (scalar (cubicProfile a))
    (c.y 5) (c.y 6) (c.y 12^2) (c.y 12*c.y 13) (c.y 12*c.y 14) (c.y 13^2)

variable [CharZero M]

theorem q (g : Data c ep h A B) (r : ReadAt c i n k) : entry (stress c) i n k = 0 := by
  have he := c.equations.q
  rw [← c.tick] at he
  have hq := g.compare r (z := 0) (by decide : (1:ℤ) ≤ 2) (by decide : (2:ℤ) < 4)
    Harmonic.q_support Core.check_q he (by rw [Harmonic.second_q,mul_zero];rfl)
  rw [Core.val_q,(profiles c).1,read_zero,add_zero] at hq
  exact hq

theorem cRow (g : Data c ep h A B) (r : ReadAt c i n k) :
    entry (curl c) i n k + entry (cSource c (incl a A) (incl a B)) i n k = 0 := by
  have he := c.equations.c
  rw [← c.tick] at he
  have hc := g.compare r (by decide : (1:ℤ) ≤ 2) (by decide : (3:ℤ) < 4)
    Harmonic.c_support Core.check_c he g.sources.1
  rw [Core.val_c,(profiles c).1] at hc
  exact hc

theorem mRow (g : Data c ep h A B) (r : ReadAt c i n k) :
    entry (moment c) i n k + entry (mSource c (incl a A) (incl a B)) i n k = 0 := by
  have he := c.equations.m
  rw [← c.tick] at he
  have hm := g.compare r le_rfl (by decide : (2:ℤ) < 4)
    Harmonic.m_support Core.check_m he g.sources.2
  obtain ⟨hE,hr,hF⟩ := profiles c
  rw [Core.val_m,hE,hr,hF] at hm
  exact hm

end Data

end
end QS.ClockExclusion.ClockSquare
