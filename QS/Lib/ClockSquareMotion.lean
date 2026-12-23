module

public import QS.Lib.ClockSquareProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Riccati at Z⁴t² and Z⁶t². The former sees exactly the first
spin response. The latter sees no spin in the log degrees needed.
The speed also has a linear motion at the square. -/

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

variable {A B : ℂ} {h : Bool} {b e : ℕ}

def double (hb : 0 < b) (e : ℕ) : Probe (6*e) (2*b) where
  P i n := b < n ∨ (n = b ∧ i < 3*e)
  away := .inr (by omega)
  join := by intros;omega
  miss := by intros;omega

variable [CharZero M]

theorem Ray.pair (hx : Ray h b e x) (hy : Ray h b e y) (hb : 0 < b) :
    Near (double hb e) (x*y) 0 := by
  apply Near.zero.mpr
  refine hx.1.product hy.1 ?_
  cases h <;> simp only [region,Bool.false_eq_true,↓reduceIte,low,double] <;> intros <;> omega

theorem rate_four (a : p.Pair M) (h : Bool) :
    Support.freq a (rate h) (4*a.e) (2*a.b)-2 = if h then -2 else (0:M) := by
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have he : (a.e:M) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
  cases h <;> simp [Support.freq,rate,hb,he]
  ring

theorem rate_six (a : p.Pair M) (h : Bool) :
    Support.freq a (rate h) (6*a.e) (2*a.b) = (Square.twiceRate h:M) := by
  have hb : (a.b:M) ≠ 0 := Nat.cast_ne_zero.mpr a.bp.ne'
  have he : (a.e:M) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
  cases h <;> simp [Support.freq,rate,Square.twiceRate,hb,he]
  ring

namespace Data

theorem v (g : Data c ep h A B) : Near (double a.bp a.e) (c.y 5) (1-rate h) := g.speed_band

theorem dx (g : Data c ep h A B) :
    Fits (double a.bp a.e).P (c.y 4-c.y 5-scalar (rate h)) := by
  have hx : Near (double a.bp a.e) (c.y 4) 1 := by
    rw [Near,map_one]
    exact g.tilt_band.mono fun _ _ ht => .inl ht.2
  have hv := hx.sub g.v
  rw [sub_sub_cancel] at hv
  exact hv

theorem speed_motion (g : Data c ep h A B) (k : ℕ) :
    entry (c.y 6) (6*a.e) (2*a.b) k = Square.twiceRate h*U c k + U c (k+1) := by
  rw [show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm,
    c.differential (rate h),← rate_six a h]
  exact add_eq_left.mpr ((double a.bp a.e).cross g.dx (g.v.weight a.e) k)

theorem speed_jet (g : Data c ep h A B) : Near (double a.bp a.e) (c.y 6) 0 := by
  rw [Near.zero,show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm,
    Chart.D,Expansion.motion]
  have hw := g.v.weight a.e
  have hz := (g.dx.product hw (double a.bp a.e).join).add (hw.scale (rate h-1))
  refine (g.v.time a.b).add ?_
  rw [map_sub,map_one] at hz
  convert hz using 1
  ring

/-- Only the linear tilt and the H times spin terms survive. -/
theorem riccati (g : Data c ep h A B) (hi : a.e ≤ i) (k : ℕ) :
    entry (c.y 4) i (2*a.b) (k+1) +
        (Support.freq a (rate h) i (2*a.b)-2)*entry (c.y 4) i (2*a.b) k =
      -2*incl a u.N⁻¹*entry (c.y 12) (i-a.e) a.b k := by
  have hb := a.bp
  have ht := g.tilt_band
  have hw : Fits (fun _ m => a.b < m) (Expansion.weight a.e (c.y 4)) := by
    intro j m l he
    rw [Expansion.entry_weight] at he
    have hj : j ≠ 0 := by intro hj;simp [hj] at he
    have hu : entry (c.y 4-1) j m l ≠ 0 := by
      rw [read_sub,← map_one scalar,read_scalar,ite_eq_right (by simp [hj]),sub_zero]
      exact right_ne_zero_of_mul he
    exact (ht hu).2
  have hd : Fits (fun _ m => 2*(a.b:ℤ) < m)
      ((c.y 4-c.y 5-scalar (rate h))*Expansion.weight a.e (c.y 4)) :=
    g.dx.product hw (by simp only [double];intros;omega)
  have hx : Fits (fun _ m => 2*(a.b:ℤ) < m) ((c.y 4-1)*(c.y 4-1)) :=
    ht.product ht (by intros;omega)
  have hp : (param c)^4 = move c 4 4 1 := by
    rw [param,move,one_mul,mul_pow,← pow_mul,mul_comm a.e]
  have h₄ : entry ((param c)^4) i (2*a.b) k = 0 := by
    rw [hp,read_move,← map_one scalar]
    split
    · rw [read_scalar,ite_eq_right (by omega)]
    rfl
  have hh : entry (param c*c.y 12) i (2*a.b) k =
      entry (c.y 12) (i-a.e) a.b k := by
    rw [show param c*c.y 12 = move c 1 1 (c.y 12) by simp [param,move];ring,read_move]
    simp [hi,show 2*(a.b:ℤ)-a.b = a.b by omega]
  have hm : 2*param c*c.y 12*c.y 3 = scalar (2*incl a u.N⁻¹)*(param c*c.y 12) := by
    rw [y3,map_mul,map_ofNat];ring
  have hs : c.y 4^2-1 = scalar (2:M)*(c.y 4-1)+(c.y 4-1)*(c.y 4-1) := by
    rw [map_ofNat];ring
  have he := congrArg (fun z => entry z i (2*a.b) k) c.equations.riccati
  rw [c.differential (rate h),← c.tick,← Chart.t,hs] at he
  unfold param at hm hh h₄
  have hm' := hd.out (i := i) (n := 2*a.b) (by omega) k
  unfold scalar at hm'
  simp only [RingHom.comp_apply] at hm'
  rw [hm,read_sub,entry_add,entry_add,read_scale,read_scale,hh,h₄,hx.out (by omega),
    read_sub,← map_one scalar,read_scalar,ite_eq_right (by omega)] at he
  unfold Support.freq
  unfold Expansion.number at he
  rw [hm'] at he
  linear_combination he

theorem tilt_eq (g : Data c ep h A B) (k : ℕ) :
    incl a u.N*(X c (k+1)-(if h then 2*X c k else 0)) = -2*T c k := by
  have hh := g.riccati (i := 4*a.e) (by omega) k
  rw [rate_four,show 4*a.e-a.e = 3*a.e by omega,map_inv₀] at hh
  have hv := congrArg (incl a u.N * ·) hh
  have hn := mul_inv_cancel₀ (nz a)
  unfold X T
  cases h <;> simp only [Bool.false_eq_true,↓reduceIte] at hv ⊢ <;>
    linear_combination hv - 2*entry (c.y 12) (3*a.e) a.b k*hn

theorem tilt_six (g : Data c ep h A B) (hk : Square.level h ≤ k) :
    entry (c.y 4) (6*a.e) (2*a.b) k = 0 := by
  have he := a.ep
  have hh (j : ℕ) := g.riccati (i := 6*a.e) (by omega) j
  simp only [rate_six,show 6*a.e-a.e = 5*a.e by omega] at hh
  cases h
  · have hp : 2 ≤ k := hk
    have hs := hh (k-1)
    rw [Nat.sub_add_cancel (by omega),g.full_bound (5*a.e) (k-1)
      (by rw [ite_eq_left (by omega : 3*a.e < 5*a.e)];omega)] at hs
    simp [Square.twiceRate] at hs
    exact hs
  suffices Vanishes (c.y 4) (6*a.e) (2*a.b) ∧ Vanishes (c.y 4) (6*a.e) (2*a.b) from this.1 k
  apply Support.descend
  intro l hl _ _
  have hs := hh l
  rw [hl,g.high_logs (by omega : 3*a.e < 5*a.e) (Nat.zero_le l),Square.twiceRate,
    ite_eq_left rfl] at hs
  constructor <;> linear_combination -hs/3

end Data

end
end QS.ClockExclusion.ClockSquare
