module

public import QS.Lib.ClockSquareMotion
import Mathlib.Tactic.Ring

/-! Eliminate all free H and X−1 corrections at Z⁶t². For the M
source keep the tilted Z⁴t² coefficient and the spin at Z³t, with
the opposite oscillator still present until its order is checked. -/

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

theorem late_cross (g : Data c ep h A B) (hi : 4*a.e ≤ i)
    (hy : Fits (region h a.b a.e) y) (k : ℕ) :
    entry ((c.y 4-1)*y) i (2*a.b) k = 0 := by
  have he : Fits (fun j m => j < 4*a.e ∨ m ≠ 2*a.b) ((c.y 4-1)*y) := by
    refine g.tilt_band.product hy ?_
    cases h <;> simp only [region,Bool.false_eq_true,↓reduceIte,low] <;> intros <;> omega
  exact he.out (by omega) k

def test (g : Data c ep h A B) (hk : Square.level h ≤ k) :
    ReadAt c (6*a.e) (2*a.b) k := by
  have he := a.ep
  have l := g.linear (i := 5*a.e) (by omega)
  refine reader (L := fun j => k ≤ j) l.lead (by intros;omega)
    (fun j _ => g.tilt_one _ j) (fun j _ => g.speed_high (by omega) j)
    (fun j hj => g.high_logs (by omega) (hk.trans hj))
    ⟨⟨_,param_near _ l.H⟩,?_⟩ ?_ ?_
  · intro j _
    rw [param,param_read,ite_eq_right (by omega)]
  · rintro w ⟨_,hw⟩
    rw [show param c*w = move c 1 1 w by simp [param,move];ring,read_move]
    simp [show a.e ≤ 6*a.e by omega,show 6*a.e-a.e = 5*a.e by omega,
      show 2*(a.b:ℤ)-a.b = a.b by omega,hw k le_rfl]
  rintro w ⟨⟨z,hw⟩,_⟩
  have ht := g.late_cross (i := 6*a.e) (by omega) (y := w-scalar z) hw k
  rw [mul_sub,mul_comm _ (scalar z),read_sub,read_scale,read_sub,g.tilt_six hk,
    ← map_one scalar,read_scalar,ite_eq_right (by have := a.bp;omega),
    sub_zero,mul_zero,sub_zero] at ht
  exact ht

theorem tilted (g : Data c ep h A B) (k : ℕ) :
    entry ((c.y 4-1)*(1+c.y 5)) (4*a.e) (2*a.b) k = (2-rate h)*X c k := by
  have hv := g.band.2.1
  rw [g.limit] at hv
  have ht := g.late_cross (i := 4*a.e) le_rfl hv k
  rw [mul_sub,mul_comm _ (scalar _),read_sub,read_scale,sub_eq_zero] at ht
  rw [mul_add,mul_one,entry_add,ht,read_sub,← map_one scalar,read_scalar,
    ite_eq_right (by have := a.bp;omega),sub_zero,X]
  ring

theorem tail_good (g : Data c ep h A B) : Good (ground a.bp) (tail c) := by
  have hr := g.givenAt.regular
  have hn := hr.usual 2 (by decide) (by decide)
  have hp := ((tick c (ground a.bp)).shift a.e).good
  have hi : Good (ground a.bp) (c.y 35) := by
    rw [profile c (by decide : 25 ≤ 35) (z := u.d.profiles.I₂) (ActiveClock.taylor_const _ _)]
    exact .const _
  exact (((Good.num 24).mul hn).mul ((Good.one.add hr.x).mul (hr.v.sub .one))).sub
    ((Good.num 12).mul (((((Good.num 8).neg.mul hp).mul hr.spin).sub
      (((Good.num 2).mul hi).mul (hp.pow 2))).add (((Good.num 7).mul hn).mul (hp.pow 4))))

theorem source_read (g : Data c ep h A B) (k : ℕ) :
    entry (mSource c (incl a A) (incl a B)) (6*a.e) (2*a.b) k =
      -24*incl a u.N*incl a A*((2-rate h)*X c k) - 96*incl a A*T c k := by
  have hb := a.bp
  have he := a.ep
  have hz : entry (c.y 35) (2*a.e) 0 k = 0 := by
    rw [profile c (by decide : 25 ≤ 35) (z := u.d.profiles.I₂) (ActiveClock.taylor_const _ _),
      read_scalar,ite_eq_right (by omega)]
  have hs : entry (tail c) (4*a.e) (2*a.b-4*a.b) k = 0 :=
    Fits.out g.tail_good (by change ¬(0:ℤ) ≤ 2*a.b-4*a.b;omega) k
  simp only [mSource,entry_add,read_scale,read_move,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    one_mul,zero_mul,sub_zero,ite_eq_left (show 2*a.e ≤ 6*a.e by omega),
    ite_eq_left (show 3*a.e ≤ 6*a.e by omega),ite_eq_left (show 4*a.e ≤ 6*a.e by omega),
    ite_eq_left (le_refl _),show 6*a.e-2*a.e = 4*a.e by omega,
    show 6*a.e-3*a.e = 3*a.e by omega,show 6*a.e-4*a.e = 2*a.e by omega,
    show 2*(a.b:ℤ)-a.b = a.b by omega,sub_self,hz,hs,g.tilted]
  rw [← map_one scalar,read_scalar,ite_eq_right (by omega),T]
  ring

end Data

end
end QS.ClockExclusion.ClockSquare
