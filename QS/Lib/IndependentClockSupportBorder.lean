module

public import QS.Lib.IndependentClockSupportDirect
import Mathlib.Tactic.Ring

/-! The two pieces not covered by the direct filter. The opposite
amplitudes have higher order here. At order two they must be retained. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World)
open Site Site.Fibre Site.Fibre.Watch Cert RowLift PressurePlace PressurePlace.Face
open Harmonic (inputs first second third part row)

noncomputable section

def jetsOnly : Formula → Bool
  | .c _ => true
  | .x i => decide (4 ≤ i ∧ i < 19)
  | .add lhs rhs | .mul lhs rhs => jetsOnly lhs && jetsOnly rhs

variable {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a}

theorem Given.factor (g : Given c ep) (F : Formula) (h : jetsOnly F = true) :
    Near baseProbe (F.val c.y) (F.val (anchor a ep)) := by
  induction F with
  | c z => simpa only [Formula.val,map_intCast] using Near.const baseProbe (z:M)
  | x i =>
    have hv := of_decide_eq_true (p := 4 ≤ i ∧ i < 19) h
    have hb := a.bp
    exact (g.jets i hv.1 hv.2).mono (by
      intro j m he; change 1 ≤ m; unfold allowed at he;omega)
  | add v w ih ig =>
    rw [jetsOnly,Bool.and_eq_true] at h
    exact (ih h.1).add (ig h.2)
  | mul v w ih ig =>
    rw [jetsOnly,Bool.and_eq_true] at h
    exact (ih h.1).mul (ig h.2)

def slice (c : Chart a) (d : ℤ) (q : CPoly) :=
  row (c.t*PowerSeries.X^a.e) (inputs c.y) d q

theorem Given.first_border (g : Given c ep) {A B : M}
    (ha : c.y 19 = scalar A*c.φ f.back) (hb : c.y 20 = scalar B*c.t) :
    let L := tiltResponse a ep*A
    Single a.b (2*a.e) (slice c 2 (part first 2 1 jet_M_0))
      (6*incl a u.N^3*L*Harmonic.mFactor.val (anchor a ep)) ∧
    Single a.b (2*a.e) (slice c 4 (part first 4 1 jet_N_0))
      (24*incl a (orientation f.r)*incl a u.N^4*L*Harmonic.nFactor.val (anchor a ep)) := by
  have ht := (Single.tick c).bound
  have ht' := tick c (ground a.bp)
  have ho : Single a.b a.e (c.y 20*c.t) 0 := by
    rw [hb,mul_assoc]
    exact .zero (Fits.scale (Fits.product ht ht'
      (fun _ _ _ _ h₁ h₂ =>
        lt_of_le_of_lt h₁ (lt_add_of_pos_right _ (show (0:ℤ) < _ from h₂)))) B)
  have hx : Near baseProbe (c.y 4) 1 := by rw [Near,map_one];exact g.positive.1
  have hh : Single a.b a.e (Harmonic.pair.val c.y*c.t) (tiltResponse a ep*A) := by
    have he := (g.tilt_single.mul (Near.const baseProbe A)).add (ho.left (hx.add (.one _)))
    rw [mul_zero,add_zero] at he
    simp only [Harmonic.pair,Harmonic.up,Harmonic.down,Harmonic.X,Edge.sum,Edge.prod,Formula.val,
      Int.cast_neg,Int.cast_one,ha,← sub_eq_add_neg]
    rw [add_mul,mul_assoc,mul_assoc (scalar A),back_tick,mul_one,mul_assoc (c.y 4+1)]
    exact he
  have hn := Near.const baseProbe (incl a u.N)
  have hj := Near.const baseProbe (incl a (orientation f.r))
  dsimp only
  constructor
  · rw [slice,Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.m_first]
    simp only [Harmonic.mFirst,Harmonic.n,Edge.prod,Formula.val,val_power,Int.cast_ofNat,y2,
      show (1:ℤ).toNat = 1 by decide,pow_one]
    have hm := hh.mul (g.factor Harmonic.mFactor (by decide))
    rw [two_mul]
    convert (hm.left ((Near.num _ 6).mul (hn.pow 3))).shift a.e using 1 <;> ring
  rw [slice,Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.n_first]
  simp only [Harmonic.nFirst,Harmonic.n,Harmonic.j,Edge.prod,Formula.val,val_power,Int.cast_ofNat,
    y2,y0,show (1:ℤ).toNat = 1 by decide,pow_one]
  have hm := hh.mul (g.factor Harmonic.nFactor (by decide))
  rw [two_mul]
  convert (hm.left (((Near.num _ 24).mul hj).mul (hn.pow 4))).shift a.e using 1 <;> ring

theorem Given.second_border (g : Given c ep) {A B : M}
    (ha : c.y 21 = scalar A*c.φ f.back^2) (hb : c.y 22 = scalar B*c.t^2) :
    let L := tiltResponse a ep*A
    Single a.b (3*a.e) (slice c 2 (part second 2 2 jet_M_0))
      (24*incl a u.N^3*L*(1-incl a ep.speed+1)) ∧
    Single a.b (3*a.e) (slice c 4 (part second 4 2 jet_N_0))
      (96*incl a (orientation f.r)*incl a u.N^4*L*(Harmonic.beta (-3)).val (anchor a ep)) := by
  have ht := (Single.tick c).bound
  have ht' := tick c (ground a.bp)
  have ho : Single a.b a.e (c.y 22*c.t^2) 0 := by
    rw [hb,mul_assoc,sq]
    exact .zero (Fits.scale (Fits.product (ht.mul ht.good) (ht'.mul ht'.good)
      (fun _ _ _ _ h₁ h₂ =>
        lt_of_le_of_lt h₁ (lt_add_of_pos_right _ (show (0:ℤ) < _ from h₂)))) B)
  have hx : Near baseProbe (c.y 4) 1 := by rw [Near,map_one];exact g.positive.1
  have hv : Near baseProbe (c.y 5) (1-incl a ep.speed) := g.positive.2.1
  have hg : Near baseProbe (c.y 21*c.t^2) A := by
    rw [ha,mul_assoc,← mul_pow,back_tick,one_pow,mul_one];exact .const _ _
  have hh := g.tilt_single.mul hg
  have ho' := ho.left (hx.add (.one _))
  have hn := Near.const baseProbe (incl a u.N)
  have hj := Near.const baseProbe (incl a (orientation f.r))
  dsimp only
  rw [show 3*a.e = a.e + a.e*2 by omega]
  constructor
  · have hm := (hh.mul (hv.add (.one _))).sub (ho'.mul (hv.sub (.one _)))
    rw [mul_zero,zero_mul,sub_zero] at hm
    rw [slice,Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.m_second]
    simp only [Harmonic.mSecond,Harmonic.n,Harmonic.X,Harmonic.up,Harmonic.down,Harmonic.U,
      Edge.sum,Edge.prod,Formula.val,val_power,Int.cast_ofNat,Int.cast_one,Int.cast_neg,y2,
      show (2:ℤ).toNat = 2 by decide]
    convert (hm.left ((Near.num _ 24).mul (hn.pow 3))).shift (a.e*2) using 1
    rw [pow_mul]
    all_goals ring
  have hm := (hh.mul (g.factor (Harmonic.beta (-3)) (by decide))).sub
    (ho'.mul (g.factor (Harmonic.beta 3) (by decide)))
  rw [mul_zero,zero_mul,sub_zero] at hm
  rw [slice,Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.n_second]
  simp only [Harmonic.nSecond,Harmonic.n,Harmonic.j,Harmonic.X,Harmonic.up,Harmonic.down,
    Edge.sum,Edge.prod,Formula.val,val_power,Int.cast_ofNat,Int.cast_one,Int.cast_neg,y2,y0,
    show (2:ℤ).toNat = 2 by decide]
  convert (hm.left (((Near.num _ 96).mul hj).mul (hn.pow 4))).shift (a.e*2) using 1
  rw [pow_mul]
  all_goals ring

end
end QS.ClockExclusion.Support
