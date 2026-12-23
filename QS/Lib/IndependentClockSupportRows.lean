module

public import QS.Lib.IndependentClockSupportInputs
public import QS.Lib.IndependentClockExclusionStationEnd
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring

/-! Reduction to the homogeneous equations. The two leading harmonics
must be simplified before taking a coefficient, even at order zero. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Site Site.Fibre Site.Fibre.Watch PressurePlace PressurePlace.Face Cert RowLift
open Harmonic (row part first second inputs)

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M] [CharZero M]
  {a : p.Pair M} {c : Chart a} {w : Window a.b}

def shift (a : p.Pair M) := incl a (paired (f := f))
def pressure (a : p.Pair M) := incl a (u.d₀-3*orientation f.r*u.B₁₁)
def cubicProfile (a : p.Pair M) := incl a (u.C₃₀-u.C₁₂+orientation f.r*u.C₂₁)

theorem profiles (c : Chart a) : Core.E.val c.y = scalar (shift a) ∧
    Core.r.val c.y = scalar (pressure a) ∧ Core.F.val c.y = scalar (cubicProfile a) := by
  have b := profile c (by decide : 25 ≤ 25) (z := u.d.profiles.b 2 0) (ActiveClock.taylor_const _ _)
  have d := profile c (by decide : 25 ≤ 26) (z := u.B₁₁) (ActiveClock.taylor_const _ _)
  have g := profile c (by decide : 25 ≤ 27) (z := u.d.profiles.b 0 2) (ActiveClock.taylor_const _ _)
  have j := profile c (by decide : 25 ≤ 28) (z := u.C₃₀) (ActiveClock.taylor_const _ _)
  have k := profile c (by decide : 25 ≤ 29) (z := u.C₂₁) (ActiveClock.taylor_const _ _)
  have l := profile c (by decide : 25 ≤ 30) (z := u.C₁₂) (ActiveClock.taylor_const _ _)
  have r := profile c (by decide : 25 ≤ 37) (z := u.d.profiles.pp) (ActiveClock.taylor_const _ _)
  simp only [Core.E,Core.r,Core.F,Core.B,Formula.val,Edge.sum,Edge.prod,shift,pressure,cubicProfile,
    paired,Site.offset,Site.d₀,y0,b,d,g,j,k,l,r,map_sub,map_mul,map_add,map_ofNat]
  push_cast
  exact ⟨by ring,by ring,by ring⟩

theorem Regular.leading₁ (h : Regular c w) (hx : Small w (c.y 4-1)) :
    Small w (row (c.t*PowerSeries.X^a.e) (inputs c.y) 2 (part first 2 1 jet_M_0)) := by
  have hn := h.usual 2 (by decide) (by decide)
  have hv := h.jet 1 (by decide)
  have hw := h.jet 2 (by decide)
  have hg : Good w (Harmonic.mFactor.val c.y) := by
    simp only [Harmonic.mFactor,Edge.sum,Edge.prod,Harmonic.T,Harmonic.U,Harmonic.V,
      Harmonic.W,Harmonic.X,Formula.val,Int.cast_ofNat,Int.cast_neg]
    exact ((Good.num 2).mul (h.spin.mul (h.v.mul h.x))).add
      (h.spin.add (((Good.num 4).mul (h.v.mul hv)).add
        ((hv.mul h.x).add ((Good.num 2).neg.mul hw))))
  obtain ⟨A,B,ha,hb⟩ := first_modes c
  have ht := tick c w
  have hs : Small w (Harmonic.pair.val c.y * c.t) := by
    simp only [Harmonic.pair,Harmonic.down,Harmonic.up,Harmonic.X,Edge.sum,Edge.prod,
      Formula.val,Int.cast_one,Int.cast_neg,ha,hb,← sub_eq_add_neg,add_mul,mul_assoc,back_tick,mul_one]
    rw [← add_mul]
    exact (hx.mul (.const _)).add (((ht.mul ht.good).left (.const _)).left (h.x.add .one))
  rw [Harmonic.single_part, Harmonic.read _ (signs c).1 (signs c).2 Harmonic.m_first]
  simp only [Harmonic.mFirst,Harmonic.n,Edge.prod,Formula.val,val_power,Int.cast_ofNat,
    show (1:ℤ).toNat = 1 by decide,pow_one]
  convert (((hs.mul hg).left (hn.pow 3)).left (Good.num 6)).shift a.e using 1
  ring

theorem Regular.leading₂ (h : Regular c w) (hx : Small w (c.y 4-1)) :
    Small w (row (c.t*PowerSeries.X^a.e) (inputs c.y) 2 (part second 2 2 jet_M_0)) := by
  have hn := h.usual 2 (by decide) (by decide)
  obtain ⟨A,B,ha,hb⟩ := second_modes c
  have ht := tick c w
  have hs : Small w (c.y 22*c.t^2) := by
    rw [hb,mul_assoc,sq]
    exact ((ht.mul ht.good).mul (ht.good.mul ht.good)).left (.const _)
  have hg : Good w (c.y 21*c.t^2) := by
    rw [ha,mul_assoc,← mul_pow,back_tick,one_pow,mul_one];exact .const _
  rw [Harmonic.single_part,Harmonic.read _ (signs c).1 (signs c).2 Harmonic.m_second]
  simp only [Harmonic.mSecond,Harmonic.n,Harmonic.down,Harmonic.up,Harmonic.X,Harmonic.U,
    Edge.prod,Edge.sum,Formula.val,val_power,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    show (2:ℤ).toNat = 2 by decide]
  have he := ((hx.mul hg).mul (h.v.add .one)).sub
    ((hs.left (h.x.add .one)).mul (h.v.sub .one))
  convert ((he.left (hn.pow 3)).left (Good.num 24)).shift (a.e*2) using 1
  rw [pow_mul]
  ring

/-- Drop the unforced profile factor only after removing both leading terms. -/
theorem Regular.face (h : Regular c w) (hx : Small w (c.y 4-1))
    {d l : ℤ} {q : CPoly} {F : Formula} (hl : 1 ≤ l) (hs : Harmonic.Support d l q)
    (hc : Core.matchesFace (Fibre.face d q) F = true)
    (he : row (c.t*PowerSeries.X^a.e) (inputs c.y) d q = 0)
    (h₁ : Small w (row (c.t*PowerSeries.X^a.e) (inputs c.y) d (part first d 1 q)))
    (h₂ : Small w (row (c.t*PowerSeries.X^a.e) (inputs c.y) d (part second d 2 q))) :
    Small w (F.val c.y) := by
  have hh := strip (tick c w) (h.compare hx) hl hs a.e
  dsimp only at hh
  rw [he,Core.read _ (signs c).1 (signs c).2 hc,y2,← map_pow,← map_neg] at hh
  have hz : incl a u.N ≠ 0 := (map_ne_zero_iff _ (incl a).injective).mpr u.N_ne
  have hy := ((Small.zero.sub hh).sub h₂).sub h₁
  refine Fits.unscale (P := w.J) (x := F.val c.y) (z := -(incl a u.N)^2) ?_ (neg_ne_zero.mpr (pow_ne_zero _ hz))
  unfold Small at hy
  convert hy using 1
  ring

theorem no_border {q : CPoly} {d : ℤ} (h : Harmonic.Support d 2 q) :
    part first d 1 q = [] ∧ part second d 2 q = [] := by
  constructor <;> apply List.filter_eq_nil_iff.mpr <;> intro v hv <;>
    have hz := h v hv <;> unfold Harmonic.shape at hz <;>
    simp only [Bool.and_eq_true,decide_eq_true_eq] <;> omega

theorem Regular.unforced (h : Regular c w) (hx : Small w (c.y 4-1))
    {d : ℤ} {q : CPoly} {F : Formula} (hs : Harmonic.Support d 2 q)
    (hc : Core.matchesFace (Fibre.face d q) F = true)
    (he : row (c.t*PowerSeries.X^a.e) (inputs c.y) d q = 0) : Small w (F.val c.y) := by
  have ht := no_border hs
  apply h.face hx (by decide : (1:ℤ) ≤ 2) hs hc he
  · rw [ht.1]; exact Small.zero
  rw [ht.2]; exact Small.zero

structure Rows (c : Chart a) (w : Window a.b) : Prop where
  q : Small w (Core.q (scalar (shift a)) (c.y 5) (c.y 6)
    (c.y 12^2) (c.y 12*c.y 13) (c.y 12*c.y 14) (c.y 13^2))
  curl : Small w (Core.c (scalar (shift a)) (c.y 5) (c.y 6) (c.y 12) (c.y 13) (c.y 14))
  m : Small w (Core.m (scalar (shift a)) (scalar (pressure a)) (scalar (cubicProfile a))
    (c.y 5) (c.y 6) (c.y 12^2) (c.y 12*c.y 13) (c.y 12*c.y 14) (c.y 13^2))

theorem Regular.rows (h : Regular c w) (hx : Small w (c.y 4-1)) : Rows c w := by
  have eq := f.system_of_map c.φ c.D c.chain
  rw [c.param,← c.tick] at eq
  have hq := h.unforced hx Harmonic.q_support Core.check_q eq.q
  have hc := h.unforced hx Harmonic.c_support Core.check_c eq.c
  have hm := h.face hx le_rfl Harmonic.m_support Core.check_m eq.m
    (h.leading₁ hx) (h.leading₂ hx)
  obtain ⟨hE,hr,hF⟩ := profiles c
  rw [Core.val_q,hE] at hq
  rw [Core.val_c,hE] at hc
  rw [Core.val_m,hE,hr,hF] at hm
  exact ⟨hq,hc,hm⟩

end
end QS.ClockExclusion.Support
