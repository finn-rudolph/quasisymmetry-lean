module

public import QS.Lib.ClockCurveBranchUse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Scale by the signed clock h = -1/(rz). No root of the clock is
needed at order two. At nonintegral s the unused coefficient of h²
is killed before reading the coefficient of the test element e. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField

noncomputable section

variable {u : Curve} {w : EndPlace u} {r L t : ℂ}

theorem clock_ne (u : Curve) (hr : r ≠ 0) : clock u r ≠ 0 :=
  inv_ne_zero (mul_ne_zero ((map_ne_zero c).mpr (neg_ne_zero.mpr hr)) u.nz)

theorem clock_mem (u : Curve) (r : ℂ) : clock u r ∈ adjoin ℂ {u.z} :=
  inv_mem (mul_mem (C_mem _ _) (mem_adjoin_simple_self _ _))

theorem clock_E (u : Curve) (r : ℂ) : clock u r ∈ u.E :=
  u.mem_E.mpr (algebraic_of_mem (clock_mem u r))

theorem clock_z (u : Curve) (hr : r ≠ 0) : clock u r*u.z = c (-1/r) := by
  have hn := (map_ne_zero c).mpr hr
  have hz := u.nz
  rw [clock,map_neg,map_div₀,map_neg,map_one]
  field_simp

theorem clock_order (w : EndPlace u) (hr : r ≠ 0) : w.o (clock u r) = -w.o u.z := by
  have hn := (map_ne_zero c).mpr (neg_ne_zero.mpr hr)
  rw [clock,w.law.inv (mul_ne_zero hn u.nz),w.law.mul _ _ hn u.nz,w.ord_c hn,zero_add]

theorem clock_D (u : Curve) (hr : r ≠ 0) : derivative ℂ (clock u r) = c (rate u)*clock u r := by
  have hn := (map_ne_zero c).mpr (neg_ne_zero.mpr hr)
  have hz := u.nz
  rw [clock,derivative_inv (mul_ne_zero hn hz),derivative_mul,derivative_C,u.Dz,
    rate,neg_mul Complex.I u.n,map_neg c (Complex.I*u.n)]
  field_simp
  ring

def basis (w : EndPlace u) (hr : r ≠ 0) (a : ℂ) : Base w where
  h := clock u r
  m := c a*u.eta
  hn := clock_ne u hr
  ho := clock_order w hr
  mo := by
    by_cases hn : a = 0
    · left; rw [hn,map_zero,zero_mul]
    right
    rw [w.law.mul _ _ ((map_ne_zero c).mpr hn) u.eta_ne,w.trivial _ hn,clock_order w hr]
    linarith [eta_order w]
  hm := clock_E u r
  mm := mul_mem (C_mem _ _) u.eta_mem
  dh := clock_D u hr
  dm := by
    have hh : derivative ℂ u.eta = c (Complex.I*((-3*u.d.profiles.n/2:ℝ):ℂ))*u.eta :=
      derivative_taylorLaurent_clock _
    rw [derivative_mul,derivative_C,hh,show Complex.I*((-3*u.d.profiles.n/2:ℝ):ℂ) =
      rate u*(3/2) by unfold rate Curve.n; push_cast; ring]
    ring

namespace Base

variable (B : Base w)

def square : Layer B where
  e := B.h^2
  ne := pow_ne_zero _ B.hn
  em := pow_mem B.hm _
  lo := by rw [w.law.pow B.hn]; push_cast; linarith [B.pos]
  hi := by rw [w.law.pow B.hn]; push_cast; linarith [B.pos]
  δ := 1
  χ := 0
  quad := Or.inr ⟨rfl,rfl⟩
  cross := by
    rw [map_zero,zero_mul,sub_zero]
    rcases B.mo with he|he
    · left; rw [he,mul_zero]
    by_cases hn : B.m = 0
    · left; rw [hn,mul_zero]
    right
    rw [w.law.pow B.hn,w.law.mul _ _ B.hn hn]
    push_cast
    linarith [B.pos]

theorem s2 : B.square.s = 2 := by
  change ((-(w.o (B.h^2)/w.o u.z):ℚ):ℂ) = 2
  rw [w.law.pow B.hn,B.ho]
  push_cast
  have hn : (w.o u.z:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr w.pole.ne
  field_simp

def fifth (hn : B.m ≠ 0) : Layer B where
  e := B.h*B.m
  ne := mul_ne_zero B.hn hn
  em := mul_mem B.hm B.mm
  lo := by rw [w.law.mul _ _ B.hn hn,B.mo.resolve_left hn]; linarith [B.pos]
  hi := by rw [w.law.mul _ _ B.hn hn,B.mo.resolve_left hn]; linarith
  δ := 0
  χ := 1
  quad := Or.inl ⟨rfl,by rw [w.law.mul _ _ B.hn hn,B.mo.resolve_left hn]; linarith [B.pos]⟩
  cross := by left; rw [map_one,one_mul,sub_self]

theorem s5 (hn : B.m ≠ 0) : (B.fifth hn).s = 5/2 := by
  change ((-(w.o (B.h*B.m)/w.o u.z):ℚ):ℂ) = 5/2
  rw [w.law.mul _ _ B.hn hn,B.mo.resolve_left hn,B.ho]
  push_cast
  have hz : (w.o u.z:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr w.pole.ne
  field_simp
  ring

end Base

structure Frame {u : Curve} {w : EndPlace u} (B : Base w) (t r L : ℂ) : Prop where
  phase : B.h = clock u r
  coeff : u.Coeff r L
  spin : t^2 = u.g

variable {B : Base w}

def rx (B : Base w) := u.x - (c (rate u)+c (2*rate u)*B.h)
def rk (B : Base w) (t L : ℂ) :=
  u.k*B.h - (c (t/u.n) + c (-L*(t/u.n))*B.h + c (t/u.n)*B.m)
def ry (B : Base w) (L : ℂ) :=
  u.Y*B.h - (c (u.g/u.n) + c ((2-2*L)*(u.g/u.n))*B.h + c (4*(u.g/u.n))*B.m)

def point (l : Layer B) (t r L x k y : ℂ) : Point :=
  ⟨u,t,r,L,x,k,y,l.s,l.δ,l.χ⟩

theorem rx_mem (B : Base w) : rx B ∈ u.E :=
  sub_mem u.state.2.2.2.1 (add_mem (C_mem _ _) (mul_mem (C_mem _ _) B.hm))

theorem rk_mem (B : Base w) (t L : ℂ) : rk B t L ∈ u.E :=
  sub_mem (mul_mem u.state.1 B.hm) (add_mem (add_mem (C_mem _ _)
    (mul_mem (C_mem _ _) B.hm)) (mul_mem (C_mem _ _) B.mm))

theorem ry_mem (B : Base w) (L : ℂ) : ry B L ∈ u.E :=
  sub_mem (mul_mem u.state.2.2.2.2.2 B.hm) (add_mem (add_mem (C_mem _ _)
    (mul_mem (C_mem _ _) B.hm)) (mul_mem (C_mem _ _) B.mm))

theorem residue {x e : Ser} (he : e ∈ u.E) (hn : e ≠ 0)
    (hm : x ∈ u.E) (hx : OrdGe w.o x (w.o e)) :
    ∃ a : ℂ, Higher w.o (x-c a*e) (w.o e) := by
  have hr : x/e ∈ w.reg := by
    by_cases hz : x = 0
    · rw [hz,zero_div]; exact w.reg.zero_mem
    exact Or.inr (by rw [w.law.div hz hn]; exact sub_nonneg.mpr (hx.resolve_left hz))
  obtain ⟨a,ha⟩ := w.residue (u.mem_E.mp (div_mem hm he)) hr u.nz w.pole.ne
  refine ⟨a,?_⟩
  have hh := Higher.mul_ge ha w.law (OrdGe.of_eq (rfl : w.o e = _))
  rwa [sub_mul,div_mul_cancel₀ _ hn,zero_add] at hh

theorem Frame.nt (h : Frame B t r L) : t ≠ 0 :=
  fun he => h.coeff.ng (by rw [← h.spin,he]; ring)

theorem Frame.read (h : Frame B t r L) (l : Layer B)
    {a b d : ℂ} (ha : l.Tail (rx B-c a*l.e))
    (hb : l.Tail (rk B t L-c b*l.e)) (hd : l.Tail (ry B L-c d*l.e)) :
    Has (point l t r L (a/rate u) (b/(t/u.n)) (d/(u.g/u.n))) l := by
  refine ⟨h.phase,h.coeff,h.spin,rfl,rfl,rfl,?_,?_,?_⟩
  · simp only [point,Layer.J,mul_div_cancel₀ _ (div_ne_zero h.nt u.nn)]
    rwa [rk,sub_sub] at hb
  · simp only [point,Layer.J,mul_div_cancel₀ _ (div_ne_zero h.coeff.ng u.nn)]
    rwa [ry,sub_sub] at hd
  · have hn := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn
    simp only [point,Layer.J,map_zero,zero_mul,add_zero,
      mul_div_cancel₀ _ (show rate u ≠ 0 from hn)]
    rwa [rx,sub_sub] at ha

end
end QS.ClockCurve.Curve.Branch
