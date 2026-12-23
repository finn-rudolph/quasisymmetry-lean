module

public import QS.Lib.ClockCurveBranchMiddle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Fix the amplitude of the exact 3/2 eigenfunction so that the
curvature coefficient is one. The cancellation hypothesis gives four
for the spin, with no division by an oscillator amplitude. -/

public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField

variable {u : Curve} {w : EndPlace u} {r L t b d j : ℂ} {B : Base w}
variable (h : Frame B t r L) (he : Expansion w r L t)
include h he

theorem Frame.kh_first : w.small (u.k*B.h-c (t/u.n)) := by
  have hh : w.small B.h := Or.inr B.pos
  have hn := u.cn
  have ht := hh.mul (w.div_const he.regspeed u.n)
  unfold Place.small at *
  convert ht using 1
  simp only [map_div₀,map_mul]
  field_simp
  linear_combination -c t*h.clock_mul

theorem Frame.transport (f : Fraction w) (hj : w.small (f.e/u.eta-c j))
    {x : Ser} (ha : w.small (x/f.e-c b)) :
    Higher w.o (x*(u.k*B.h)-c (b*j*(t/u.n))*u.eta) (w.o u.eta) := by
  have hh := w.reg.add_mem hj.regular (w.const j)
  rw [sub_add_cancel] at hh
  have h₀ := ((ha.mul hh).add (hj.mul (w.const b))).mul (h.kh he)
  have h₁ := h₀.add ((h.kh_first he).mul (w.const (b*j)))
  have ht := Higher.mul_ge h₁ w.law (OrdGe.of_eq (rfl : w.o u.eta = _))
  rw [zero_add] at ht
  convert ht using 1
  rw [map_mul c (b*j),map_mul]
  have hn := f.nz
  have hm := u.eta_ne
  field_simp
  ring

omit h he in
theorem ratio_nonzero (f : Fraction w) (hs : f.order = 3/2)
    (hj : w.small (f.e/u.eta-c j)) : j ≠ 0 := by
  intro hz
  rw [hz,map_zero,sub_zero] at hj
  have hh := hj.resolve_left (div_ne_zero f.nz u.eta_ne)
  rw [w.law.div f.nz u.eta_ne,Fraction.eta_eq hs,sub_self] at hh
  exact lt_irrefl _ hh

theorem Frame.seed_k (f : Fraction w) (hj : w.small (f.e/u.eta-c j))
    (hz : w.small ((u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k)/f.e-c d))
    (hm : B.m = c (r*d*j*(t/u.n))*u.eta) :
    Higher w.o (rk B t L) (w.o u.eta) := by
  have hh := (h.transport he f hj hz).mul_ge w.law (w.mem.mp (w.const (t*r/u.n)))
  rw [add_zero] at hh
  convert hh using 1
  rw [rk,hm]
  simp only [map_mul,map_div₀,map_neg]
  have hn := u.cn
  have ht := (map_ne_zero c).mpr h.nt
  have hr := (map_ne_zero c).mpr h.coeff.nr
  have hk := u.nk
  field_simp
  linear_combination -c u.n*c t*h.clock_mul

omit h he in
theorem half_ratio (hn : u.n ≠ 0) (ht : t ≠ 0) (hg : t^2 = -1/4)
    (ha : 2*(t^2+1)*u.n*(t*r)*d + 2*u.n^2*t*b = 0) :
    u.n*b = 3*t^2*r*d := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hn) ht)
  linear_combination ha - 8*u.n*t*r*d*hg

theorem Frame.seed_y (f : Fraction w) (hj : w.small (f.e/u.eta-c j))
    (hy : w.small ((u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k)/f.e-c b))
    (hm : B.m = c (r*d*j*(t/u.n))*u.eta) (hk : Higher w.o (rk B t L) (w.o u.eta))
    (hb : u.n*b = 3*t^2*r*d) :
    Higher w.o (ry B L) (w.o u.eta) := by
  have hh := hk.mul_ge w.law (w.mem.mp (w.const t))
  rw [add_zero] at hh
  convert hh.add w.law (h.transport he f hj hy) using 1
  have h₀ : b = 3*t^2*r*d/u.n := (eq_div_iff u.nn).mpr ((mul_comm _ _).trans hb)
  rw [ry,rk,hm,h₀,← h.spin]
  simp only [map_mul,map_div₀,map_neg,map_pow,map_sub,map_ofNat]
  have hn := u.cn
  have h₁ := u.nk
  field_simp
  ring

omit h in
theorem lift_seed (checks : Check.Guards) (hc : u.Coeff r L) (hg : u.g = -1/4)
    (f : Fraction w) (hs : f.order = 3/2) (hd : d ≠ 0)
    (hy : w.small ((u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k)/f.e-c b))
    (hz : w.small ((u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k)/f.e-c d))
    (ha : 2*(t^2+1)*u.n*(t*r)*d + 2*u.n^2*t*b = 0) :
    ∃ (B : Base w) (hm : B.m ≠ 0) (x k y : ℂ),
      Has (point (B.fifth hm) t r L x k y) (B.fifth hm) := by
  obtain ⟨j,hj⟩ := Fraction.ratio hs
  let B := basis w hc.nr (r*d*j*(t/u.n))
  have h : Frame B t r L := ⟨rfl,hc,he.spin⟩
  have hm : B.m ≠ 0 := mul_ne_zero ((map_ne_zero c).mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hc.nr hd) (ratio_nonzero f hs hj)) (div_ne_zero h.nt u.nn))) u.eta_ne
  have hk := h.seed_k he f hj hz rfl
  have hY := h.seed_y he f hj hy rfl hk (half_ratio u.nn h.nt (he.spin.trans hg) ha)
  have hη : w.o u.eta = 3/2*w.o B.h := by rw [B.ho]; linarith [eta_order w]
  rw [hη] at hk hY
  have hX : Higher w.o (rx B) (3/2*w.o B.h) := Higher.of_ge (h.x_bound he)
    (by rw [w.law.pow B.hn]; push_cast; linarith [B.pos])
  have h₂ : w.o (B.h^2) = 2*w.o B.h := by rw [w.law.pow B.hn]; push_cast; rfl
  have step := h.raise checks hg 0 0 0 (α := 3/2*w.o B.h) (β := w.o (B.h^2)) le_rfl
    (by rw [h₂]; linarith [B.pos]) (Or.inl ⟨rfl,rfl,rfl,h₂.le⟩)
  simp only [map_zero,zero_mul,sub_zero] at step
  obtain ⟨ha,hb,hd⟩ := step hX hk hY
  obtain ⟨a,ha⟩ := residue (pow_mem B.hm 2) (pow_ne_zero _ B.hn) (rx_mem B) ha
  obtain ⟨b,hb⟩ := residue (pow_mem B.hm 2) (pow_ne_zero _ B.hn) (rk_mem B t L) hb
  obtain ⟨d,hd⟩ := residue (pow_mem B.hm 2) (pow_ne_zero _ B.hn) (ry_mem B L) hd
  let l := B.fifth hm
  obtain ⟨ha,hb,hd⟩ := h.raise checks hg a b d (α := w.o (B.h^2)) (by rw [h₂]; linarith [B.pos]) l.hi (Or.inr h₂.ge) ha hb hd
  have hl : 2*w.o B.h < w.o l.e := by
    change 2*w.o B.h < w.o (B.h*B.m)
    rw [w.law.mul _ _ B.hn hm,B.mo.resolve_left hm]
    linarith [B.pos]
  obtain ⟨_,hx,_⟩ := read_after l (rx_mem B) (Or.inr hl) ha
  obtain ⟨_,hk',_⟩ := read_after l (rk_mem B t L) (Or.inr hl) hb
  obtain ⟨_,hy',_⟩ := read_after l (ry_mem B L) (Or.inr hl) hd
  exact ⟨B,hm,_,_,_,h.read l hx hk' hy'⟩

end QS.ClockCurve.Curve.Branch
