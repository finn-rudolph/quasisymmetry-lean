module

public import QS.Lib.ClockCurveExclusionWindow
public import QS.Lib.ClockCurveExclusionRefine
public import QS.Lib.ClockCurveExclusionPrincipal
public import QS.Lib.ClockCurveExclusionJetModes
public import QS.Lib.ClockCurveExclusionFraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! First variation of normalized derivatives. The derivative of
the unknown integral term stays in that term modulo the error. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Fraction

open TaylorField LaurentSeries ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} (f : Fraction w)

def window : Slice.Window u where
  base := w
  keep := false
  rel := f.Has
  const := f.const
  add := Has.add
  mul _ h g := h.mul g
  step _ h := h.step
  coeffs _ h := h.coeffs

def order := -w.index f.e

def speed := -Complex.I*u.n*(f.order:ℂ)

theorem bounds (hk : w.o u.k = w.o u.z) :
    0 < f.order ∧ f.order ≠ 1 ∧ f.order < 2 := by
  rw [order, EndPlace.index,← hk,← neg_div]
  refine ⟨div_pos_of_neg_of_neg (neg_neg_of_pos f.pos) f.pole,?_,?_⟩
  · intro hi
    have hh := (div_eq_iff f.pole.ne).mp hi
    exact f.off (by linarith)
  · rw [div_lt_iff_of_neg f.pole]
    linarith [f.bound]

theorem log : w.small (derivative ℂ f.e/f.e-c f.speed) := by
  have he : f.speed = EndPlace.rate u (w.index f.e) := by
    rw [speed,order,EndPlace.rate,Rat.cast_neg]
    ring
  rw [he]
  exact w.log_near f.alg f.nz

variable {f} {x : Ser} {a b d r : ℂ}

theorem Has.D (h : f.Has x a d) (hx : x ∈ u.E)
    (hp : f.Has u.P (Complex.I*u.n) r) :
    f.Has (derivative ℂ x) 0 (f.speed*d) := by
  obtain ⟨b,j,hb⟩ := h
  refine ⟨-(b*(Complex.I*u.n)),j*(Complex.I*((-3*u.d.profiles.n/2:ℝ):ℂ)),?_⟩
  have he := w.reg.add_mem hb.regular (w.const d)
  rw [sub_add_cancel] at he
  have hh := w.D_small (div_mem (sub_mem (sub_mem (sub_mem hx (C_mem _ _))
    (div_mem (C_mem _ _) u.state.1)) (mul_mem (C_mem _ _) f.skip_mem)) f.alg) he
  have hm := ((hh.add (f.log.mul he)).add
    (hb.mul (w.const f.speed))).sub (hp.lower.mul (w.const b))
  convert hm using 1
  simp only [map_zero,map_neg,map_mul,map_sub,div_eq_mul_inv,derivative_mul,
    derivative_C,derivative_inv u.nk,derivative_inv f.nz,f.D_skip]
  rw [show derivative ℂ u.k = u.P*u.k by rw [P,div_mul_cancel₀ _ u.nk]]
  have hn := u.nk
  have ht := f.nz
  field_simp
  ring

theorem Has.iter (h : f.Has x a d) (hx : x ∈ u.E)
    (hp : f.Has u.P (Complex.I*u.n) r) :
    f.Has (derivative ℂ x+u.P*x) (Complex.I*u.n*a)
      ((Complex.I*u.n+f.speed)*d+r*a) := by
  convert (h.D hx hp).add (hp.mul h) using 1 <;> ring

theorem Has.next (h : f.Has (x/u.k) a d) (hx : x ∈ u.E)
    (hp : f.Has u.P (Complex.I*u.n) r) :
    f.Has (derivative ℂ x/u.k) (Complex.I*u.n*a)
      ((Complex.I*u.n+f.speed)*d+r*a) := by
  convert h.iter (div_mem hx u.state.1) hp using 1
  rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
  have hn := u.nk
  field_simp
  ring

end

end QS.ClockCurve.Curve.Fraction

end

/-! Select the first error of three normalized functions.
A residue suffices, even when the order is nonintegral. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

structure Residual {u : Curve} (w : EndPlace u) where
  x : Ser
  a : ℂ
  b : ℂ
  alg : x ∈ u.E
  jet : Jet w x a b

namespace Residual

variable {u : Curve} {w : EndPlace u} (z : Residual w)

def err := z.x-c z.a-c z.b/u.k
def done := z.err*u.k^2 ∈ w.reg
def score : ℚ := by
  classical
  exact if z.err = 0 then -(2*w.o u.k) else w.o z.err

theorem mem : z.err ∈ u.E :=
  sub_mem (sub_mem z.alg (C_mem _ _)) (div_mem (C_mem _ _) u.state.1)

theorem below (h : ¬z.done) : z.err ≠ 0 ∧ z.score < -(2*w.o u.k) := by
  have hn : z.err ≠ 0 := by
    intro hz
    apply h
    rw [done,hz,zero_mul]
    exact w.reg.zero_mem
  refine ⟨hn,?_⟩
  rw [score,ite_eq_right hn]
  by_contra! he
  apply h
  right
  rw [w.law.mul _ _ hn (pow_ne_zero _ u.nk),w.law.pow u.nk]
  norm_num
  linarith

theorem above (h : z.err ≠ 0) : -w.o u.k < w.o z.err := by
  have hh : w.small (z.err*u.k) := by
    rw [err,sub_mul,div_mul_cancel₀ _ u.nk]
    exact z.jet
  have he := hh.resolve_left (mul_ne_zero h u.nk)
  rw [w.law.mul _ _ h u.nk] at he
  linarith

theorem detect (hk : w.o u.k < 0) (h : z.score < -(2*w.o u.k)) :
    ∃ f : Fraction w, w.o f.e = z.score ∧ -w.o u.k < w.o f.e ∧ f.Has z.x z.a 1 := by
  have hn : z.err ≠ 0 := by
    intro hz
    rw [score,ite_eq_left hz] at h
    exact (lt_irrefl _ h)
  rw [score,ite_eq_right hn] at h ⊢
  have ha := z.above hn
  refine ⟨⟨hk,z.err,z.mem,hn,by linarith,ha.ne',h⟩,rfl,ha,?_⟩
  apply Fraction.raw (b := z.b)
  left
  change z.err/z.err-c 1 = 0
  rw [div_self hn,map_one,sub_self]

theorem coefficient (f : Fraction w) (h : w.o f.e ≤ z.score) :
    ∃ d, f.Has z.x z.a d := by
  have he : z.err/f.e ∈ w.reg := by
    by_cases hn : z.err = 0
    · rw [hn,zero_div]; exact w.reg.zero_mem
    rw [score,ite_eq_right hn] at h
    exact Or.inr (by rw [w.law.div hn f.nz]; exact sub_nonneg.mpr h)
  obtain ⟨d,hd⟩ := w.residue (u.mem_E.mp (div_mem z.mem f.alg)) he u.nz w.pole.ne
  exact ⟨d,f.raw (b := z.b) hd⟩

theorem high (h : -(2*w.o u.k) ≤ z.score) : z.done := by
  by_contra hd
  exact (not_lt_of_ge h) (z.below hd).2

theorem first (x y : Residual w) (hk : w.o u.k < 0)
    (hd : ¬(z.done ∧ x.done ∧ y.done)) :
    ∃ (f : Fraction w) (a b d : ℂ), -w.o u.k < w.o f.e ∧
      f.Has z.x z.a a ∧ f.Has x.x x.a b ∧ f.Has y.x y.a d ∧
      (a = 1 ∨ b = 1 ∨ d = 1) := by
  let s := min z.score (min x.score y.score)
  have hs : s < -(2*w.o u.k) := by
    by_contra! h
    obtain ⟨h₁,h₂,h₃⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp h
    exact hd ⟨z.high h₁,x.high h₂,y.high h₃⟩
  have hz : s ≤ z.score := min_le_left _ _
  have hx : s ≤ x.score := (min_le_right _ _).trans (min_le_left _ _)
  have hy : s ≤ y.score := (min_le_right _ _).trans (min_le_right _ _)
  rcases min_choice z.score (min x.score y.score) with he | he
  · obtain ⟨f,hf,h₀,h₁⟩ := z.detect hk (he ▸ hs)
    obtain ⟨b,h₂⟩ := x.coefficient f (by rw [hf,← he]; exact hx)
    obtain ⟨d,h₃⟩ := y.coefficient f (by rw [hf,← he]; exact hy)
    exact ⟨f,1,b,d,h₀,h₁,h₂,h₃,Or.inl rfl⟩
  rcases min_choice x.score y.score with he' | he'
  · have h : s = x.score := he.trans he'
    obtain ⟨f,hf,h₀,h₂⟩ := x.detect hk (h ▸ hs)
    obtain ⟨a,h₁⟩ := z.coefficient f (by rw [hf,← h]; exact hz)
    obtain ⟨d,h₃⟩ := y.coefficient f (by rw [hf,← h]; exact hy)
    exact ⟨f,a,1,d,h₀,h₁,h₂,h₃,Or.inr (Or.inl rfl)⟩
  · have h : s = y.score := he.trans he'
    obtain ⟨f,hf,h₀,h₃⟩ := y.detect hk (h ▸ hs)
    obtain ⟨a,h₁⟩ := z.coefficient f (by rw [hf,← h]; exact hz)
    obtain ⟨b,h₂⟩ := x.coefficient f (by rw [hf,← h]; exact hx)
    exact ⟨f,a,b,1,h₀,h₁,h₂,h₃,Or.inr (Or.inr rfl)⟩

end Residual

end

end QS.ClockCurve.Curve

end

/-! Principal parts at full speed. Only the boundedness of the
errors in z/k and Y/k after multiplication by k² is needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {t r L : ℂ}

theorem Jet.bound {x : Ser} {a b : ℂ} (h : Jet w x a b) : (x-c a)*u.k ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem (Place.small.regular h) (w.const b)

namespace Expansion

variable (h : Expansion w r L t)
include h

def zErr (h : Expansion w r L t) (ht : t ≠ 0) (hr : r ≠ 0) : Residual w :=
  ⟨_,_,_,div_mem u.E_z u.state.1,h.z_jet ht hr⟩

def yErr (h : Expansion w r L t) : Residual w :=
  ⟨_,_,_,div_mem u.state.2.2.2.2.2 u.state.1,h.jet_Y⟩

def pErr (h : Expansion w r L t) : Residual w :=
  ⟨u.P,Complex.I*u.n,Complex.I*t*L,div_mem (u.E_closed _ u.state.1) u.state.1,by
    rw [Jet,mul_comm _ u.k]
    exact h.speed⟩

theorem K_principal (ht : t ≠ 0) (hr : r ≠ 0) (hz : (h.zErr ht hr).done) :
    u.scaledK - u.topK r L ∈ w.reg := by
  have he : u.k*(c u.n*u.k+c (t*r)*u.z+c (t*L)) ∈ w.reg := by
    convert w.reg.mul_mem (w.const (t*r)) hz using 1
    change _ = c (t*r)*((u.z/u.k-c (-u.n/(t*r))-c (-L/r)/u.k)*u.k^2)
    simp only [map_mul,map_div₀,map_neg]
    have hn := u.nk
    have h₁ := (map_ne_zero c).mpr ht
    have h₂ := (map_ne_zero c).mpr hr
    field_simp
    ring
  have hh := w.reg.mul_mem (w.reg.mul_mem (w.const (2*t*r))
    ((h.z_jet ht hr).regular h.hk)) he
  convert w.reg.sub_mem (w.reg.pow_mem h.regspeed 2) hh using 1
  rw [topK,scaledK,← h.spin]
  simp only [map_mul,map_pow,map_ofNat]
  have hn := u.nk
  field_simp
  ring

theorem G_error (hy : h.yErr.done) :
    u.G-c u.g*u.K-2*c t*c (t^2*(2-L)/u.n)*u.k ∈ w.reg := by
  have hh := h.jet_Y.bound
  rw [sub_mul,div_mul_cancel₀ _ u.nk] at hh
  have hp := h.jet_p.regular h.hk
  convert w.reg.add_mem (w.reg.add_mem (w.reg.pow_mem hp 2) (w.reg.pow_mem hh 2))
    (w.reg.mul_mem (w.const (2*t)) hy) using 1
  change _ = _ + c (2*t)*((u.Y/u.k-c t-c (t^2*(2-L)/u.n)/u.k)*u.k^2)
  rw [G,K,← h.spin,map_pow,map_mul,map_ofNat]
  have hn := u.nk
  field_simp
  ring

theorem integral (ht : t ≠ 0) (hr : r ≠ 0)
    (hz : (h.zErr ht hr).done) (hy : h.yErr.done) : IntegralTop w r L := by
  have hh := h.K_principal ht hr hz
  have he := w.reg.mul_mem (w.const (2*t^3*(2-L))) h.regspeed
  refine ⟨hh,?_⟩
  convert w.reg.add_mem (w.reg.add_mem
    (w.reg.mul_mem (w.reg.pow_mem (w.const u.n) 2) (h.G_error hy))
    (w.reg.mul_mem (w.const u.g) hh)) he using 1
  simp only [scaledG,topG,scaledK,topK,K,← h.spin,map_mul,map_div₀,map_pow,
    map_ofNat,map_sub,map_one]
  have hn := u.cn
  field_simp
  ring

end Expansion

end

end QS.ClockCurve.Curve
