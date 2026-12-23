module

public import QS.Lib.IndependentClockDimensionLinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first correction away from a = l = 0 and the angular conic.
Normalize all four vanishing quantities by a common factor of minimum
order. The logarithmic derivative μ of this factor need not be known. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open AtPole

variable {K : Type*}

def row [CommRing K] (t b a l c x n i : K) :=
  4*(22-14*t^2-40*t*b+b^2)*a+(-64*t-20*b)*l+(16+4*t*b)*c+
  (20-20*t^2-54*t*b-2*b^2)*x+(-88*t^2*b-60*t*b^2-424*t-8*b^3-134*b)*n+
  (16*t^2*b+8*t*b^2+64*t+32*b)*i

variable [CommRing K] {D : Derivation ℤ K K}

structure Normal (D : Derivation ℤ K K) (t b μ a l c x n i : K) : Prop where
  conic : (b+2*t)^2 = 2*(1+t^2)
  dt : D t = (1+t^2)*b
  db : D b = (-2+t*b)*b
  da : 2*(D a+μ*a) = 2*(2+t*b)*a+x+(3*t+b)*n
  dl : 2*(D l+μ*l) = 4*t*b*l+b*x+(26-10*t^2-9*t*b-4*b^2)*n
  dc : D c+μ*c = 2*t*b*c+2*(b+2*t)*(l-a*b)
  dx : D x+μ*x = t*b*x+2*t*n
  dn : D n+μ*n = (-2+t*b)*n
  di : D i+μ*i = t*b*i
  eqn : row t b a l c x n i = 0

namespace Normal

variable {t b μ a l c x n i : K} {o : K → ℚ → Prop} (r : Normal D t b μ a l c x n i)

include r

theorem change :
    Triangular D (2*μ-4*t*b) (4*(b+2*t)) (-4*(b+2*t)*b) (b+3*t) (2*(b+2*t)*t-31)
      (t+b) (4-2*t*b) (2+t^2) (12*t)
      (4*c+8*(b+2*t)*i-2*x-30*t*n) (4*l+20*n) (4*a+x+2*t*n) (4*b*x-16*n) (4*b*n) := by
  have d₂ : D 2 = 0 := by simpa using D.map_natCast 2
  have d₄ : D 4 = 0 := by simpa using D.map_natCast 4
  have d₈ : D 8 = 0 := by simpa using D.map_natCast 8
  have d₁₆ : D 16 = 0 := by simpa using D.map_natCast 16
  have d₂₀ : D 20 = 0 := by simpa using D.map_natCast 20
  have d₃₀ : D 30 = 0 := by simpa using D.map_natCast 30
  constructor
  · simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,d₄,d₈,d₂,d₃₀,
      r.dt,r.db]
    linear_combination 8*r.dc+16*(b+2*t)*r.di-4*r.dx-60*t*r.dn
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,d₄,d₂₀]
    linear_combination 4*r.dl+40*r.dn-20*n*r.conic
  · simp only [map_add,Derivation.leibniz,smul_eq_mul,d₄,d₂,r.dt]
    linear_combination 4*r.da+2*r.dx+4*t*r.dn
  · simp only [map_sub,Derivation.leibniz,smul_eq_mul,d₄,d₁₆,r.db]
    linear_combination 8*b*r.dx-32*r.dn
  · simp only [Derivation.leibniz,smul_eq_mul,d₄,r.db]
    linear_combination 8*b*r.dn

theorem constraint :
    (16+4*(t*b))*(4*c+8*(b+2*t)*i-2*x-30*t*n)+(-64*t-20*b)*(4*l+20*n)+
    (4*(22-14*t^2-40*(t*b)+b^2))*(4*a+x+2*t*n)+0*(4*b*x-16*n)+
    (-34-34*t^2-76*(t*b)-8*b^2)*(4*b*n) = 0 := by
  have hr := r.eqn
  unfold row at hr
  linear_combination 4*hr+(12*x-56*t*n)*r.conic

omit r in
theorem limits (h : Probe D o) {T : ℚ} (hT : T^2 = 1) (ht : At o t T)
    (hb : At o b 0) :
    Limit o T (4*(b+2*t)) (-4*(b+2*t)*b) (b+3*t) (2*(b+2*t)*t-31)
      (t+b) (4-2*t*b) (2+t^2) (12*t) := by
  have hz := hb.add h ((h.num 2).mul h ht)
  refine ⟨hT,?_,?_,?_,?_,?_,?_,?_,(h.num 12).mul h ht⟩
  · convert (h.num 4).mul h hz using 1; ring
  · simpa only [mul_zero] using (((h.num 4).neg h).mul h hz).mul h hb
  · simpa only [zero_add] using hb.add h ((h.num 3).mul h ht)
  · convert ((((h.num 2).mul h hz).mul h ht).sub h (h.num 31)) using 1
    linear_combination -4*hT
  · simpa only [add_zero] using ht.add h hb
  · simpa only [mul_zero,sub_zero] using (h.num 4).sub h (((h.num 2).mul h ht).mul h hb)
  · convert (h.num 2).add h (ht.square h) using 1; linear_combination -hT

theorem vanish_all (h : Probe D o) {T : ℚ} (hT : T^2 = 1) (ht : At o t T)
    (hb : At o b 0) :
    4*c+8*(b+2*t)*i-2*x-30*t*n = 0 ∧ 4*l+20*n = 0 ∧
      4*a+x+2*t*n = 0 ∧ 4*b*x-16*n = 0 ∧ 4*b*n = 0 := by
  have hv := ht.mul h hb
  rw [mul_zero] at hv
  have hu := ht.square h
  rw [hT] at hu
  have hx := (h.num 16).add h ((h.num 4).mul h hv)
  have hy := (((h.num 64).neg h).mul h ht).sub h ((h.num 20).mul h hb)
  have ha := (h.num 4).mul h ((((h.num 22).sub h ((h.num 14).mul h hu)).sub h
    ((h.num 40).mul h hv)).add h (hb.square h))
  have hm := (((((h.num 34).neg h).sub h ((h.num 34).mul h hu)).sub h
    ((h.num 76).mul h hv)).sub h ((h.num 8).mul h (hb.square h)))
  exact r.change.five h (limits h hT ht hb)
    (by convert hx using 1; norm_num) (by convert hy using 1; ring)
    (by convert ha using 1; norm_num) h.zero (by convert hm using 1; norm_num) r.constraint

omit r in
theorem vanish {L : Type*} [Field L] [CharZero L] {δ : Derivation ℤ L L}
    {t b μ a l c x n i : L} (q : Normal δ t b μ a l c x n i)
    {o : L → ℚ} (h : Horizon δ o) {T : ℚ} (hT : T^2 = 1) (ht : Near o t T)
    (hb : Near o b 0) :
    n = 0 ∧ (x = 0 → i = 0 → a = 0 ∧ l = 0 ∧ c = 0) := by
  obtain ⟨hq,hl,ha',hz,hm'⟩ := q.vanish_all (probe h) hT ht hb
  have hn : n = 0 := by
    by_cases hh : b = 0
    · rw [hh] at hz
      linear_combination -hz/16
    exact (mul_eq_zero.mp hm').resolve_left (mul_ne_zero (by norm_num) hh)
  refine ⟨hn,?_⟩
  intro h₁ h₂
  rw [hn,h₁] at ha'
  rw [hn] at hl
  rw [hn,h₁,h₂] at hq
  exact ⟨by linear_combination ha'/4,by linear_combination hl/4,by linear_combination hq/4⟩

end Normal
end QS.IndependentClock.Direction
