module

public import QS.Lib.ConicOrbit
public import QS.Lib.ConicType
public import QS.Defs.PressureFifthSlots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A graded pair of ordinary polynomials for `ConicFifthSlots`. Pair.p and Pair.q use 1,b with
b=-η. A signed shift s allows odd components. The coefficient rules below are the local
transpose used in the three projections. -/

@[expose] public section

namespace QS.Fifth

open Polynomial Conic

noncomputable section

structure Pair where
  p : ℝ[X]
  q : ℝ[X]

namespace Pair

def rel (A : ℝ) : ℝ[X] := C (2*A) * X - X*X - 1

def sum (F G : Pair) : Pair := ⟨F.p + G.p, F.q + G.q⟩
def scale (c : ℝ) (F : Pair) : Pair := ⟨C c * F.p, C c * F.q⟩
def liftK (F : Pair) : Pair := ⟨X * F.p, X * F.q⟩
def timesB (A : ℝ) (F : Pair) : Pair := ⟨rel A * F.q, F.p⟩

/-- The factor ω(s + 2K ∂K) in the derivative of k^s times a polynomial. -/
def theta (ω : ℝ) (s : ℤ) (p : ℝ[X]) : ℝ[X] :=
  C (ω * s) * p + C (2*ω) * (X * derivative p)

def dc (A ω : ℝ) (s : ℤ) (F : Pair) : Pair :=
  ⟨rel A * theta ω s F.q + C (2*ω) * (X * ((C A-X) * F.q)), theta ω s F.p⟩

def atK (F : Pair) (x b : ℝ) : ℝ := F.p.eval x + b * F.q.eval x

theorem at_rel {A x b : ℝ} (hb : b^2 = 2*A*x-x^2-1) :
    (rel A).eval x = b^2 := by
  simp only [rel, eval_sub, eval_mul, eval_C, eval_X, eval_one, hb, pow_two]

end Pair

variable {d : PressureData} {J : Set ℝ} {A ω : ℝ} {s t : ℤ}
variable {f g : ℝ → ℝ} {F G : Pair}

/-- An equality on an open set suffices for differentiation. -/
def Rep (d : PressureData) (J : Set ℝ) (ω : ℝ) (s : ℤ) (f : ℝ → ℝ) (F : Pair) : Prop :=
  ∀ l ∈ J, f l = d.k l ^ s * F.atK (d.kSq l) (-η d ω l)

theorem Rep.congr (hf : Rep d J ω s f F) (he : ∀ l ∈ J, g l = f l) : Rep d J ω s g F :=
  fun l hl => (he l hl).trans (hf l hl)

theorem Rep.add (hf : Rep d J ω s f F) (hg : Rep d J ω s g G) :
    Rep d J ω s (f+g) (F.sum G) := by
  intro l hl
  simp only [Pi.add_apply, hf l hl, hg l hl, Pair.sum, Pair.atK, eval_add]
  ring

theorem Rep.scale (hf : Rep d J ω s f F) (c : ℝ) :
    Rep d J ω s (fun l => c * f l) (F.scale c) := by
  intro l hl
  simp only [hf l hl, Pair.scale, Pair.atK, eval_C, eval_mul]
  ring

theorem Rep.pow (hf : Rep d J ω s f F) (hr : d.RegularOn J) (t : ℤ) :
    Rep d J ω (s+t) (fun l => d.k l ^ t * f l) F := by
  intro l hl
  simp only [hf l hl, zpow_add₀ (hr.positive l hl).ne']
  ring

theorem Rep.lower (hf : Rep d J ω s f F) (hr : d.RegularOn J) :
    Rep d J ω (s-2) f F.liftK := by
  intro l hl
  have he : d.k l ^ s = d.k l ^ (s-2) * d.kSq l := by
    conv_lhs => rw [show s = s-2+2 by ring, zpow_add₀ (hr.positive l hl).ne', zpow_ofNat]
    rfl
  simp only [hf l hl, he, Pair.liftK, Pair.atK, eval_mul, eval_X]
  ring

theorem Rep.b (hf : Rep d J ω s f F) (ho : Orbit d J A ω) :
    Rep d J ω s (fun l => -η d ω l * f l) (F.timesB A) := by
  intro l hl
  simp only [hf l hl, Pair.timesB, Pair.atK, eval_mul, Pair.at_rel (ho.sq hl)]
  ring

/-- A raw s=-20 component is already a ConicExpansion after the sign change. -/
def Rep.expand (hf : Rep d J ω (-20) f F) (hr : d.RegularOn J) :
    Pressure.ConicExpansion d J ω f where
  p := F.p
  q := -F.q
  holds := by
    intro l hl
    have hk := (hr.positive l hl).ne'
    rw [hf l hl, Pair.atK, eval_neg, zpow_neg, zpow_ofNat]
    change d.kSq l ^ 10 * _ = _ + η d ω l * _
    unfold PressureData.kSq
    field_simp

theorem k_hasDeriv (hr : d.RegularOn J) (ho : Orbit d J A ω) {l : ℝ} (hl : l ∈ J) :
    HasDerivAt d.k (ω * (-η d ω l) / d.k l) l := by
  have he : ω * (-η d ω l) / d.k l = deriv d.k l := by
    have hk := (hr.positive l hl).ne'
    have hw := ho.ne
    unfold η
    field_simp
  rw [he]
  exact ((hr.curvature.differentiableOn (by simp) l hl).differentiableAt
    (hr.isOpen.mem_nhds hl)).hasDerivAt

theorem clock_K (ho : Orbit d J A ω) {l : ℝ} (hl : l ∈ J) :
    HasDerivAt d.kSq (2*ω * (-η d ω l)) l := by
  have hc := (ho.spin l hl).1.add_const A
  simpa only [ξ, sub_add_cancel, mul_neg] using hc

theorem clock_b (ho : Orbit d J A ω) {l : ℝ} (hl : l ∈ J) :
    HasDerivAt (fun x => -η d ω x) (2*ω*(A-d.kSq l)) l := by
  convert (ho.spin l hl).2.neg using 1
  unfold ξ
  ring

theorem Rep.deriv (hf : Rep d J ω s f F) (hr : d.RegularOn J) (ho : Orbit d J A ω) :
    Rep d J ω (s-2) (_root_.deriv f) (F.dc A ω s) := by
  intro l hl
  have hk := (hr.positive l hl).ne'
  have hK := clock_K ho hl
  have hp := (F.p.hasDerivAt (d.kSq l)).comp l hK
  have hq := (F.q.hasDerivAt (d.kSq l)).comp l hK
  have hk' := (hasDerivAt_zpow s (d.k l) (.inl hk)).comp l (k_hasDeriv hr ho hl)
  have he := hk'.mul (hp.add ((clock_b ho hl).mul hq))
  have hs : d.k l ^ s = d.k l ^ (s-2) * d.kSq l := by
    conv_lhs => rw [show s = s-2+2 by ring, zpow_add₀ hk, zpow_ofNat]
    rfl
  have hs' : d.k l ^ (s-1) = d.k l ^ (s-2) * d.k l := by
    rw [show s-1 = s-2+1 by ring, zpow_add₀ hk, zpow_one]
  rw [(he.congr_of_eventuallyEq ((hr.isOpen.eventually_mem hl).mono (fun x hx => hf x hx))).deriv]
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pair.atK, Pair.dc, Pair.theta, eval_add, eval_mul, eval_sub,
    eval_C, eval_X, Pair.at_rel (ho.sq hl), hs, hs']
  field_simp
  ring

namespace Pair

/-- Signed coefficient lookup at K^i relative to the chosen k^s. -/
def read (p : ℝ[X]) (i : ℤ) := if 0 ≤ i then p.coeff i.toNat else 0

variable (p q : ℝ[X]) (j : ℤ)

theorem read_add : read (p+q) j = read p j + read q j := by
  by_cases h : 0 ≤ j <;> simp [read, h]

theorem read_sub : read (p-q) j = read p j - read q j := by
  by_cases h : 0 ≤ j <;> simp [read, h]

theorem read_const (c : ℝ) : read (C c * p) j = c * read p j := by
  by_cases h : 0 ≤ j <;> simp [read, h, coeff_C_mul]

theorem read_X : read (X * p) j = read p (j-1) := by
  by_cases h : 0 < j
  · have hh : j.toNat = (j-1).toNat+1 := by omega
    rw [read, read, ite_eq_left (by omega), ite_eq_left (by omega), hh, coeff_X_mul]
  · by_cases h' : j = 0
    · subst j
      simp [read]
    · rw [read, read, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem read_x_deriv : read (X * derivative p) j = j * read p j := by
  rw [read_X]
  by_cases h : 0 < j
  · have hh : j.toNat = (j-1).toNat+1 := by omega
    have ht : (j : ℝ) = ((j-1).toNat : ℝ)+1 := by
      have hh' : j = ((j-1).toNat : ℤ)+1 := by omega
      exact_mod_cast hh'
    rw [read, read, ite_eq_left (by omega), ite_eq_left (by omega), hh, coeff_derivative, ht, mul_comm]
  · by_cases h' : j = 0
    · subst j
      simp [read]
    · rw [read, read, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

theorem read_rel : read (rel A * p) j =
    -read p j + 2*A*read p (j-1) - read p (j-2) := by
  simp only [rel, sub_mul, one_mul, mul_assoc, read_sub, read_const, read_X,
    show j-1-1=j-2 by ring]
  ring

theorem read_theta : read (theta ω s p) j = ω * ((s : ℝ)+2*j) * read p j := by
  rw [theta, read_add, read_const, read_const, read_x_deriv]
  ring

/-- Input exponent r=s+2j. Output exponent r-2. -/
theorem read_dc_q :
    read (F.dc A ω s).q j = ω * ((s : ℝ)+2*j) * read F.p j :=
  read_theta _ _

theorem read_dc_p :
    read (F.dc A ω s).p j =
    ω * (-((s : ℝ)+2*j)*read F.q j +
      2*A*((s : ℝ)+2*j-1)*read F.q (j-1) - ((s : ℝ)+2*j-2)*read F.q (j-2)) := by
  simp only [dc, read_add, read_rel, read_theta, read_const, read_X, sub_mul, read_sub,
    show j-1-1=j-2 by ring, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  ring

end Pair

end

end QS.Fifth
