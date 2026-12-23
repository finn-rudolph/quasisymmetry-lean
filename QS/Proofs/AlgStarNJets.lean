module

public import QS.Proofs.AlgStarSection
public import QS.Lib.ActiveClockFieldRewrite
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integer jet recurrence for the signed N comparison. The first
seven variables are x,t,a,b,s,y,d in the order of the section input.
Multiplying the Euler operator by 8·24 clears both pressure pivots.
The two jet recurrences use the same polynomial vector field. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Normalization

open ActiveClock

noncomputable section

section Field

open Symbols.Form
open Symbols.Form renaming v → sym

def rate := sub (sym 2) (mul (sym 3) (sym 1))

/-- The right hand side of 8 E a. -/
def radial :=
  let x := sym 0
  let a := sym 2
  let y := sym 5
  let d := sym 6
  sub (add (scale 16 a) (scale 4 (mul x (add a (num 1)))))
    (add (add (scale 8 (mul rate a)) (scale 16 a.sq))
      (mul y (add (sub (scale 2 rate) (scale 6 x)) (mul d x.sq))))

/-- The right hand side of 192 E s. Here e and H are both
multiplied by 8, since they use the first pressure pivot. -/
def angular :=
  let x := sym 0
  let t := sym 1
  let a := sym 2
  let b := sym 3
  let s := sym 4
  let y := sym 5
  let d := sym 6
  let e := add radial (scale 8 (mul rate a))
  let H := add e (scale 8 (add a.sq b.sq))
  let N := add s (scale 2 (mul a b))
  let M := sub b (mul a t)
  let Y := add (add (scale 144 (mul d (mul t x.sq))) (scale 384 (mul t (add (num 1) rate))))
    (add (sub (scale 48 (mul x M)) (scale 96 M))
      (sub (scale 6 (sub (scale 8 N) (mul H t))) (scale 1056 (mul t x))))
  let B := add (add (scale 3 (mul e b)) (scale 24 (mul a s)))
    (add (scale 24 (mul a.sq b)) (scale 8 (mul b.sq b)))
  let C := add (add (scale 192 (mul t a))
    (mul x (sub (scale 120 (mul t a)) (scale 84 M))))
    (sub (mul t (add (scale 48 x) (scale 60 x.sq)))
      (scale 60 (add (mul b x.sq) (mul N x))))
  sub (add (scale 8 C) (scale 24 (sub (mul b H) (scale 8 (mul a N)))))
    (add (add (scale 384 (mul rate s)) (mul y Y))
      (add (scale 24 B) (add (scale 96 (mul t (add e (scale 16 a.sq))))
        (scale 384 (add (mul rate b) N)))))

def component : ℕ → Symbols.Form
  | 0 => scale 192 (mul (sub (sym 0) rate) (sym 0))
  | 1 => scale 192 (mul (sym 3) (sub (sym 1).sq (num 1)))
  | 2 => scale 24 radial
  | 3 => scale 192 (sub (sym 4) (mul rate (sym 3)))
  | 4 => angular
  | _ => scale 384 (mul (sub (sub (num 1) (sym 0)) (sym 2)) (sym 5))

def pack (p : Symbols.Form) : Packed := ⟨p.poly,p.ok⟩

def field := (List.range 6).map fun i => (i, pack (component i))

end Field

open Packed

/-- 192ⁱ times a normalized jet. The initial logarithmic rate r
is a−b for the plus jets and a+b for the minus jets. -/
def integral (r : Packed) : ℕ → Packed
  | 0 => const 1
  | i+1 =>
    let p := integral r i
    let shift := if i = 0 then r else plus r (times (const i) (pack rate))
    plus (p.diff field [6]) (times (times (const 192) shift) p)

def power (p : Packed) : ℕ → Packed
  | 0 => const 1
  | i+1 => times (power p i) p

/-- Slot 9 is 1/192. -/
def signedJet (r : Packed) (i : ℕ) := times (power (Packed.v 9) i) (integral r i)

def leftRate := plus (Packed.v 2) (Packed.neg (Packed.v 3))
def rightRate := plus (Packed.v 2) (Packed.v 3)

open PowerSeries
open NRow (euler jet)

variable {K : Type} [Field K]

/-- The first eight slots match nForm. Slots 8 and 9 are j and 1/192.
Slots 10 and 11 hold the two frequency entries from the original row. -/
def point (p : Input K) (j w : PowerSeries K) (f : ℕ → PowerSeries K) : ℕ → PowerSeries K
  | 0 => p.x
  | 1 => p.t
  | 2 => p.a
  | 3 => p.b
  | 4 => p.s
  | 5 => p.y
  | 6 => PowerSeries.C p.d
  | 7 => PowerSeries.C p.h
  | 8 => j
  | 9 => w
  | 10 => f 2
  | 11 => f 3
  | i => f i

/-- Restrict scalars before specializing the ambient commutative ring.
This supplies the integer algebra structure used by Packed.diff_val. -/
def scaled {A : Type} [CommRing A] [Algebra K A] (x : A) (δ : Derivation K A A) :
    Derivation ℤ A A := x • δ.restrictScalars ℤ

def D := scaled ((192 : PowerSeries K) * PowerSeries.X) (K := K) PowerSeries.derivative

theorem D_apply (a : PowerSeries K) : D a = 192 * euler a := by
  change 192 * PowerSeries.X * PowerSeries.derivative a = _
  rw [mul_assoc, mul_comm PowerSeries.X]
  congr 1
  apply PowerSeries.ext
  intro i
  rw [euler,coeff_mk]
  cases i with
  | zero => simp
  | succ i => rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]

variable {p : Input K} {j w : PowerSeries K} {f : ℕ → PowerSeries K}

/-- In the s-component the coefficient of E a in sForm is
48b + 96t − 6ty. It determines the multiple of the first pressure
equation used to eliminate that derivative. -/
theorem components (hf : p.Flow) (i : ℕ) (hi : i < 6) :
    (component i).value (point p j w f) = D (point p j w f i) := by
  rw [D_apply]
  have hq := hf.a
  have hs := hf.s
  interval_cases i <;>
    simp only [point,component,angular,radial,rate,Symbols.Form.value,Symbols.Form.sq,
      Symbols.Form.scale,Int.cast_ofNat]
  · rw [hf.x,Input.L]
  · rw [hf.t,pow_two,Int.cast_one]
  · simp only [qForm] at hq
    linear_combination -24*hq
  · rw [hf.b,Input.L]
  · simp only [sForm,qForm] at hs hq
    linear_combination -8*hs + (48*p.b+96*p.t-6*p.t*p.y)*hq
  · rw [hf.y]
    ring

theorem diff_gives (hf : p.Flow) {q : Packed} {a : PowerSeries K}
    (h : Gives (point p j w f) q a) :
    Gives (point p j w f) (q.diff field [6]) (D a) := by
  intro ho
  have hq : q.ok = true := by
    simp only [diff,Bool.and_eq_true] at ho
    exact ho.1.1.1
  rw [← h hq]
  refine diff_val q D ?_ ?_ ho
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact fun h => ((component i).sound _ h).trans (components hf i (List.mem_range.mp hi))
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    change 192 * PowerSeries.X * PowerSeries.derivative (PowerSeries.C p.d) = 0
    rw [derivative_C,mul_zero]

theorem power_gives {A : Type} [CommRing A] {z : ℕ → A} {q : Packed} {a : A}
    (h : Gives z q a) (i : ℕ) : Gives z (power q i) (a^i) := by
  induction i with
  | zero => simpa [power] using num z 1
  | succ i ih => rw [power,pow_succ]; exact ih.mul h

private theorem scale_deriv {A : Type} [CommRing A] (δ : Derivation ℤ A A) (i : ℕ) (g : A) :
    δ (192^i*g) = 192^i*δ g := by
  have hd : δ (192^i : A) = 0 := by
    rw [← Nat.cast_ofNat (R := A) (n := 192),← Nat.cast_pow]
    exact δ.map_natCast _
  rw [δ.leibniz,hd,smul_zero,add_zero,smul_eq_mul]

theorem integral_gives (hf : p.Flow) {q : Packed} {r : PowerSeries K}
    (h : Gives (point p j w f) q r) (i : ℕ) :
    Gives (point p j w f) (integral q i) (192^i * jet euler p.L r i) := by
  induction i with
  | zero => simpa [integral,jet] using num (point p j w f) 1
  | succ i ih =>
    have hL : Gives (point p j w f) (pack rate) p.L := fun he => rate.sound _ he
    have hs : Gives (point p j w f) (if i = 0 then q else plus q (times (const i) (pack rate)))
        (r + i*p.L) := by
      split
      · subst i
        simpa using h
      · simpa only [Int.cast_natCast] using h.add ((num _ (i:ℤ)).mul hL)
    have he := (diff_gives hf ih).add (((num _ 192).mul hs).mul ih)
    rw [scale_deriv,D_apply,Int.cast_ofNat] at he
    rw [integral,jet]
    convert he using 1
    ring

theorem jet_gives (hf : p.Flow) (hw : 192*w = 1) {q : Packed} {r : PowerSeries K}
    (h : Gives (point p j w f) q r) (i : ℕ) :
    Gives (point p j w f) (signedJet q i) (jet euler p.L r i) := by
  have he := (power_gives (var (point p j w f) 9) i).mul (integral_gives hf h i)
  rw [show point p j w f 9 = w from rfl,← mul_assoc,← mul_pow,mul_comm w,hw,one_pow,one_mul] at he
  exact he

theorem left_gives (hf : p.Flow) (hw : 192*w = 1) (i : ℕ) :
    Gives (point p j w f) (signedJet leftRate i) (jet euler p.L (p.a-p.b) i) := by
  apply jet_gives hf hw
  rw [sub_eq_add_neg]
  exact (var _ 2).add (var _ 3).neg

theorem right_gives (hf : p.Flow) (hw : 192*w = 1) (i : ℕ) :
    Gives (point p j w f) (signedJet rightRate i) (jet euler p.L (p.a+p.b) i) :=
  jet_gives hf hw ((var (point p j w f) 2).add (var _ 3)) i

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Normalization
