module

public import QS.Lib.ClockCurveBranchArithmetic
import Mathlib.Tactic.Ring

/-! Window arithmetic on packed polynomials. The last component sees
b·b' at s = 2 and b·d' + d·b' at s = 5/2. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch

open ActiveClock Packed Cert Slice

noncomputable section

structure Block where
  a : Packed
  b : Packed
  d : Packed
  f : Packed

namespace Block

def δ := Packed.v 46
def χ := Packed.v 47
def nil := raw []
def num (i : ℤ) : Block := ⟨const i,nil,nil,nil⟩
def zero : Block := ⟨nil,nil,nil,nil⟩
def step : Block := ⟨nil,const 1,nil,nil⟩

def add (p q : Block) : Block :=
  ⟨Packed.plus p.a q.a,Packed.plus p.b q.b,Packed.plus p.d q.d,Packed.plus p.f q.f⟩

def mul (p q : Block) : Block :=
  ⟨times p.a q.a,
    Packed.plus (times p.a q.b) (times p.b q.a),
    Packed.plus (times p.a q.d) (times p.d q.a),
    Packed.plus (Packed.plus (Packed.plus (times p.a q.f) (times p.f q.a)) (times δ (times p.b q.b)))
      (times χ (Packed.plus (times p.b q.d) (times p.d q.b)))⟩

def powB (p : Block) : ℕ → Block
  | 0 => num 1
  | 1 => p
  | n+2 => (powB p (n+1)).mul p

def ok (p : Block) := p.a.ok && p.b.ok && p.d.ok && p.f.ok

def Fits {u : Curve} {w : EndPlace u} {B : Base w}
    (l : Layer B) (X : ℕ → ℂ) (p : Block) (x : Ser) : Prop :=
  p.ok = true → l.J x (val X p.a) (val X p.b) (val X p.d) (val X p.f)

variable {u : Curve} {w : EndPlace u} {B : Base w} {l : Layer B}
  {X : ℕ → ℂ} {p q : Block} {x y : Ser}

theorem nil_val (X : ℕ → ℂ) : val X nil = 0 := eval_nil X

theorem fits_num (l : Layer B) (X : ℕ → ℂ) (i : ℤ) : Fits l X (num i) i := by
  intro _
  simp only [num,Packed.num X i rfl,nil_val]
  simpa only [map_intCast] using Layer.J.const l i

theorem fits_zero (l : Layer B) (X : ℕ → ℂ) : Fits l X zero 0 := by
  intro _
  simp only [zero,nil_val]
  exact Layer.J.zero l

theorem fits_step (l : Layer B) (X : ℕ → ℂ) : Fits l X step B.h := by
  intro _
  simp only [step,nil_val,Packed.num X 1 rfl,Int.cast_one]
  exact Layer.J.h l

theorem Fits.add (hp : Fits l X p x) (hq : Fits l X q y) : Fits l X (p.add q) (x+y) := by
  intro he
  simp only [ok,Block.add,Packed.plus,Bool.and_eq_true] at he
  have hp' : p.ok = true := by
    simp only [ok,Bool.and_eq_true]; exact ⟨⟨⟨he.1.1.1.1,he.1.1.2.1⟩,he.1.2.1⟩,he.2.1⟩
  have hq' : q.ok = true := by
    simp only [ok,Bool.and_eq_true]; exact ⟨⟨⟨he.1.1.1.2,he.1.1.2.2⟩,he.1.2.2⟩,he.2.2⟩
  simp only [Block.add,Packed.plus,val,eval_addP]
  exact (hp hp').add (hq hq')

theorem Fits.mul (hδ : X 46 = l.δ) (hχ : X 47 = l.χ)
    (hp : Fits l X p x) (hq : Fits l X q y) : Fits l X (p.mul q) (x*y) := by
  intro he
  have hv (r : Packed) : Gives X r (val X r) := fun _ => rfl
  have hd : Gives X δ l.δ := by rw [← hδ]; exact var X _
  have hc : Gives X χ l.χ := by rw [← hχ]; exact var X _
  have ha := (hv p.a).mul (hv q.a)
  have hb := ((hv p.a).mul (hv q.b)).add ((hv p.b).mul (hv q.a))
  have hm := ((hv p.a).mul (hv q.d)).add ((hv p.d).mul (hv q.a))
  have hf := ((((hv p.a).mul (hv q.f)).add ((hv p.f).mul (hv q.a))).add
    (hd.mul ((hv p.b).mul (hv q.b)))).add
      (hc.mul (((hv p.b).mul (hv q.d)).add ((hv p.d).mul (hv q.b))))
  have he' := he
  simp only [ok,Block.mul,Packed.plus,times,Bool.and_eq_true] at he'
  have hp' : p.ok = true := by
    simp only [ok,Bool.and_eq_true]
    exact ⟨⟨⟨he'.1.1.1.1.1,he'.1.1.2.2.1.1⟩,he'.1.2.2.1.1⟩,he'.2.1.1.2.1.1⟩
  have hq' : q.ok = true := by
    simp only [ok,Bool.and_eq_true]
    exact ⟨⟨⟨he'.1.1.1.1.2,he'.1.1.2.1.1.2⟩,he'.1.2.1.1.2⟩,he'.2.1.1.1.1.2⟩
  simp only [ok,Block.mul,Bool.and_eq_true] at he
  simp only [Block.mul,ha he.1.1.1,hb he.1.1.2,hm he.1.2,hf he.2]
  exact (hp hp').mul (hq hq')

theorem Fits.pow (hδ : X 46 = l.δ) (hχ : X 47 = l.χ)
    (hp : Fits l X p x) (n : ℕ) : Fits l X (p.powB n) (x^n) := by
  induction n with
  | zero => simpa only [powB,pow_zero,Int.cast_one] using fits_num l X 1
  | succ n ih =>
    cases n with
    | zero => simpa only [powB,zero_add,pow_one] using hp
    | succ j =>
      rw [powB,pow_succ x (j+1)]
      exact ih.mul hδ hχ hp

end Block

def monomial (p : ℕ → Block) (m : ℕ) : ℕ → Block
  | 0 => Block.num 1
  | n+1 =>
    if Nat.beq (digit m n) 0 then monomial p m n
    else (monomial p m n).mul ((p n).powB (digit m n))

def single (p : ℕ → Block) (d : ℤ) (a : ℤ × ℕ) : Block :=
  let q := degree a.2 39
  if q+3 ≤ d then Block.zero
  else ((Block.num a.1).mul (monomial p a.2 39)).mul (Block.step.powB (d-q).toNat)

def row (p : ℕ → Block) (d : ℤ) : CPoly → Block
  | [] => Block.zero
  | a :: l => (single p d a).add (row p d l)

def verified (p : ℕ → Block) (d : ℤ) (l : CPoly) :=
  l.all (guard d) && (row p d l).ok

end

end QS.ClockCurve.Curve.Branch
