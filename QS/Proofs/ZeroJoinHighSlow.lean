module

public import QS.Proofs.ZeroJoinHighFast
import Mathlib.Tactic.Ring

/-! The slow block. To keep every identity smooth at an inflection we use
Δ P and clear J and the h pivot in two steps. In particular the scalar
minor at the end differs from the four-row determinant by factors that
have finite order on the same patch. -/

@[expose] public section

namespace QS.Meridian.High

variable {A : Type} [CommRing A]

/-- Coordinates (s,w,h,r) of a row on the slow variables. -/
structure Row (A : Type) where
  s : A
  w : A
  u : A
  r : A

/-- The five coefficients of the slow equations, after clearing Δ. -/
structure Block (A : Type) where
  d : A
  a : A
  b : A
  i : A
  t : A
  m : A

namespace Row

def act (q : Row A) (s w u r : A) := q.s*s + q.w*w + q.u*u + q.r*r

def next (T : A → A) (g : Block A) (q : Row A) : Row A where
  s := g.d*T q.s + q.s*g.a + q.w*g.b
  w := g.d*T q.w + q.w*g.t
  u := g.d*T q.u + q.s*g.i + q.r*g.m
  r := g.d*T q.r + q.w*g.i

def initial (J H : A) : Row A := ⟨J,H,0,0⟩

def left (J H : A) (q l : Row A) := q.u*(J*l.w-H*l.s) - l.u*(J*q.w-H*q.s)
def right (J : A) (q l : Row A) := J*(q.u*l.r-l.u*q.r)

def minor (J H : A) (q l k : Row A) :=
  left J H q l * right J q k - right J q l * left J H q k

def obstruction (T : A → A) (g : Block A) (J H : A) :=
  let q := next T g (initial J H)
  let l := next T g q
  minor J H q l (next T g l)

end Row

namespace Scale.Transport

open Row
variable {a : Scale A} {p : a.Transport} {z : List A} {s w u r : A}
  {g : Block A} {J H : A} {q l k : Row A}

structure BRow (a : Scale A) (q : Row A) : Prop where
  s : q.s ∈ a.C
  w : q.w ∈ a.C
  u : q.u ∈ a.C
  r : q.r ∈ a.C

structure BBlock (a : Scale A) (g : Block A) : Prop where
  d : g.d ∈ a.C
  a₀ : g.a ∈ a.C
  b : g.b ∈ a.C
  i : g.i ∈ a.C
  t : g.t ∈ a.C
  m : g.m ∈ a.C

theorem BRow.next (p : a.Transport) (hg : BBlock a g) (hq : BRow a q) :
    BRow a (q.next p.T g) :=
  ⟨a.C.add_mem (a.C.add_mem (a.C.mul_mem hg.d (p.tc hq.s)) (a.C.mul_mem hq.s hg.a₀))
      (a.C.mul_mem hq.w hg.b),
    a.C.add_mem (a.C.mul_mem hg.d (p.tc hq.w)) (a.C.mul_mem hq.w hg.t),
    a.C.add_mem (a.C.add_mem (a.C.mul_mem hg.d (p.tc hq.u)) (a.C.mul_mem hq.s hg.i))
      (a.C.mul_mem hq.r hg.m),
    a.C.add_mem (a.C.mul_mem hg.d (p.tc hq.r)) (a.C.mul_mem hq.w hg.i)⟩

theorem BRow.left (hq : BRow a q) (hl : BRow a l) (hj : J ∈ a.C) (hh : H ∈ a.C) :
    Row.left J H q l ∈ a.C :=
  a.C.sub_mem
    (a.C.mul_mem hq.u (a.C.sub_mem (a.C.mul_mem hj hl.w) (a.C.mul_mem hh hl.s)))
    (a.C.mul_mem hl.u (a.C.sub_mem (a.C.mul_mem hj hq.w) (a.C.mul_mem hh hq.s)))

theorem BRow.right (hq : BRow a q) (hl : BRow a l) (hj : J ∈ a.C) :
    Row.right J q l ∈ a.C :=
  a.C.mul_mem hj (a.C.sub_mem (a.C.mul_mem hq.u hl.r) (a.C.mul_mem hl.u hq.r))

/-- The signs of the last row are included in g.m. -/
structure Evolution (p : a.Transport) (z : List A) (g : Block A) (s w u r : A) : Prop where
  s₁ : a.Low z (g.d*p.P s - (g.a*s + g.i*u))
  w₁ : a.Low z (g.d*p.P w - (g.b*s + g.t*w + g.i*r))
  u₁ : a.Low z (g.d*p.P u)
  r₁ : a.Low z (g.d*p.P r - g.m*u)

theorem Evolution.step (he : p.Evolution z g s w u r) (hp : p.Slow z) (hg : BBlock a g)
    (hq : BRow a q) (ho : a.Low z (q.act s w u r)) :
    a.Low z ((q.next p.T g).act s w u r) := by
  have h := ((hp.step ho).mul hg.d).sub
    ((((he.s₁.mul hq.s).add (he.w₁.mul hq.w)).add (he.u₁.mul hq.u)).add (he.r₁.mul hq.r))
  simp only [act,map_add,p.prod] at h
  convert h using 1
  simp only [act,Row.next]
  ring

theorem clear (hj : J ∈ a.C) (h₀ : a.Low z (J*s + H*w))
    (hq : BRow a q) (h₁ : a.Low z (q.act s w u r))
    (hl : BRow a l) (h₂ : a.Low z (l.act s w u r)) :
    a.Low z (left J H q l*w + right J q l*r) := by
  have h := (((h₂.mul hj).sub (h₀.mul hl.s)).mul hq.u).sub
    (((h₁.mul hj).sub (h₀.mul hq.s)).mul hl.u)
  convert h using 1
  simp only [act,left,right]
  ring

theorem detect (hj : a.good J) (hh : H ∈ a.C) (h₀ : a.Low z (J*s + H*w))
    (hq : BRow a q) (hu : a.good q.u) (h₁ : a.Low z (q.act s w u r))
    (hl : BRow a l) (h₂ : a.Low z (l.act s w u r))
    (hk : BRow a k) (h₃ : a.Low z (k.act s w u r))
    (hm : a.good (minor J H q l k)) :
    a.Low z s ∧ a.Low z w ∧ a.Low z u ∧ a.Low z r := by
  have hJ := a.coeff hj
  obtain ⟨hw,hr⟩ := pivot (hq.left hl hJ hh) (hq.right hl hJ)
    (hq.left hk hJ hh) (hq.right hk hJ) hm
    (clear hJ h₀ hq h₁ hl h₂) (clear hJ h₀ hq h₁ hk h₃)
  have hs : a.Low z s := Low.cancel hj (by
    simpa only [add_sub_cancel_right] using h₀.sub (hw.mul hh))
  refine ⟨hs,hw,Low.cancel hu ?_,hr⟩
  convert ((h₁.sub (hr.mul hq.r)).sub ((hs.mul hq.s).add (hw.mul hq.w))) using 1
  unfold act
  ring

theorem Evolution.detect (he : p.Evolution z g s w u r) (hp : p.Slow z) (hg : BBlock a g)
    (hj : a.good J) (hh : H ∈ a.C) (hi : a.good g.i) (h₀ : a.Low z (J*s + H*w))
    (hm : a.good (obstruction p.T g J H)) :
    a.Low z s ∧ a.Low z w ∧ a.Low z u ∧ a.Low z r := by
  have hq : BRow a (initial J H) := ⟨a.coeff hj,hh,a.C.zero_mem,a.C.zero_mem⟩
  have hI : a.Low z ((initial J H).act s w u r) := by simpa [act,initial]
  have hu : a.good (((initial J H).next p.T g).u) := by
    simp only [Row.next,initial,map_zero,mul_zero,zero_add,zero_mul,add_zero]
    exact a.mul hj hi
  have h₁ := he.step hp hg hq hI
  have hb := hq.next p hg
  have h₂ := he.step hp hg hb h₁
  have hc := hb.next p hg
  exact Transport.detect hj hh h₀ hb hu h₁ hc h₂ (hc.next p hg) (he.step hp hg hc h₂) hm

end Scale.Transport
end QS.Meridian.High
