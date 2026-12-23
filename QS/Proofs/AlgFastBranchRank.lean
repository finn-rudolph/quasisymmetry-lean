module

public import QS.Proofs.AlgFastBranchNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Normal rank along the extra curve. We use the five errors
x,Y,(t+1)a−2(t−1),(t+1)b−4,(t+1)²s+8(3t−1), eliminating W.
The derivation is 2(t+1)δ. Keep the rows as univariate polynomials
in increasing powers of t, then take their constant terms at t=0. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Normal

noncomputable section

structure Row where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
  s : ℤ
def zero : Row := ⟨0,0,0,0,0⟩
def plus (u v : Row) : Row := ⟨u.x+v.x,u.y+v.y,u.a+v.a,u.b+v.b,u.s+v.s⟩
def scale (c : ℤ) (u : Row) : Row := ⟨c*u.x,c*u.y,c*u.a,c*u.b,c*u.s⟩

def add : List Row → List Row → List Row
  | [], q => q
  | p, [] => p
  | a::p, b::q => plus a b::add p q

def shift (p : List Row) := zero :: p

def matrix (u : Row) : List Row :=
  let ⟨x,y,a,b,s⟩ := u
  [⟨4*x-a+20*s,12*y+a,20*a-8*b-176*s,8*a-12*b-40*s,2*b+4*s⟩,
   ⟨4*x+2*a-18*s,-4*y+2*a+6*s,-4*a+208*s,-12*a+28*b+192*s,4*s⟩,
   ⟨3*a-38*s,a+10*s,0,4*a-152*s,0⟩,⟨26*s,2*s,0,0,0⟩,⟨26*s,-2*s,0,0,0⟩]

def step : List Row → List Row
  | [] => []
  | r::p => add (matrix r) (add (shift (step p))
      (add (shift (shift (p.map (scale 8)))) (p.map (scale (-8)))))

def pressure : List Row :=
  [⟨557,27,-1020,-512,-72⟩,⟨1857,731,6720,8,610⟩,⟨2813,1355,-7628,544,-522⟩,
   ⟨153,803,8896,632,356⟩,⟨-817,425,-564,736,20⟩,⟨27,377,-256,152,-6⟩,
   ⟨-633,113,-4,0,-2⟩,⟨-117,9,0,-24,0⟩]

variable {R : Type} [CommRing R]

def dot (u : Row) (x y a b s : R) : R := u.x*x+u.y*y+u.a*a+u.b*b+u.s*s

def value (t x y a b s : R) : List Row → R
  | [] => 0
  | r::p => dot r x y a b s + t*value t x y a b s p

theorem value_add (t x y a b s : R) (p q : List Row) :
    value t x y a b s (add p q) = value t x y a b s p + value t x y a b s q := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons r p ih =>
    cases q with
    | nil => simp [add,value]
    | cons r' q =>
      simp only [add,value,ih,dot,plus]
      push_cast
      ring

theorem value_shift (t x y a b s : R) (p : List Row) :
    value t x y a b s (shift p) = t*value t x y a b s p := by simp [shift,value,dot,zero]

theorem value_scale (t x y a b s : R) (p : List Row) (c : ℤ) :
    value t x y a b s (p.map (scale c)) = c*value t x y a b s p := by
  induction p with
  | nil => simp [value]
  | cons r p ih =>
    simp only [List.map_cons,value,ih,dot,scale]
    push_cast
    ring

variable [Algebra ℂ R]

structure Flow (D : Derivation ℂ R R) (t x y a b s : R) : Prop where
  dt : D t = 2*(t^2-1)*(b+4)
  dx : D x = 4*(t+1)*x
  dy : D y = -4*(t-3)*y
  da : D a = (-4*t+20)*a + (4*t^2-12*t+8)*b + (3*t^2+2*t-1)*x + (t^2+2*t+1)*y
  db : D b = -8*a+(28*t-12)*b+2*s
  ds : D s = (208*t-176)*a+(-152*t^2+192*t-40)*b+(4*t+4)*s+
    (26*t^4+26*t^3-38*t^2-18*t+20)*x+(-2*t^4+2*t^3+10*t^2+6*t)*y
  bx : b*x = 0
  by₀ : b*y = 0
  ba : b*a = 0
  bb : b*b = 0
  bs : b*s = 0

variable {D : Derivation ℂ R R} {t x y a b s : R} (f : Flow D t x y a b s)

include f in
theorem Flow.bzero (p : List Row) : b*value t x y a b s p = 0 := by
  induction p with
  | nil => simp [value]
  | cons r p ih =>
    rw [value,dot]
    linear_combination (r.x:R)*f.bx+(r.y:R)*f.by₀+(r.a:R)*f.ba+
      (r.b:R)*f.bb+(r.s:R)*f.bs+t*ih

include f in
theorem Flow.dot (r : Row) : D (dot r x y a b s) = value t x y a b s (matrix r) := by
  cases r
  simp only [matrix,value,Normal.dot,map_add,D.leibniz,D.map_intCast,
    smul_eq_mul,f.dx,f.dy,f.da,f.db,f.ds]
  push_cast
  ring

include f in
theorem Flow.differentiate (p : List Row) :
    D (value t x y a b s p) = value t x y a b s (step p) := by
  induction p with
  | nil => simp [value,step]
  | cons r p ih =>
    rw [value,map_add,f.dot,D.leibniz,ih,f.dt]
    simp only [step,value_add,value_shift,value_scale,smul_eq_mul]
    push_cast
    linear_combination 2*(t^2-1)*f.bzero p

def head (p : List Row) := p.headD zero

omit [Algebra ℂ R] in
theorem at_zero {S : Type} [CommRing S] (φ : R →+* S)
    (ht : φ t = 0) (p : List Row) (he : value t x y a b s p = 0) :
    dot (head p) (φ x) (φ y) (φ a) (φ b) (φ s) = 0 := by
  cases p with
  | nil => simp [head,zero,dot]
  | cons r p =>
    have h := congrArg φ he
    simpa only [head,List.headD_cons,value,dot,map_add,map_mul,ht,zero_mul,add_zero,
      map_intCast,map_zero] using h

include f in
theorem Flow.rows {S : Type} [CommRing S] (φ : R →+* S) (ht : φ t = 0)
    (h : value t x y a b s pressure = 0) (n : ℕ) :
    Normal.dot (head (step^[n] pressure)) (φ x) (φ y) (φ a) (φ b) (φ s) = 0 := by
  apply at_zero φ ht
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply',← f.differentiate,ih,map_zero]

def eliminate (i : Row → ℤ) (p q : Row) := plus (scale (i p) q) (scale (-i q) p)

omit [Algebra ℂ R] in
theorem elim {p q : Row} (i : Row → ℤ)
    (hp : dot p x y a b s = 0) (hq : dot q x y a b s = 0) :
    dot (eliminate i p q) x y a b s = 0 := by
  simp only [dot,eliminate,plus,scale] at hp hq ⊢
  push_cast
  linear_combination (i p:R)*hq-(i q:R)*hp

def r₀ (n : ℕ) := head (step^[n] pressure)
def r₁ (n : ℕ) := eliminate Row.x (r₀ 0) (r₀ n)
def r₂ (n : ℕ) := eliminate Row.y (r₁ 1) (r₁ n)
def r₃ (n : ℕ) := eliminate Row.a (r₂ 2) (r₂ n)
def r₄ := eliminate Row.b (r₃ 3) (r₃ 4)

theorem pivots :
    (r₀ 0).x ≠ 0 ∧ (r₁ 1).y ≠ 0 ∧ (r₂ 2).a ≠ 0 ∧ (r₃ 3).b ≠ 0 ∧ r₄.s ≠ 0 ∧
    (r₁ 1).x = 0 ∧ (r₂ 2).x = 0 ∧ (r₂ 2).y = 0 ∧ (r₃ 3).x = 0 ∧ (r₃ 3).y = 0 ∧
    (r₃ 3).a = 0 ∧ r₄.x = 0 ∧ r₄.y = 0 ∧ r₄.a = 0 ∧ r₄.b = 0 := by decide +kernel

theorem int_cancel {n : ℤ} {v : R} (hn : n ≠ 0) (he : n*v = 0) : v = 0 := by
  let a := algebraMap ℂ R (n:ℂ)⁻¹
  have h : a*n = 1 := by
    unfold a
    rw [← map_intCast (algebraMap ℂ R),← map_mul,inv_mul_cancel₀ (by exact_mod_cast hn),map_one]
  rw [← one_mul v,← h,mul_assoc,he,mul_zero]

theorem rank (h : ∀ n, dot (r₀ n) x y a b s = 0) :
    x = 0 ∧ y = 0 ∧ a = 0 ∧ b = 0 ∧ s = 0 := by
  have e₁ (n : ℕ) : dot (r₁ n) x y a b s = 0 := elim _ (h 0) (h n)
  have e₂ (n : ℕ) : dot (r₂ n) x y a b s = 0 := elim _ (e₁ 1) (e₁ n)
  have e₃ (n : ℕ) : dot (r₃ n) x y a b s = 0 := elim _ (e₂ 2) (e₂ n)
  have e₄ : dot r₄ x y a b s = 0 := elim _ (e₃ 3) (e₃ 4)
  obtain ⟨hx,hy,ha,hb,hs,i,j,k,l,m,n,o,p,q,r⟩ := pivots
  have vs : s = 0 := int_cancel hs (by simpa only [dot,o,p,q,r,Int.cast_zero,zero_mul,
    zero_add] using e₄)
  have vb : b = 0 := int_cancel hb (by simpa only [dot,l,m,n,Int.cast_zero,zero_mul,
    zero_add,vs,mul_zero,add_zero] using e₃ 3)
  have va : a = 0 := int_cancel ha (by simpa only [dot,j,k,Int.cast_zero,zero_mul,
    zero_add,vs,vb,mul_zero,add_zero] using e₂ 2)
  have vy : y = 0 := int_cancel hy (by simpa only [dot,i,Int.cast_zero,zero_mul,
    zero_add,vs,vb,va,mul_zero,add_zero] using e₁ 1)
  exact ⟨int_cancel hx (by simpa only [dot,vs,vb,va,vy,mul_zero,add_zero] using h 0),
    vy,va,vb,vs⟩

end

end QS.ParticularAlg.Fast.Branch.Signed.Normal
