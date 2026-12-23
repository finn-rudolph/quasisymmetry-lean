module

public import QS.Lib.IndependentClockDimensionShellSystem
public import QS.Lib.IndependentClockDimensionFace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! An integer derivation on the six homogeneous coordinates.
The equation for each derivative in the projective chart differs
from the homogeneous one by its weight times the Euler coefficient.
Consequently the ten equations used for the degree bound are
ordinary polynomial constraints. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Lie

open Pole.Formula Term

noncomputable section

def wt (i : ℕ) := if i = 42 then 2 else 1

def field : ℕ → Term
  | 4 => times (c 2) (sq x)
  | 5 => times (c 2) (plus (times a p) (mul [c (-1),b,t]))
  | 12 => times (c 2) (plus (times a t) (times b p))
  | 40 => plus (times (c (-4)) (sq a)) radial
  | 41 => times (c 2) s
  | 42 => plus (mul [c (-8),a,s]) angular
  | _ => c 0

def next : Term → Term
  | c _ => c 0
  | v i => field i
  | plus f g => plus (next f) (next g)
  | times f g => plus (times (next f) g) (times f (next g))
  | Term.sq f => mul [c 2,f,next f]

def homogeneous : Term → ℕ → Prop
  | c z,n => z = 0 ∨ n = 0
  | v i,n => i ∈ Slice.coords ∧ n = wt i
  | plus f g,n => homogeneous f n ∧ homogeneous g n
  | times f g,n => ∃ a b, n = a+b ∧ homogeneous f a ∧ homogeneous g b
  | Term.sq f,n => ∃ a, n = a+a ∧ homogeneous f a

def shape : Term → ℕ × Bool
  | c _ => (0,true)
  | v i => (wt i,decide (i ∈ Slice.coords))
  | plus f g => ((shape f).1,(shape f).2 && (shape g).2 && ((shape f).1 == (shape g).1))
  | times f g => ((shape f).1+(shape g).1,(shape f).2 && (shape g).2)
  | Term.sq f => ((shape f).1+(shape f).1,(shape f).2)

theorem of_shape (f : Term) (h : (shape f).2 = true) : homogeneous f (shape f).1 := by
  induction f with
  | c z => exact Or.inr rfl
  | v i => exact ⟨of_decide_eq_true h,rfl⟩
  | plus f g hf hg =>
    simp only [shape,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨hf h.1.1,h.2.symm ▸ hg h.1.2⟩
  | times f g hf hg =>
    simp only [shape,Bool.and_eq_true] at h
    exact ⟨_,_,rfl,hf h.1,hg h.2⟩
  | sq f hf => exact ⟨_,rfl,hf h⟩

theorem check {f : Term} {n : ℕ} (h : shape f = (n,true)) : homogeneous f n := by
  have hh := of_shape f (by rw [h])
  rw [h] at hh
  exact hh

theorem shift (f : Term) {n} (h : homogeneous f n) : homogeneous (next f) (n+1) := by
  induction f generalizing n with
  | c z => exact Or.inl rfl
  | v i =>
    obtain ⟨hi,rfl⟩ := h
    apply check
    exact (show ∀ i ∈ Slice.coords, shape (field i) = (wt i+1,true) by decide +kernel) i hi
  | plus f g hf hg => exact ⟨hf h.1,hg h.2⟩
  | times f g hf hg =>
    obtain ⟨a,b,rfl,ha,hb⟩ := h
    exact ⟨⟨a+1,b,by omega,hf ha,hb⟩,⟨a,b+1,by omega,ha,hg hb⟩⟩
  | sq f hf =>
    obtain ⟨a,rfl,ha⟩ := h
    exact ⟨0,a+(a+1),by omega,Or.inr rfl,a,a+1,rfl,ha,hf ha⟩

variable {R F : Type*} [CommRing R] [CommRing F]
  {δ : Derivation ℤ R R} {m : R} {y : ℕ → R}

theorem variable_eq (h : System δ y m) (i : ℕ) (hi : i ∈ Slice.coords) :
    2*δ (y i) = value y (field i)+2*(wt i:R)*m*y i := by
  simp only [Slice.coords,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [field,wt,value,x,h.dx];ring
  · simp [field,wt,value,a,p,mul,b,t,h.dp];ring
  · simp [field,wt,value,a,p,b,t,h.dt];ring
  · rw [h.da];norm_num [field,wt,value,a]
  · simp [field,wt,value,s,h.db];ring
  rw [h.ds];norm_num [field,wt,mul,value,a,s];ring

theorem deriv (h : System δ y m) (f : Term) {n} (hf : homogeneous f n) :
    2*δ (value y f) = value y (next f)+2*(n:R)*m*value y f := by
  induction f generalizing n with
  | c z =>
    rcases hf with rfl|rfl <;> simp [value,next,Derivation.map_intCast]
  | v i =>
    obtain ⟨hi,rfl⟩ := hf
    exact variable_eq h i hi
  | plus f g df dg =>
    rw [value,map_add,mul_add,df hf.1,dg hf.2,next,value]
    ring
  | times f g df dg =>
    obtain ⟨a,b,rfl,ha,hb⟩ := hf
    simp only [value,next,Derivation.leibniz,smul_eq_mul,Nat.cast_add]
    linear_combination value y g*df ha + value y f*dg hb
  | sq f df =>
    obtain ⟨a,rfl,ha⟩ := hf
    simp only [value,next,mul,Nat.cast_add,Int.cast_ofNat,_root_.sq,Derivation.leibniz,smul_eq_mul]
    linear_combination 2*value y f*df ha

def jet (n : ℕ) : Term := next^[n] quartic

theorem zero (h : System δ y m) (n : ℕ) : value y (jet n) = 0 := by
  suffices homogeneous (jet n) (4+n) ∧ value y (jet n) = 0 from this.2
  induction n with
  | zero => exact ⟨check (by decide +kernel),h.row⟩
  | succ n ih =>
    have hd := deriv h _ ih.1
    rw [ih.2,map_zero,mul_zero,mul_zero,add_zero] at hd
    rw [jet,Function.iterate_succ_apply']
    exact ⟨shift _ ih.1,hd.symm⟩

theorem map (π : R →+* F) (y : ℕ → R) (f : Term) :
    π (value y f) = value (π ∘ y) f := by
  induction f <;> simp [value, *]

end
end QS.IndependentClock.Shell.Lie
