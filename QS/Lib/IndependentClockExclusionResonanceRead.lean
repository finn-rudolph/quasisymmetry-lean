module

public import QS.Lib.IndependentClockExclusionResonanceScale
public import QS.Lib.IndependentClockExclusionFull
import Mathlib.Tactic.LinearCombination

/-! Recover the two-level block, including the rate derivative
along its kernel. -/

@[expose] public section

namespace QS.ClockExclusion.Resonance

open PressurePlace PressurePlace.Face Cert Corner

noncomputable section

variable {K : Type*} [Field K]

def tangent (y : ℕ → K) (p : CPoly) :=
  PowerSeries.coeff 1 (eval (fun i => (model i).val (Square.insert y)) (adjust p))

theorem read {q : CPoly} {y : ℕ → K} {f : Formula} {k : ℕ}
    (h : agrees k q f = true) (hy : y 16 = 1) : tangent y q = f.val y := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [tangent,← val_substitute _ _ h.1.1.1.2,← Formula.eval_poly _ h.1.1.2,
    Square.selected,← Square.slice,h.2,Formula.eval_poly _ h.1.2,
    Formula.val,z,Formula.val,hy,one_mul]

def args (f : ℕ → K) (x y v l : K) : ℕ → K
  | 0 => x
  | 1 => y
  | 2 => v
  | 4 => l/3
  | 16 => 1
  | i => f i

/-- The source column (0,0,2,−4/15) is multiplied by the row
factors 3,24,12,360 and the common denominator 216. -/
structure Equations (g : ℕ → K) (w : K) : Prop where
  q : tangent g Square.qRow = 0
  c : tangent g Square.cRow = 0
  m : tangent g Square.mRow + 5184*w = 0
  n : tangent g nRow - 20736*w = 0

/-- In the original units, after the common j,n normalization
of each row. The projected C source is zero. -/
def Raw (g : ℕ → K) (w : K) :=
  ∃ T : K, T^2 = -1 ∧ row T g Square.qRow = 0 ∧ row T g Square.cRow = 0 ∧
    row T g Square.mRow + 24*w = 0 ∧ row T g nRow - 96*w = 0

theorem checked_shape {p : CPoly} {o : ℕ} {f : Formula} (h : agrees o p f = true) :
    shape p o = true := by
  simp only [agrees,Bool.and_eq_true] at h
  exact h.1.1.1.1

theorem Raw.equations [CharZero K] {g : ℕ → K} {w : K} (h : Raw g w) :
    Equations g w := by
  obtain ⟨T,ht,hq,hc,hm,hn⟩ := h
  have he : T ≠ 0 := by
    intro hz
    rw [hz] at ht
    norm_num at ht
  have eqn {p : CPoly} (hs : shape p 0 = true) : tangent g p = 216*row T g p := by
    simpa only [pow_zero,one_mul,tangent] using (row_eq ht g hs).symm
  refine ⟨?_,?_,?_,?_⟩
  · rw [eqn (checked_shape q_check),hq,mul_zero]
  · have hv := row_eq ht g (checked_shape c_check)
    rw [hc,mul_zero,pow_one] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left he
  · rw [eqn (checked_shape m_check)]
    linear_combination 216*hm
  rw [eqn (checked_shape n_check)]
  linear_combination 216*hn

structure Levels (f : ℕ → K) (x w : K) (a v : ℕ → K) : Prop where
  finite : ∃ d, ∀ i ≥ d, a i = 0 ∧ v i = 0
  compare : ∀ i, (∀ j > i+1, a j = 0 ∧ v j = 0) → a (i+1) = 2*v (i+1)/3 →
    Raw (args f (if i = 0 then x else 0) (a i) (v i) (v (i+1)))
      (if i = 0 then w else 0)

def Test (w : ℂ) :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (ι : ℂ →+* L) (f : ℕ → L) (x : L),
    (∃ a v, Levels f x 0 a v) ∧ (x = 0 → ∃ y a v, Levels f y (ι w) a v)

variable [CharZero K] {f : ℕ → K} {x y v l w : K}

theorem Equations.block (h : Equations (args f x y v l) w) :
    Block x (y-2*v/3) l w := by
  have he : args f x y v l 16 = 1 := rfl
  obtain ⟨hq,hc,hm,hn⟩ := h
  rw [read q_check he] at hq
  rw [read c_check he] at hc
  rw [read m_check he] at hm
  rw [read n_check he] at hn
  simp only [nForm,Edge.sum,Edge.prod,Formula.val,hq,mul_zero,add_zero] at hn
  simp only [qForm,cForm,mForm,linear,Edge.prod,Edge.sum,Formula.val,X,Y,V,L,args] at hq hc hm hn
  push_cast at hq hc hm hn
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination hq/648
  · linear_combination hc/5184
  · linear_combination hm/2592
  linear_combination hn/77760

theorem Levels.test {a z : ℕ → K} (h : Levels f x w a z) : AtTwo x w :=
  ⟨a,z,h.finite,fun i ht hv => (h.compare i ht hv).equations.block⟩

theorem Test.response {c : ℂ} (h : Test c) : OppositeAtTwo c := by
  obtain ⟨L,field,zero,ι,_,x,⟨_,_,h₀⟩,h₁⟩ := h
  refine ⟨L,field,zero,ι,x,h₀.test,fun he => ?_⟩
  obtain ⟨y,_,_,hy⟩ := h₁ he
  exact ⟨y,hy.test⟩

end
end QS.ClockExclusion.Resonance
