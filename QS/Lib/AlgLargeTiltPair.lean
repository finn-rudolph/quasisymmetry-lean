module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Separating two irregular modes with opposite leading rates.
Only the coefficient of the highest possible power is tracked. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

def Lead (f : ℂ[X]) (n : ℕ) (c : ℂ) := f.natDegree ≤ n ∧ f.coeff n = c

namespace Lead

variable {f g : ℂ[X]} {n m : ℕ} {a b : ℂ}

theorem lower (h : f.natDegree < n) : Lead f n 0 :=
  ⟨le_of_lt h, coeff_eq_zero_of_natDegree_lt h⟩

theorem add (h : Lead f n a) (k : Lead g n b) : Lead (f+g) n (a+b) :=
  ⟨natDegree_add_le _ _ |>.trans (max_le h.1 k.1),by rw [coeff_add,h.2,k.2]⟩

theorem sub (h : Lead f n a) (k : Lead g n b) : Lead (f-g) n (a-b) :=
  ⟨natDegree_sub_le _ _ |>.trans (max_le h.1 k.1),by rw [coeff_sub,h.2,k.2]⟩

theorem mul (h : Lead f n a) (k : Lead g m b) : Lead (f*g) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),by
    rw [coeff_mul_add_eq_of_natDegree_le h.1 k.1,h.2,k.2]⟩

theorem lin (a b : ℂ) : Lead (C a*X+C b) 1 a := by
  have c : Lead (C a) 0 a := by simp [Lead]
  have x : Lead (X : ℂ[X]) 1 1 := by simp [Lead]
  simpa using (c.mul x).add (lower (f := C b) (n := 1) (by simp))

theorem ne (h : Lead f n a) (ha : a ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact ha (by simpa using h.2.symm)

def evolve (f : ℂ[X]) (a b : ℂ) := f*(C a*X+C b) + derivative f * (C (-3)*X)

theorem evolve_lead (h : Lead f n a) (hn : 0 < n) (r s : ℂ) :
    Lead (evolve f r s) (n+1) (a*r) := by
  have hd : (derivative f * (C (-3)*X)).natDegree ≤ n := by
    refine natDegree_mul_le.trans ?_
    have hl := natDegree_mul_le (p := (C (-3):ℂ[X])) (q := X)
    have hd := (natDegree_derivative_le f).trans (Nat.sub_le_sub_right h.1 1)
    rw [natDegree_C,natDegree_X] at hl
    omega
  simpa [evolve] using (h.mul (lin r s)).add (lower (Nat.lt_succ_of_le hd))

end Lead

variable {A : Type} [CommRing A] [Algebra ℂ A]

def Pair (t P M : A) (n : ℕ) (a b : ℂ) (z : A) :=
  ∃ f g : ℂ[X], Lead f n a ∧ Lead g n b ∧ z = aeval t f*P + aeval t g*M

/-- The nonzero polynomials in the curve parameter act injectively. -/
def Regular (t : A) := ∀ f : ℂ[X], f ≠ 0 → ∀ z : A, aeval t f*z = 0 → z = 0

structure Irregular (D : Derivation ℂ A A) (t P M : A) : Prop where
  dp : D P = (4*t-2)*P
  dm : D M = (-4*t-6)*M
  tp : (D t+3*t)*P = 0
  tm : (D t+3*t)*M = 0

namespace Pair

variable {D : Derivation ℂ A A} {t P M z w : A} {n m : ℕ} {a b c d : ℂ}

theorem add (h : Pair t P M n a b z) (k : Pair t P M n c d w) :
    Pair t P M n (a+c) (b+d) (z+w) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  obtain ⟨u,v,hu,hv,rfl⟩ := k
  exact ⟨f+u,g+v,hf.add hu,hg.add hv,by rw [map_add,map_add]; ring⟩

theorem lower (h : Pair t P M n a b z) (hn : n < m) : Pair t P M m 0 0 z := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  exact ⟨f,g,.lower (hf.1.trans_lt hn),.lower (hg.1.trans_lt hn),rfl⟩

theorem shift (h : Pair t P M n a b z) : Pair t P M (n+1) a b (t*z) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have hx : Lead (X : ℂ[X]) 1 1 := by simp [Lead]
  exact ⟨f*X,g*X,by simpa using hf.mul hx,by simpa using hg.mul hx,
    by rw [map_mul,map_mul,aeval_X]; ring⟩

theorem scale (h : Pair t P M n a b z) (k : ℂ) :
    Pair t P M n (a*k) (b*k) (algebraMap ℂ A k*z) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  have hc : Lead (C k) 0 k := by simp [Lead]
  exact ⟨f*C k,g*C k,hf.mul hc,hg.mul hc,by rw [map_mul,map_mul,aeval_C]; ring⟩

theorem nextTerm {x : A} (r s : ℂ)
    (dx : D x = (algebraMap ℂ A r*t+algebraMap ℂ A s)*x) (tx : (D t+3*t)*x = 0)
    (f : ℂ[X]) : D (aeval t f*x) = aeval t (Lead.evolve f r s)*x := by
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,D.map_aeval,smul_eq_mul,dx]
  simp only [Lead.evolve,map_add,map_mul,aeval_C,aeval_X,map_neg,map_ofNat]
  linear_combination aeval t (derivative f)*tx

theorem step (h : Pair t P M n a b z) (g : Irregular D t P M) (hn : 0 < n) :
    Pair t P M (n+1) (a*4) (b*(-4)) (D z) := by
  obtain ⟨f,k,hf,hk,rfl⟩ := h
  refine ⟨_,_,hf.evolve_lead hn 4 (-2),hk.evolve_lead hn (-4) (-6),?_⟩
  rw [map_add,nextTerm 4 (-2) (by simpa [sub_eq_add_neg,map_ofNat] using g.dp) g.tp,
    nextTerm (-4) (-6) (by simpa [sub_eq_add_neg,map_ofNat] using g.dm) g.tm]

theorem split (reg : Regular t) (h : Pair t P M n a b 0) (k : Pair t P M m c d 0)
    (e : a*d-c*b ≠ 0) : P = 0 ∧ M = 0 := by
  obtain ⟨f,g,hf,hg,r⟩ := h
  obtain ⟨u,v,hu,hv,s⟩ := k
  have det := (hf.mul hv).sub (show Lead (u*g) (n+m) (c*b) by
    rw [add_comm n m]; exact hu.mul hg)
  constructor
  · apply reg _ (det.ne e)
    rw [map_sub,map_mul,map_mul]
    linear_combination aeval t g*s - aeval t v*r
  apply reg _ (det.ne e)
  rw [map_sub,map_mul,map_mul]
  linear_combination aeval t u*r - aeval t f*s

end Pair
end
end QS.LargeTilt
